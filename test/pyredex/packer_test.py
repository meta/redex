# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import argparse
import hashlib
import io
import os
import sys
import tarfile
import tempfile
import typing
import unittest
import zipfile
from unittest import mock

import zstandard
from pyredex.packer import compress_entries, CompressionEntry, CompressionLevel
from redex import get_compression_list

ZIP_NAME = "redex-instrument-metadata.zip"
TAR_ZSTD_NAME = "redex-instrument-metadata.tar.zst"
CHECKSUM_NAME = "redex-instrument-checksum.txt"


def _instrument_metadata_entry() -> CompressionEntry:
    entries = [e for e in get_compression_list() if e.output_name == ZIP_NAME]
    assert len(entries) == 1
    return entries[0]


def _zip_members(path: str) -> typing.Dict[str, bytes]:
    with zipfile.ZipFile(path) as zf:
        return {name: zf.read(name) for name in zf.namelist()}


def _tar_zstd_members(path: str) -> typing.Dict[str, bytes]:
    with open(path, "rb") as f:
        data = zstandard.ZstdDecompressor().stream_reader(f).read()
    members = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tf:
        for info in tf.getmembers():
            f_in = tf.extractfile(info)
            assert f_in is not None
            members[info.name] = f_in.read()
    return members


class InstrumentMetadataCompressionTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.src = os.path.join(self.tmp.name, "meta")
        self.trg = os.path.join(self.tmp.name, "out")
        os.makedirs(self.src)
        os.makedirs(self.trg)
        self.entry = _instrument_metadata_entry()
        # Large enough that the archives are written in several chunks.
        self.contents = {
            name: (f"{name}\n".encode() * 50000) + os.urandom(4096)
            for name in self.entry.file_list_must + self.entry.file_list_may
        }
        for name, data in self.contents.items():
            with open(os.path.join(self.src, name), "wb") as f:
                f.write(data)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def compress(self, processes: int) -> None:
        compress_entries(
            [self.entry],
            self.src,
            self.trg,
            argparse.Namespace(enable_instrument_pass=True),
            processes=processes,
        )

    def expected_members(self) -> typing.Dict[str, bytes]:
        md5 = hashlib.md5()
        for name in self.entry.file_list_must + self.entry.file_list_may:
            md5.update(self.contents[name])
        return {**self.contents, CHECKSUM_NAME: f"{md5.hexdigest()}\n".encode()}

    def test_entry_writes_tar_zstd_at_default_level(self) -> None:
        self.assertEqual(self.entry.checksum_name, CHECKSUM_NAME)
        self.assertTrue(self.entry.remove_source)
        self.assertEqual(
            list(self.entry.extra_outputs),
            [(TAR_ZSTD_NAME, CompressionLevel.DEFAULT)],
        )

    def check_same_members(self, processes: int) -> None:
        self.compress(processes)
        expected = self.expected_members()
        self.assertEqual(_zip_members(os.path.join(self.trg, ZIP_NAME)), expected)
        self.assertEqual(
            _tar_zstd_members(os.path.join(self.trg, TAR_ZSTD_NAME)), expected
        )
        self.assertEqual(os.listdir(self.src), [])

    def test_zip_and_tar_zstd_hold_the_same_members(self) -> None:
        self.check_same_members(processes=1)

    def test_zip_and_tar_zstd_hold_the_same_members_in_a_pool(self) -> None:
        # The pool pickles the entry, which must keep `extra_outputs`.
        self.check_same_members(processes=2)

    def test_without_zstd_only_the_zip_is_written(self) -> None:
        with mock.patch.dict(sys.modules, {"zstandard": None}):
            self.compress(processes=1)
        self.assertEqual(
            _zip_members(os.path.join(self.trg, ZIP_NAME)), self.expected_members()
        )
        self.assertFalse(os.path.exists(os.path.join(self.trg, TAR_ZSTD_NAME)))
        self.assertEqual(os.listdir(self.src), [])
