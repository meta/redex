#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.


# pyre-strict


import argparse
import hashlib
import io
import logging
import lzma
import multiprocessing
import os
import platform
import shutil
import subprocess
import tarfile
import tempfile
import timeit
import typing
import zipfile
from abc import ABC, abstractmethod
from contextlib import contextmanager
from enum import Enum

from pyredex.utils import get_xz_path

timer: typing.Callable[[], float] = timeit.default_timer


LOGGER: logging.Logger = logging.getLogger(__name__)


class CompressionLevel(Enum):
    FAST = 1
    DEFAULT = 2
    BETTER = 3


# TODO: Move to dataclass once minimum Python version increments.
class CompressionEntry(typing.NamedTuple):
    name: str
    filter_fn: typing.Optional[typing.Callable[[argparse.Namespace], bool]]
    remove_source: bool
    file_list_must: typing.List[str]
    file_list_may: typing.List[str]
    output_name: typing.Optional[str]
    checksum_name: typing.Optional[str]
    compression_level: CompressionLevel
    # More archives of the same inputs, as (name, level) pairs. Each holds the
    # same members as `output_name`, including the checksum member, in the
    # format its extension names. They belong to one entry, not to entries of
    # their own, because entries run in parallel: another entry could read the
    # inputs after this one removed them. Requires `output_name`.
    extra_outputs: typing.Sequence[typing.Tuple[str, CompressionLevel]] = ()

    # For pickling.
    def without_filter(self) -> "CompressionEntry":
        return self._replace(filter_fn=None)


class _Compressor(ABC):
    _BUF_SIZE: int = 128 * 1024

    def __init__(self, checksum_name: typing.Optional[str]) -> None:
        self.checksum_name = checksum_name
        self.do_checksum: bool = checksum_name is not None
        self.hash: typing.Optional[hashlib._Hash] = None

    def handle_file(self, file_path: str, file_name: str) -> None:
        self._handle_file_impl(file_path, file_name)

        if self.do_checksum:
            hash = self.hash
            if hash is None:
                hash = hashlib.md5()
                self.hash = hash

            # Gotta read this block-wise, as some files may be
            # quite large.
            with open(file_path, "rb") as f:
                while True:
                    data = f.read(_Compressor._BUF_SIZE)
                    if not data:
                        break
                    hash.update(data)

    @abstractmethod
    def _handle_file_impl(self, file_path: str, file_name: str) -> None:
        pass

    def finalize(self) -> None:
        if self.do_checksum:
            hash = self.hash
            assert hash is not None
            name = self.checksum_name
            assert name is not None
            self._add_file_content(name, f"{hash.hexdigest()}\n")

        self._finalize_impl()

    @abstractmethod
    def _finalize_impl(self) -> None:
        pass

    @abstractmethod
    def _add_file_content(self, name: str, content: str) -> None:
        pass


class _ZipCompressor(_Compressor):
    def __init__(
        self,
        zip_path: str,
        checksum_name: typing.Optional[str],
        compression_level: CompressionLevel,
    ) -> None:
        super().__init__(checksum_name)
        self.zipfile = zipfile.ZipFile(
            zip_path,
            "w",
            compression=zipfile.ZIP_DEFLATED,
            compresslevel=_ZipCompressor._get_compress_level(compression_level),
        )

    @staticmethod
    def _get_compress_level(compression_level: CompressionLevel) -> int:
        if compression_level == CompressionLevel.FAST:
            return 0
        elif compression_level == CompressionLevel.BETTER:
            return 9
        else:
            return 6  # This is the default.

    def _handle_file_impl(self, file_path: str, file_name: str) -> None:
        self.zipfile.write(filename=file_path, arcname=file_name)

    def _finalize_impl(self) -> None:
        self.zipfile.close()

    def _add_file_content(self, name: str, content: str) -> None:
        self.zipfile.writestr(name, content)


class _TarXzCompressor(_Compressor):
    def __init__(
        self,
        targz_path: str,
        checksum_name: typing.Optional[str],
        compression_level: CompressionLevel,
    ) -> None:
        super().__init__(checksum_name)
        # pyrefly: ignore [no-matching-overload]
        self.tarfile: tarfile.TarFile = tarfile.open(
            name=targz_path,
            mode="w:xz",
            preset=_TarXzCompressor._get_compress_level(compression_level),
        )

    @staticmethod
    def _get_compress_level(compression_level: CompressionLevel) -> int:
        if compression_level == CompressionLevel.FAST:
            return 0
        elif compression_level == CompressionLevel.BETTER:
            return 9
        else:
            return 9  # This is the default.

    def _handle_file_impl(self, file_path: str, file_name: str) -> None:
        # This deals better with symlinks.
        with open(file_path, "rb") as f_in:
            info = self.tarfile.gettarinfo(arcname=file_name, fileobj=f_in)
            self.tarfile.addfile(info, fileobj=f_in)

    def _finalize_impl(self) -> None:
        self.tarfile.close()

    def _add_file_content(self, name: str, content: str) -> None:
        # tarfile does not support writing a buffer in. :-(
        with tempfile.TemporaryDirectory() as tmp_dir:
            checksum_filename = os.path.join(tmp_dir, "checksum.txt")
            with open(checksum_filename, "w") as f:
                f.write(content)
            self.tarfile.add(checksum_filename, name)


# Compresses with zstandard, if available.
class _ZstdCompressor(_Compressor):
    def __init__(
        self,
        zstd_path: str,
        checksum_name: typing.Optional[str],
        compression_level: CompressionLevel,
    ) -> None:
        super().__init__(checksum_name)
        # Late import so Redex does not hard-depend on zstd
        try:
            import zstandard as zstd

            self._ok: bool = True
            self.out_file: typing.BinaryIO = open(zstd_path, "wb")
            try:
                self.zstd: zstd.ZstdCompressor = zstd.ZstdCompressor(
                    level=_ZstdCompressor._get_compress_level(compression_level),
                    threads=-1,
                )
            except zstd.ZstdError:
                # Sometimes the threads argument is unsupported. Try again without
                self.zstd: zstd.ZstdCompressor = zstd.ZstdCompressor(
                    level=_ZstdCompressor._get_compress_level(compression_level)
                )
        except ImportError:
            self._ok: bool = False

        self.written = False

    def ok(self) -> bool:
        return self._ok

    def _handle_file_impl(self, file_path: str, file_name: str) -> None:
        assert self.ok()
        if self.written:
            raise RuntimeError("Cannot handle more than one file with zstd.")
        self.written = True
        with open(file_path, "rb") as f_in:
            self.zstd.copy_stream(f_in, self.out_file)

    @staticmethod
    def _get_compress_level(compression_level: CompressionLevel) -> int:
        if compression_level == CompressionLevel.FAST:
            return 9  # This is decently fast.
        elif compression_level == CompressionLevel.BETTER:
            return 22
        else:
            return 12  # This is a decent fast default.

    def _finalize_impl(self) -> None:
        assert self.ok()
        self.out_file.close()

    def _add_file_content(self, name: str, content: str) -> None:
        raise RuntimeError("Cannot add file content with zstd.")


# Writes a tar archive compressed with zstandard, if available. The tar is
# written as a stream (mode "w|"): the zstandard writer cannot seek.
class _TarZstdCompressor(_Compressor):
    def __init__(
        self,
        tar_zstd_path: str,
        checksum_name: typing.Optional[str],
        compression_level: CompressionLevel,
    ) -> None:
        super().__init__(checksum_name)
        # Late import so Redex does not hard-depend on zstd
        try:
            import zstandard as zstd
        except ImportError:
            self._ok: bool = False
            return
        self._ok = True
        level = _ZstdCompressor._get_compress_level(compression_level)
        try:
            cctx = zstd.ZstdCompressor(level=level, threads=-1)
        except zstd.ZstdError:
            # Sometimes the threads argument is unsupported. Try again without
            cctx = zstd.ZstdCompressor(level=level)
        # Closing the writer ends the zstd frame and closes the file.
        self.writer: typing.BinaryIO = cctx.stream_writer(open(tar_zstd_path, "wb"))
        self.tarfile: tarfile.TarFile = tarfile.open(fileobj=self.writer, mode="w|")

    def ok(self) -> bool:
        return self._ok

    def _handle_file_impl(self, file_path: str, file_name: str) -> None:
        assert self.ok()
        with open(file_path, "rb") as f_in:
            info = self.tarfile.gettarinfo(arcname=file_name, fileobj=f_in)
            self.tarfile.addfile(info, fileobj=f_in)

    def _finalize_impl(self) -> None:
        assert self.ok()
        # Closing a tarfile leaves a `fileobj` it was given open.
        self.tarfile.close()
        self.writer.close()

    def _add_file_content(self, name: str, content: str) -> None:
        assert self.ok()
        data = content.encode("utf-8")
        info = tarfile.TarInfo(name)
        info.size = len(data)
        self.tarfile.addfile(info, fileobj=io.BytesIO(data))


def _get_xz_compress_level(
    compression_level: CompressionLevel,
) -> typing.Tuple[str, int]:
    if compression_level == CompressionLevel.FAST:
        return ("-5", 5)
    elif compression_level == CompressionLevel.BETTER:
        return ("-9e", 9 | lzma.PRESET_EXTREME)
    else:
        return ("-7e", 7 | lzma.PRESET_EXTREME)


def _compress_xz(
    from_file: str, to_file: str, compression_level: CompressionLevel
) -> None:
    comp = _get_xz_compress_level(compression_level)
    xz = get_xz_path()
    if xz is not None and platform.system() != "Darwin":
        cmd = [xz, "-z", comp[0], "-T10"]
        with open(from_file, "rb") as fin:
            with open(to_file, "wb") as fout:
                subprocess.check_call(cmd, stdin=fin, stdout=fout)
                return

    with lzma.open(filename=to_file, mode="wb", preset=comp[1]) as xz:
        with open(from_file, "rb") as f_in:
            shutil.copyfileobj(f_in, xz)


def _ensure_exists(inputs: typing.List[str], dir: str) -> typing.List[str]:
    for item in inputs:
        assert os.path.exists(os.path.join(dir, item)), f"Did not find {item}"
    return inputs


@contextmanager
def _warning_timer(name: str, threshold: float) -> typing.Generator[int, None, None]:
    start_time = timer()

    try:
        yield 1  # Irrelevant
    finally:
        end_time = timer()
        time_delta = end_time - start_time
        if time_delta > threshold:
            LOGGER.warning("Needed %fs to compress %s.", end_time - start_time, name)
        else:
            LOGGER.debug("Needed %fs to compress.", end_time - start_time)


# The compressor for the archive format `output_name`'s extension names, or
# None when that format needs zstd and zstd is not available.
def _make_archive_compressor(
    trg_dir: str,
    output_name: str,
    checksum_name: typing.Optional[str],
    compression_level: CompressionLevel,
) -> typing.Optional[_Compressor]:
    name = os.path.join(trg_dir, output_name)
    if name.endswith(".tar.xz"):
        return _TarXzCompressor(name, checksum_name, compression_level)
    if name.endswith(".zip"):
        return _ZipCompressor(name, checksum_name, compression_level)
    if name.endswith(".tar.zst"):
        compressor = _TarZstdCompressor(name, checksum_name, compression_level)
    elif name.endswith(".zst"):
        compressor = _ZstdCompressor(name, checksum_name, compression_level)
    else:
        raise RuntimeError(f"No archive format for {output_name}")
    if not compressor.ok():
        LOGGER.warning("zstd not available, skipping compression to %s", output_name)
        return None
    return compressor


# Adds every input to every archive, in the same order. A directory input adds
# the files directly in it.
def _add_inputs(
    compressors: typing.List[_Compressor], inputs: typing.List[str], src_dir: str
) -> None:
    for f in inputs:
        f_full = os.path.join(src_dir, f)
        if os.path.isdir(f_full):
            # We do not support recursion.
            with os.scandir(f_full) as it:
                files = [(e.path, os.path.join(f, e.name)) for e in it if e.is_file()]
        else:
            files = [(f_full, f)]
        for path, name in files:
            for c in compressors:
                c.handle_file(path, name)


def _compress(
    data: typing.Tuple[CompressionEntry, str, str, argparse.Namespace],
) -> None:
    item, src_dir, trg_dir, args = data
    LOGGER.debug("Checking %s for compression...", item.name)

    inputs = _ensure_exists(item.file_list_must, src_dir) + [
        f for f in item.file_list_may if os.path.exists(os.path.join(src_dir, f))
    ]
    if not inputs:
        LOGGER.debug("No inputs found.")
        return

    with _warning_timer(item.name, 1.0) as _:
        LOGGER.debug("Compressing %s...", item.name)

        # If an output name is given, use it. If not, ensure that it is only
        # one file.

        if item.output_name is not None:
            # Compress to archives. If the main archive needs zstd and zstd is
            # missing, the entry is skipped and its inputs are kept; an extra
            # archive that needs zstd is just not written.
            compressor = _make_archive_compressor(
                trg_dir, item.output_name, item.checksum_name, item.compression_level
            )
            if compressor is None:
                return
            compressors = [compressor]
            for extra_name, extra_level in item.extra_outputs:
                extra = _make_archive_compressor(
                    trg_dir, extra_name, item.checksum_name, extra_level
                )
                if extra is not None:
                    compressors.append(extra)

            _add_inputs(compressors, inputs, src_dir)
            for c in compressors:
                c.finalize()
        else:
            assert not item.extra_outputs
            assert len(item.file_list_must) + len(item.file_list_may) == 1
            # Can also not use checksum.
            assert not item.checksum_name

            # Compress to .xz
            _compress_xz(
                os.path.join(src_dir, inputs[0]),
                os.path.join(trg_dir, item.output_name or (inputs[0] + ".xz")),
                item.compression_level,
            )

        if item.remove_source:
            for f in inputs:
                f_full = os.path.join(src_dir, f)
                if os.path.isdir(f_full):
                    shutil.rmtree(f_full, ignore_errors=True)
                else:
                    os.remove(os.path.join(src_dir, f))


def compress_entries(
    conf: typing.List[CompressionEntry],
    src_dir: str,
    trg_dir: str,
    args: argparse.Namespace,
    processes: int = 4,
) -> None:
    def _is_selected(item: CompressionEntry) -> bool:
        filter_fn = item.filter_fn
        return filter_fn is None or filter_fn(args)

    if processes == 1:
        for item in conf:
            if _is_selected(item):
                _compress((item, src_dir, trg_dir, args))
    else:
        mp_context = (
            multiprocessing.get_context("fork")
            if platform.system() == "Linux"
            else multiprocessing.get_context()
        )
        with mp_context.Pool(processes=processes) as pool:

            imap_iter = pool.imap_unordered(
                _compress,
                (
                    (item.without_filter(), src_dir, trg_dir, args)
                    for item in conf
                    if _is_selected(item)  # Can't pickle lambdas so test here.
                ),
            )

            for _ in imap_iter:
                pass
