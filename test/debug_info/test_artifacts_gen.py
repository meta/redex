#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import argparse
import itertools
import json
import os
import re
import subprocess
import zipfile

import zstandard
from pyredex.packer import compress_entries, CompressionLevel
from redex import get_compression_list

from .artifacts_test_fixture import ArtifactsTestFixture

# A stable name in descriptor form (`libredex/StableClassKey.h`): the prefix,
# `#`, then base32 body (64 bits, 13 characters), one kind letter (`d`, `k`,
# `a`, `o`), base32 site (32 bits, 7), host (64 bits, 13) and sketch (256 bits,
# 52), most significant bit first, unused leading bits zero. The prefix is
# nonempty `/`-separated segments without the characters `is_class_name_prefix`
# forbids. The writer gives no other value this form, and `#` alone does not
# make a stable name: `Lp/Feed#x;` is an ordinary descriptor.
_SEGMENT = r"[^/#.;\[():, \n\x00]+"
STABLE_NAME = re.compile(
    rf"L({_SEGMENT}(?:/{_SEGMENT})*)#[a-p][a-z2-7]{{12}}[dkao][a-d][a-z2-7]{{6}}"
    r"[a-p][a-z2-7]{12}[ab][a-z2-7]{51};"
)


def is_stable_name_descriptor(value: str) -> bool:
    return STABLE_NAME.fullmatch(value) is not None


class TestArtifactsGeneration(ArtifactsTestFixture):

    ARTIFACTS_EXPECTED = {
        "redex-line-number-map-v2",
        "redex-debug-line-map-v2",
        "redex-class-id-map.txt",
        "redex-method-id-map.txt",
        "redex-method-id-map.txt.zst",
        "redex-class-rename-map.txt",
        "redex-class-method-info-map.txt",
        "redex-class-dependencies.txt.xz",
        "redex-opt-decisions.json",
        "iodi-metadata",
        "redex-unreachable-removed-symbols.txt",
        "redex-class-method-info-map.txt",
        "redex-stable-class-keys.txt.zst",
    }

    def setUp(self):
        super(TestArtifactsGeneration, self).setUp()
        self.config = {
            "redex": {
                "passes": [
                    "VerifierPass",
                    "RemoveUnreachablePass",
                    "RegAllocPass",
                ]
            },
            "opt_decisions": {"enable_logs": True},
            "debug_info_kind": "iodi",
            "emit_class_method_info_map": True,
            "emit_stable_class_keys": True,
        }

    def test_artifacts_gen(self):
        self.run_redex()
        for fn in self.ARTIFACTS_EXPECTED:
            self.assert_artifact_exists(fn)
        self.assert_artifact_does_not_exist("redex-stable-class-keys.txt")
        self.check_stable_class_keys()

    def test_a_reused_output_directory_keeps_this_runs_keys(self):
        self.run_redex()
        self.assert_artifact_exists("redex-stable-class-keys.txt.zst")
        self.config["emit_stable_class_keys"] = False
        self.run_redex()
        self.assert_artifact_does_not_exist("redex-stable-class-keys.txt")
        self.assert_artifact_does_not_exist("redex-stable-class-keys.txt.zst")

    def test_a_reused_redex_all_output_directory_keeps_this_runs_keys(self):
        # redex-all itself, run twice into one output directory: with the
        # option, then preserving the input dexes, which writes no key file.
        dexes = os.path.join(self.tmp, "dexes")
        with zipfile.ZipFile(os.environ["INPUT_APK"]) as apk:
            names = [n for n in apk.namelist() if n.endswith(".dex")]
            apk.extractall(dexes, names)
        out = os.path.join(self.tmp, "redex-out")
        os.mkdir(out)
        keys = os.path.join(out, "meta", "redex-stable-class-keys.txt")
        for preserve, exists in [(False, True), (True, False)]:
            config = os.path.join(self.tmp, "redex-all-config")
            with open(config, "w") as f:
                json.dump(
                    {
                        "redex": {"passes": []},
                        "emit_stable_class_keys": True,
                        "preserve_input_dexes": preserve,
                    },
                    f,
                )
            subprocess.run(
                [os.environ["REDEX_BINARY"], "-c", config, "-o", out]
                + ["-p", os.environ["PG_CONFIG"]]
                + [os.path.join(dexes, n) for n in names],
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            self.assertEqual(os.path.exists(keys), exists, preserve)

    def test_stable_name_grammar(self):
        value = "Lcom/x/Feed#" + "a" * 13 + "a" + "a" * 7 + "a" * 13 + "a" * 52 + ";"
        self.assertTrue(is_stable_name_descriptor(value))
        # Same length as `value`, one character invalid.
        for pos, char in [(20, "!"), (12, "q"), (25, "x")]:
            bad = value[:pos] + char + value[pos + 1 :]
            self.assertFalse(is_stable_name_descriptor(bad), bad)
        self.assertFalse(is_stable_name_descriptor(value[:-2] + ";"))
        # An empty `/` segment, which `StableName::parse_descriptor` rejects.
        self.assertFalse(is_stable_name_descriptor(value.replace("com/", "com//", 1)))
        self.assertFalse(is_stable_name_descriptor("L/" + value[1:]))

    def test_no_stable_class_keys_without_output_dexes(self):
        self.config["preserve_input_dexes"] = True
        self.run_redex()
        self.assert_artifact_does_not_exist("redex-stable-class-keys.txt")
        self.assert_artifact_does_not_exist("redex-stable-class-keys.txt.zst")

    def check_stable_class_keys(self):
        path = os.path.join(self.tmp, "redex-stable-class-keys.txt.zst")
        with open(path, "rb") as f:
            data = zstandard.ZstdDecompressor().decompressobj().decompress(f.read())
        # Classes sorted by the bytes of their UTF-8 text.
        raw_classes = [line.split(b"\t")[0] for line in data.splitlines()]
        self.assertEqual(raw_classes, sorted(raw_classes))
        # Standard UTF-8: Redex transcodes the modified UTF-8 of DEX names.
        lines = data.decode("utf-8").splitlines()
        stable_names = 0
        groups = itertools.groupby(
            (line.split("\t") for line in lines), key=lambda row: row[0]
        )
        for cls, rows in groups:
            self.assertTrue(cls.startswith("L") and cls.endswith(";"), cls)
            # The class's own value, then the distinct values of the input
            # classes it absorbed, sorted.
            own, *members = [value for _, value in rows]
            self.assertEqual(members, sorted(set(members)), cls)
            self.assertNotIn(own, members, cls)
            stable = STABLE_NAME.fullmatch(own)
            if own == "-":
                pass
            elif stable:
                # A class's own stable name starts with the class's name up to
                # a `$`.
                self.assertTrue(cls[1:].startswith(stable.group(1) + "$"), cls)
                stable_names += 1
            else:
                # An input class without a compiler ordinal names itself.
                self.assertEqual(own, cls)
            for value in members:
                # Each member value is descriptor-shaped.
                self.assertTrue(value.startswith("L") and value.endswith(";"), cls)
        self.assertGreater(stable_names, 0)

    def test_resource_mapping_compression(self):
        source_name = "resource-mapping.txt"
        output_name = "redex-resource-mapping.txt.zst"
        contents = b'{"res/layout/original.xml": "res/a.xml"}\n'
        source_path = os.path.join(self.tmp, source_name)

        entries = [
            entry
            for entry in get_compression_list()
            if entry.output_name == output_name
        ]
        self.assertEqual(len(entries), 1)
        entry = entries[0]
        self.assertEqual(entry.file_list_must, [])
        self.assertEqual(entry.file_list_may, [source_name])
        self.assertFalse(entry.remove_source)
        self.assertEqual(entry.compression_level, CompressionLevel.BETTER)

        compress_entries(
            entries,
            self.tmp,
            self.tmp,
            argparse.Namespace(config=None),
            processes=1,
        )
        self.assert_artifact_does_not_exist(output_name)

        with open(source_path, "wb") as source:
            source.write(contents)

        compress_entries(
            entries,
            self.tmp,
            self.tmp,
            argparse.Namespace(config=None),
            processes=1,
        )

        self.assert_artifact_exists(output_name)
        self.assertGreater(os.path.getsize(os.path.join(self.tmp, output_name)), 0)
        with open(source_path, "rb") as source:
            self.assertEqual(source.read(), contents)
