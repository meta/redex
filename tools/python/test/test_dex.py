# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import io
import os
import tempfile
import unittest
import zipfile

import dex


class TestDex(unittest.TestCase):
    @staticmethod
    def _open_file():
        filename = os.environ["DEX_FILE"]
        if filename.endswith(".dex"):
            f = open(filename, "rb")  # noqa: P201
            return dex.File(filename, f)
        if filename.endswith(".apk") or filename.endswith(".jar"):
            with zipfile.ZipFile(filename, "r") as zip_file:
                names = set(zip_file.namelist())
                if "classes.dex" not in names:
                    raise ValueError(f'No "classes.dex" in "{filename}"')
                info = zip_file.getinfo("classes.dex")
                data = zip_file.read(info)
                return dex.File(f"{filename}!classes.dex", io.BytesIO(data))
        raise ValueError(f'Unknown format: "{filename}"')

    def test_find_string_idx(self):
        dex_file = TestDex._open_file()

        strings = dex_file.get_strings()

        for i, s_data_item in enumerate(strings):
            idx = dex_file.find_string_idx(s_data_item)
            self.assertEqual(i, idx, f'Different index for "{s_data_item.data}"')

            idx = dex_file.find_string_idx(s_data_item.data)
            self.assertEqual(i, idx, f'Different index for "{s_data_item.data}"')

        # Synthesize some strings.
        for s_data_item in strings:
            if s_data_item.data:
                input = s_data_item.data
                before = chr(ord(input[0]) - 1) + input[1:]
                idx = dex_file.find_string_idx(before)
                self.assertEqual(idx, -1, f'Found "{before}"')

            after = s_data_item.data + "X"
            idx = dex_file.find_string_idx(after)
            self.assertEqual(idx, -1, f'Found "{after}"')


class TestProguardMap(unittest.TestCase):
    def test_comment_lines_are_skipped(self):
        with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
            f.write(
                "# compiler: example\n"
                '# {"id":"example.mapping","version":"1.0"}\n'
                "com.example.Handler -> a.b:\n"
                '    # {"id":"sourceFile","fileName":"Handler.java"}\n'
                "    void run() -> a\n"
                "    # ignored -> b\n"
            )
            f.flush()
            proguard = dex.Progard(f.name)
        self.assertEqual(proguard.lookup_class("a.b"), "com.example.Handler")
        self.assertEqual(proguard.lookup_method("a.b", "a"), "void run()")
        self.assertIsNone(proguard.lookup_method("a.b", "b"))
