# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import tempfile
import unittest

from symbolicator import SymbolMaps


class SymbolMapsTest(unittest.TestCase):
    def test_class_map_comment_lines_are_skipped(self):
        with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
            f.write(
                "# compiler: example\n"
                "com.example.Handler -> a.b:\n"
                "    # ignored -> c\n"
                "    void run() -> a\n"
                "# note -> d.e:\n"
                "    int count -> f\n"
            )
            f.flush()
            class_map = SymbolMaps.get_class_map(f.name)
        self.assertEqual(["a.b"], list(class_map))
        self.assertEqual("com.example.Handler", class_map["a.b"].origin_class)
        self.assertEqual({"a": "run"}, class_map["a.b"].method_mapping)
        self.assertEqual({"f": "count"}, class_map["a.b"].field_mapping)
