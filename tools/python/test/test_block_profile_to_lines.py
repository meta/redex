# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import json
import os
import tempfile
import unittest

from ..block_profile_to_lines import BlockInfo, JSONLParser, ProfileExpressionParser

# Five source blocks; blocks 1, 2 and 4 have no profile data ("x").
PROFILE_WITH_UNKNOWN_BLOCKS = "(0.1:0.1 g(x g(x) t(0.4:0.2 g)) b(x g))"


class ProfileExpressionParserTest(unittest.TestCase):
    def test_unknown_blocks_keep_their_ids(self) -> None:
        blocks = ProfileExpressionParser().parse(PROFILE_WITH_UNKNOWN_BLOCKS)
        self.assertEqual(
            [
                BlockInfo(0, 0.1, 0.1),
                BlockInfo(1, None, None),
                BlockInfo(2, None, None),
                BlockInfo(3, 0.4, 0.2),
                BlockInfo(4, None, None),
            ],
            blocks,
        )

    def test_unknown_blocks_are_not_hit(self) -> None:
        self.assertEqual(
            {0, 3},
            ProfileExpressionParser().get_hit_block_ids(PROFILE_WITH_UNKNOWN_BLOCKS),
        )

    def test_adjacent_blocks_without_edge_markers(self) -> None:
        self.assertEqual(
            {2}, ProfileExpressionParser().get_hit_block_ids("(x(0:0)(1:100))")
        )

    def test_rejects_block_without_value(self) -> None:
        with self.assertRaises(ValueError):
            ProfileExpressionParser().parse("(0.1:0.1 g(g))")

    def test_rejects_unbalanced_expression(self) -> None:
        with self.assertRaises(ValueError):
            ProfileExpressionParser().parse("(0.1:0.1 g(0.2:0.2)")
        with self.assertRaises(ValueError):
            ProfileExpressionParser().parse("(0.1:0.1 g(0.2:0.2)))")


class JSONLParserTest(unittest.TestCase):
    def test_hit_lines_come_from_the_hit_blocks(self) -> None:
        mapping = {
            "name": "LFoo;.bar:()V",
            "default_file": "Foo.java",
            "block_list": [[10], [11], [12], [13], [14]],
        }
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "mapping.jsonl")
            with open(path, "w") as f:
                f.write(json.dumps(mapping) + "\n")
            parser = JSONLParser({"LFoo;.bar:()V": PROFILE_WITH_UNKNOWN_BLOCKS})
            self.assertEqual({"Foo.java": {10, 13}}, parser.parse_and_extract(path))
