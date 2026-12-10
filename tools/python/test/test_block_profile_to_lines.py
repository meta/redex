# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import json
import os
import tempfile
import unittest

from ..block_profile_to_lines import (
    BlockInfo,
    CSVParser,
    JSONLParser,
    ProfileExpressionParser,
)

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


class ProducerFormatTest(unittest.TestCase):
    """Profile expressions as libddata writes them."""

    def test_rare_value_is_a_hit(self) -> None:
        self.assertEqual(
            ProfileExpressionParser().get_hit_block_ids(
                "(0.000015258556:0.0015258556 g(1:100))"
            ),
            {0, 1},
        )

    def test_measured_zero_is_not_a_hit(self) -> None:
        self.assertEqual(
            ProfileExpressionParser().get_hit_block_ids("(0:0.0000 g(x) b(2.5:40))"),
            {2},
        )


class LineMappingTest(unittest.TestCase):
    # Each source line belongs to one block of LA;.f:()V: block 0 is line 10,
    # block 1 line 20, block 2 line 30.
    def executed_lines(self, expression: str) -> list[int]:
        with tempfile.TemporaryDirectory() as tmp:
            profile = os.path.join(tmp, "block_profiles_ColdStart_Whole.csv")
            with open(profile, "w") as f:
                f.write(
                    "interaction,appear#,build#,unit\n"
                    "ColdStart,4,1,executions_per_trace\n"
                    "name,profiled_srcblks_exprs\n"
                    f"LA;.f:()V,{expression}\n"
                )
            mapping = os.path.join(tmp, "mapping.jsonl")
            with open(mapping, "w") as f:
                f.write(
                    json.dumps(
                        {
                            "name": "LA;.f:()V",
                            "default_file": "A.java",
                            "block_list": [[10], [20], [30]],
                        }
                    )
                    + "\n"
                )
            file_lines = JSONLParser(CSVParser().parse(profile)).parse_and_extract(
                mapping
            )
            return sorted(file_lines.get("A.java", set()))

    def test_lines_follow_the_block_after_an_unmeasured_one(self) -> None:
        self.assertEqual(self.executed_lines("(x g(1:100.0000) b(0:0.0000))"), [20])

    def test_rare_block_runs_its_lines(self) -> None:
        self.assertEqual(
            self.executed_lines("(1:100 g(0.000015258556:0.0015258556) b(x))"),
            [10, 20],
        )
