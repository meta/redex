# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import contextlib
import io
import shutil
import tempfile
import unittest
from pathlib import Path

import compare_resolvers as cr
import stable_name as sn

BASE = tuple(range(sn.SLOTS))


def name(body: int) -> str:
    return "L" + sn.StableName("a/Feed", body, "a", 7, 100, BASE).text() + ";"


# A row that matches exactly, and a row with another body digest that ties
# between the two classes and is dropped as ambiguous.
NAMES = {"La/Feed$1;": name(1), "La/Feed$2;": name(2)}
EXACT_ROW = name(1)
EDITED_ROW = name(3)
ALL_STEPS = [
    "mode\tall_steps",
    f"{EDITED_ROW}\tambiguous\t",
    f"{EXACT_ROW}\texact\t1:La/Feed$1;",
]


class CompareResolversTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        tsv = "".join(f"{c}\t{n}\t1\t64\n" for c, n in NAMES.items())
        (self.tmp / "names.tsv").write_text(tsv)

    def compare(self, rows: list[str], resolved: list[str]) -> int:
        (self.tmp / "rows").write_text("".join(r + "\n" for r in rows))
        (self.tmp / "rows.resolved").write_text("".join(r + "\n" for r in resolved))
        argv = [
            "compare_resolvers",
            str(self.tmp / "names.tsv"),
            str(self.tmp / "rows"),
        ]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(
            io.StringIO()
        ):
            return cr.main(argv)

    def test_equal_results(self) -> None:
        rows = [EXACT_ROW, EDITED_ROW]
        self.assertEqual(self.compare(rows, ALL_STEPS), 0)
        exact_only = [
            "mode\texact_only",
            ALL_STEPS[1].replace("ambiguous", "unmatched"),
            ALL_STEPS[2],
        ]
        self.assertEqual(self.compare(rows, exact_only), 0)

    def test_differences(self) -> None:
        rows = [EXACT_ROW, EDITED_ROW]
        for resolved in [
            # Another drop reason.
            [
                ALL_STEPS[0],
                ALL_STEPS[1].replace("ambiguous", "unmatched"),
                ALL_STEPS[2],
            ],
            # Another class.
            [ALL_STEPS[0], ALL_STEPS[1], ALL_STEPS[2].replace("1:", "2:")],
            # A row without a result, and a repeated result.
            ALL_STEPS[:2],
            ALL_STEPS + ALL_STEPS[2:],
            # A result for a row the list does not have.
            ALL_STEPS + [f"{name(4)}\tunmatched\t"],
            # Results of the other mode, or of no recorded mode.
            ["mode\texact_only"] + ALL_STEPS[1:],
            ALL_STEPS[1:],
        ]:
            self.assertEqual(self.compare(rows, resolved), 1, resolved)

    def test_two_classes_with_one_name(self) -> None:
        # A ProGuard map gave two classes the name `La/Feed$1;`: both are
        # indexed, and results name each by its line and that name, so
        # swapping the two picks is a difference.
        tsv = f"La/Feed$1;\t{name(1)}\t1\t64\nLa/Feed$1;\t{name(2)}\t1\t64\n"
        (self.tmp / "names.tsv").write_text(tsv)
        rows = [name(1), name(2), EDITED_ROW]
        self.assertEqual(
            self.compare(
                rows,
                [
                    "mode\tall_steps",
                    f"{EDITED_ROW}\tambiguous\t",
                    f"{name(1)}\texact\t1:La/Feed$1;",
                    f"{name(2)}\texact\t2:La/Feed$1;",
                ],
            ),
            0,
        )
        self.assertEqual(
            self.compare(
                rows,
                [
                    "mode\tall_steps",
                    f"{EDITED_ROW}\tambiguous\t",
                    f"{name(1)}\texact\t2:La/Feed$1;",
                    f"{name(2)}\texact\t1:La/Feed$1;",
                ],
            ),
            1,
        )
        # Twins under one name: Redex lists the name twice.
        tsv = f"La/Feed$1;\t{name(1)}\t1\t64\nLa/Feed$1;\t{name(1)}\t1\t64\n"
        (self.tmp / "names.tsv").write_text(tsv)
        self.assertEqual(
            self.compare(
                [name(1)],
                ["mode\texact_only", f"{name(1)}\texact\t1:La/Feed$1;,2:La/Feed$1;"],
            ),
            0,
        )

    def test_rows_with_crlf(self) -> None:
        rows = [EXACT_ROW, EDITED_ROW]
        (self.tmp / "rows").write_bytes(b"".join(r.encode() + b"\r\n" for r in rows))
        (self.tmp / "rows.resolved").write_text("".join(r + "\n" for r in ALL_STEPS))
        argv = [
            "compare_resolvers",
            str(self.tmp / "names.tsv"),
            str(self.tmp / "rows"),
        ]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(cr.main(argv), 0)

    def test_a_difference_outside_ascii_prints(self) -> None:
        # U+10400 in modified UTF-8, as the files hold it; stdout is strict
        # UTF-8, so printing must not raise.
        mutf8 = b"\xed\xa0\x81\xed\xb0\x80".decode("utf-8", "surrogateescape")
        row = name(1).replace("Feed", "Feed" + mutf8)
        (self.tmp / "rows").write_bytes(row.encode("utf-8", "surrogateescape") + b"\n")
        (self.tmp / "rows.resolved").write_bytes(
            b"mode\tall_steps\n"
            + row.encode("utf-8", "surrogateescape")
            + b"\texact\t1:x\n"
        )
        raw = io.BytesIO()
        out = io.TextIOWrapper(raw, encoding="utf-8")
        argv = [
            "compare_resolvers",
            str(self.tmp / "names.tsv"),
            str(self.tmp / "rows"),
        ]
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(cr.main(argv), 1)
        out.flush()
        self.assertIn(b"\\xed\\xa0\\x81", raw.getvalue())

    def test_a_picked_class_outside_ascii_prints(self) -> None:
        # An ASCII row; only the class in the simulated Redex result holds
        # U+10400 in modified UTF-8.
        mutf8 = b"\xed\xa0\x81\xed\xb0\x80".decode("utf-8", "surrogateescape")
        (self.tmp / "rows").write_text(EXACT_ROW + "\n")
        (self.tmp / "rows.resolved").write_bytes(
            (f"mode\tall_steps\n{EXACT_ROW}\texact\t1:La/Feed{mutf8}$1;\n").encode(
                "utf-8", "surrogateescape"
            )
        )
        raw = io.BytesIO()
        out = io.TextIOWrapper(raw, encoding="utf-8")
        argv = [
            "compare_resolvers",
            str(self.tmp / "names.tsv"),
            str(self.tmp / "rows"),
        ]
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(cr.main(argv), 1)
        out.flush()
        self.assertIn(
            b"exact 1:La/Feed\\xed\\xa0\\x81\\xed\\xb0\\x80$1;", raw.getvalue()
        )

    def test_a_list_without_rows_fails(self) -> None:
        self.assertEqual(self.compare([], ["mode\tall_steps"]), 1)

    def test_bad_input(self) -> None:
        self.assertEqual(self.compare(["a/Feed#x"], ALL_STEPS), 2)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(
                cr.main(["compare_resolvers", "names.tsv", "rows", "exact"]), 2
            )
