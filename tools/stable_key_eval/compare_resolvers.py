# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Checks Redex's resolver against the reference, row for row.

    python3 compare_resolvers.py <names.tsv> <rows>

`names.tsv` is `dump_strings` output for the build the rows are resolved on.
`<rows>` has one descriptor per nonempty line (LF or CRLF). `<rows>.resolved`
is Redex's answer from `dump_strings --resolve=<rows>`; its first line records
`all_steps` or `exact_only`. Run the reference in that mode. Exit 0 on
agreement. Exit 1 on a result mismatch, missing, extra or repeated rows in the
results, an invalid mode header, or an empty input list. Exit 2 on bad arguments
or an input row without its descriptor wrapper. A valid but incorrect mode is
detectable only when the modes give different answers.

A ProGuard map can give two classes one name; each still has its own line in
`names.tsv`, in the order Redex sorts them (by their names in the input dex),
and both are indexed. Results compare each class's line and name, in order, so
swapping the two fails.
"""

import sys
from collections import Counter

import resolve_ref as rr

# Preserve the bytes in the table, input rows and results. Dex-origin names
# use modified UTF-8; restored names keep the map's spelling. Split on LF
# and preserve undecodable bytes with `surrogateescape`.
TEXT = {"encoding": "utf-8", "errors": "surrogateescape", "newline": "\n"}
MODES = {"all_steps": False, "exact_only": True}
# Separates a class name from its line; no class name holds NUL.
SAME_NAME = "\0"


def shown(value: str) -> str:
    """Makes a `TEXT`-decoded name printable: bytes that are not UTF-8, such as
    the modified-UTF-8 surrogates of a supplementary character, become
    `\\xNN`."""
    return value.encode("utf-8", "surrogateescape").decode("utf-8", "backslashreplace")


def result(value: tuple[tuple[str, ...], str] | None) -> str:
    """A resolution as printed: `-` when missing, else the match and each class
    made printable."""
    if value is None:
        return "-"
    classes, how = value
    return f"{how} {','.join(shown(c) for c in classes)}"


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    names = {}
    items = {}
    # Key each class by name and zero-padded line, so classes that share a name
    # stay separate and sort as Redex sorts them.
    with open(argv[1], **TEXT) as f:
        for number, line in enumerate(f, 1):
            cls, name, _, count = line.rstrip("\n").split("\t")
            key = f"{cls}{SAME_NAME}{number:09d}"
            names[key] = name
            items[key] = int(count)
    # As `dump_strings --resolve`: every non-empty line is a row.
    with open(argv[2], **TEXT) as f:
        rows = [r for r in (line.rstrip("\n").removesuffix("\r") for line in f) if r]
    if not all(r.startswith("L") and r.endswith(";") for r in rows):
        print("compare_resolvers: a row is not in descriptor form", file=sys.stderr)
        return 2
    if not rows:
        print("compare_resolvers: no rows", file=sys.stderr)
        return 1
    redex = {}
    with open(argv[2] + ".resolved", **TEXT) as f:
        field, _, mode = f.readline().rstrip("\n").partition("\t")
        if field != "mode" or mode not in MODES:
            print("compare_resolvers: no mode line", file=sys.stderr)
            return 1
        for line in f:
            row, how, classes = line.rstrip("\n").rsplit("\t", 2)
            if row in redex:
                print(
                    f"compare_resolvers: two results for {shown(row)}",
                    file=sys.stderr,
                )
                return 1
            redex[row] = (tuple(classes.split(",")) if classes else (), how)

    def line_and_name(key: str) -> str:
        cls, number = key.split(SAME_NAME)
        return f"{int(number)}:{cls}"

    ref = {
        row: (tuple(line_and_name(key) for key in classes), how)
        for row, (classes, how) in rr.resolve_descriptors(
            set(rows), rr.Index(names, items), MODES[mode]
        ).items()
    }
    bad = [r for r in ref if ref[r] != redex.get(r)]
    bad += [r for r in redex if r not in ref]
    for r in bad[:10]:
        print(
            f"DIFF {shown(r)}\n  redex {result(redex.get(r))}\n"
            f"  ref   {result(ref.get(r))}"
        )
    print(
        f"{len(ref)} distinct rows, {len(bad)} differ ({mode});",
        dict(Counter(h for _, h in ref.values())),
    )
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
