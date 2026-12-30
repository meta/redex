# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import unittest

import check_derivation as cd


def field(name: str, value: bytes) -> bytes:
    return name.encode() + b" " + str(len(value)).encode() + b"\n" + value + b"\n"


VALUES = {
    "text": b"class 1 Object\nmethod run()V\n",
    "origin_offset": b"12",
    "interfaces": b"0",
    "tokens": b"2",
}


def record(
    cls: str,
    skip: str = "",
    extra: bytes = b"",
    values: dict[str, bytes] | None = None,
) -> bytes:
    out = b""
    for name in cd.SCALARS:
        if name != skip:
            value = cls.encode() if name == "class" else b"0"
            value = (values or {}).get(name, VALUES.get(name, value))
            out += field(name, value)
    return out + field("t", b"tok") + field("t", b"tok") + extra


class RecordsTest(unittest.TestCase):
    def test_valid_records(self) -> None:
        recs = list(cd.records(record("LA$1;") + record("LA$2;")))
        self.assertEqual([r["class"] for r in recs], [b"LA$1;", b"LA$2;"])
        self.assertEqual(recs[0]["t"], [b"tok", b"tok"])
        # A value may span lines.
        self.assertEqual(recs[0]["text"], VALUES["text"])

    def test_malformed_records(self) -> None:
        good = record("LA$1;")
        for bad in [
            record("LA$1;", skip="token"),
            record("LA$1;", extra=field("token", b"x")),
            record("LA$1;", extra=field("nonsense", b"x")),
            good[good.index(b"prefix") :],
            good[:-3],
            good[:-1] + b"x",
            b"class -1\n" + good,
            b"class\n" + good,
            # An incomplete record before the next one.
            field("class", b"LA$0;") + field("prefix", b"LA$") + good,
        ]:
            with self.assertRaises(ValueError, msg=bad[:40]):
                list(cd.records(bad))


class ReferenceNameTest(unittest.TestCase):
    """The checks `reference_name` makes before it computes anything."""

    def test_inconsistent_records(self) -> None:
        for values in [
            {"origin_offset": b"999"},
            {"interfaces": b"1"},
            {"tokens": b"3"},
            {"has_inner_class": b"2"},
            {"anonymous": b"x"},
            {"has_inner_class": b"0", "anonymous": b"1"},
            {"access": b"public"},
            {"access": b"4294967296"},
            {"access": b"-1"},
        ]:
            rec = next(cd.records(record("LA$1;", values=values)))
            with self.assertRaises(ValueError, msg=str(values)):
                cd.reference_name(None, rec)
