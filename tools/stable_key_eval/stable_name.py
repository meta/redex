# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Stable names as libredex/StableClassKey.h writes them, in pure Python.

`prefix#<body 13><kind 1><site 7><host 13><sketch 52>`: each number written
in base32 with the lowercase RFC 4648 alphabet, most significant bit first,
in a fixed width with zero bits on the left; 32 sketch slots of 8 bits.
"""

import re
from typing import NamedTuple

B32 = "abcdefghijklmnopqrstuvwxyz234567"
SLOTS = 32
SLOT_BITS = 8
SUFFIX_WIDTH = 86


KINDS = "dkao"


def b32(value: int, bits: int) -> str:
    if not 0 <= value < 1 << bits:
        raise ValueError(f"{value} does not fit {bits} bits")
    width = (bits + 4) // 5
    return "".join(B32[(value >> (5 * (width - 1 - i))) & 31] for i in range(width))


def unb32(text: str, bits: int) -> int:
    """The number `b32(_, bits)` writes as `text`; ValueError for any other text."""
    if len(text) != (bits + 4) // 5 or any(c not in B32 for c in text):
        raise ValueError(f"not {bits} bits of base32: {text}")
    value = 0
    for c in text:
        value = value * 32 + B32.index(c)
    if value >> bits:
        raise ValueError(f"{text} has bits above {bits}")
    return value


class StableName(NamedTuple):
    prefix: str
    body: int
    kind: str
    site: int
    host: int
    slots: tuple[int, ...]

    def text(self) -> str:
        sketch = 0
        for s in self.slots:
            sketch = (sketch << SLOT_BITS) | s
        return (
            f"{self.prefix}#{b32(self.body, 64)}{self.kind}{b32(self.site, 32)}"
            f"{b32(self.host, 64)}{b32(sketch, SLOTS * SLOT_BITS)}"
        )

    def outer(self) -> str:
        """The outer class: the prefix up to the first `$` of its simple name
        after the simple name's first character (a package may contain `$`)."""
        simple = self.prefix.rfind("/") + 1
        dollar = self.prefix.find("$", simple + 1)
        return self.prefix if dollar < 0 else self.prefix[:dollar]


# `/`-separated simple names, none empty, without `.`, `;` or `[`, which the
# JVM forbids in a name, or `(`, `)`, `:`, `,`, space, newline or NUL, which
# dex forbids and Redex's ProGuard map reader ends a name at.
_PREFIX = re.compile(r"[^/.;\[():, \n\x00]+(?:/[^/.;\[():, \n\x00]+)*")


def parse(text: str) -> StableName:
    """Accepts `prefix#...` or `Lprefix#...;` and validates it as
    `StableName::parse_descriptor` does: a nonempty prefix of nonempty
    `/`-separated segments without the characters `_PREFIX` excludes, an
    86-character lowercase base32 suffix, a kind of `d`, `k`, `a` or `o`, and
    no bits above a field's width. Raises ValueError otherwise. A prefix from a
    ProGuard map, such as `p/Feed!$bind`, may hold characters dex forbids."""
    if text.startswith("L") and text.endswith(";"):
        text = text[1:-1]
    prefix, sep, rest = text.partition("#")
    if (
        not sep
        or not _PREFIX.fullmatch(prefix)
        or len(rest) != SUFFIX_WIDTH
        or rest[13] not in KINDS
    ):
        raise ValueError(f"not a stable name: {text}")
    sketch = unb32(rest[34:], SLOTS * SLOT_BITS)
    slots = tuple(
        (sketch >> (SLOT_BITS * (SLOTS - 1 - j))) & ((1 << SLOT_BITS) - 1)
        for j in range(SLOTS)
    )
    return StableName(
        prefix,
        unb32(rest[0:13], 64),
        rest[13],
        unb32(rest[14:21], 32),
        unb32(rest[21:34], 64),
        slots,
    )


def similarity(a: tuple[int, ...], b: tuple[int, ...]) -> float:
    return sum(x == y for x, y in zip(a, b)) / SLOTS
