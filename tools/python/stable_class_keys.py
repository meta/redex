# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

# pyre-strict

"""
Stable names and `redex-stable-class-keys.txt`, as libredex/StableClassKey.h
defines them, for tools that read Redex's outputs.

A compiler numbers some classes by position (`Feed$1`,
`Feed$$ExternalSyntheticLambda3`), so after an edit the same name can denote
another class. Redex gives each such class a stable name computed from its
code: `<prefix>#<suffix>`. The prefix is the class name up to its first
numbered segment (`com/x/Feed`; `com/x/Feed$` for a D8 synthetic).

The suffix is 86 lowercase RFC 4648 base32 characters in five fields: body
(13 characters, 64 bits), kind (1: `d`, `k`, `a` or `o`), site (7, 32 bits),
host (13, 64 bits) and sketch (52, 256 bits). Each field is written most
significant bit first, so the unused high bits of its first character are
zero.

A list row gives the name bare or as a descriptor (`Lcom/x/Feed#...;`). A
bare name may spell its prefix with `.` (`com.x.Feed#...`), which becomes
`/`; a descriptor is kept as written. The resulting descriptor is accepted
exactly when `StableName::parse_descriptor` accepts it, so a row this module
rejects is one Redex reads as no stable name.

With the `emit_stable_class_keys` option, Redex writes
`redex-stable-class-keys.txt` in UTF-8, sorted by output class; its
compressed form is `redex-stable-class-keys.txt.zst`. Each line is
`<output class>\\t<value>`, ended by `\\n`. The value is a deobfuscated
stable name or class descriptor, or `-` when the class has no identifiable
input value, as for a class Redex created. A listed class's first line gives
its own value. Later lines give the other distinct, identifiable values of
the classes it absorbed, so an absorbed value equal to its own adds no line.
Twins, identical classes in one method, carry the same stable name: twins
that stay separate classes each have their own line, and twins absorbed into
one class add at most one line.
"""

import os
import re

import zstandard

# The 86 characters after `#`: body, kind, site, host and sketch. A field's
# first character is limited so that its unused high bits are zero (13
# characters hold 65 bits, 7 hold 35, 52 hold 260).
_STABLE_NAME_SUFFIX: str = (
    r"[a-p][a-z2-7]{12}[dkao][a-d][a-z2-7]{6}[a-p][a-z2-7]{12}[ab][a-z2-7]{51}"
)

# A stable name's prefix as `StableName::parse_descriptor` accepts it:
# nonempty components separated by `/`, without `.`, `;`, `[`, `(`, `)`, `:`,
# `,`, space, newline or NUL. It ends at the first `#`.
_STABLE_NAME_PREFIX: str = r"[^/.;\[():, \n\x00#]+(?:/[^/.;\[():, \n\x00#]+)*"
# A stable name in descriptor form (`Lcom/x/Feed#...;`), exactly as
# `StableName::parse_descriptor` accepts it. For example,
# `Feed$$ExternalSyntheticLambda3` has the prefix `Feed$`. The pattern has no
# anchors or capturing groups, so readers can embed it in their own patterns.
STABLE_NAME_DESCRIPTOR: str = (
    "L" + _STABLE_NAME_PREFIX + "#" + _STABLE_NAME_SUFFIX + ";"
)
_STABLE_NAME_DESCRIPTOR: re.Pattern[str] = re.compile(STABLE_NAME_DESCRIPTOR)
# A key-file class name: nonempty parts separated by `/`. A part holds no
# `.`, `;` or `[`, which JVM class names exclude, and no tab, `\r` or `\n`:
# a tab separates the two fields, `\n` ends a line and Redex writes no `\r`.
# A part may hold `#`, since a ProGuard map can restore a Kotlin class name
# such as `p/Part#x`, which Redex writes as it is. In the value field, only a
# stable name has the complete `STABLE_NAME_DESCRIPTOR` form (`key_file_lines`
# in libredex/StableClassKey.cpp).
_CLASS_NAME: str = r"[^/.;\[\t\r\n]+(?:/[^/.;\[\t\r\n]+)*"
_CLASS_DESCRIPTOR: re.Pattern[str] = re.compile("L" + _CLASS_NAME + ";")


def stable_name_descriptor(text: str) -> str | None:
    """
    The descriptor form of the list row `text` when it is a stable name, else
    None. A descriptor (`Lcom/x/Feed#...;`) is checked as written. A bare name
    has its `.` turned into `/` and is wrapped as `L<text>;`. The result must
    pass Redex's `StableName::parse_descriptor`, which rejects a prefix with
    `.`.
    """
    descriptor = (
        text
        if text.startswith("L") and text.endswith(";")
        else "L" + text.replace(".", "/") + ";"
    )
    return descriptor if _STABLE_NAME_DESCRIPTOR.fullmatch(descriptor) else None


def read_stable_class_keys(path: str | os.PathLike[str]) -> list[tuple[str, str]]:
    """
    The (output class, value) lines of the key file at `path`, in file order.
    A `path` ending in `.zst` is read as zstd. Raises ValueError, naming the
    file and line, for a line that is not UTF-8 or not
    `<class descriptor>\\t<value>`. The value is `-` or a class descriptor,
    which may be a stable name. Also raises ValueError for a compressed file
    that ends inside a zstd frame.
    """
    path = os.fspath(path)
    with open(path, "rb") as raw:
        data = raw.read()
    return _parse(path, _decompress(path, data) if path.endswith(".zst") else data)


def _decompress(path: str, data: bytes) -> bytes:
    """Decompresses every zstd frame in `data`. Raises when `data` ends inside
    a frame, so a truncated download fails instead of reading as a file with
    fewer lines."""
    chunks: list[bytes] = []
    while True:
        frame = zstandard.ZstdDecompressor().decompressobj()
        chunks.append(frame.decompress(data))
        if not frame.eof:
            raise ValueError(f"{path}: ends inside a zstd frame")
        data = frame.unused_data
        if not data:
            return b"".join(chunks)


def classes_by_stable_name(rows: list[tuple[str, str]]) -> dict[str, list[str]]:
    """
    Maps each stable name in `rows` (`read_stable_class_keys`) to the output
    classes that carry it, each once, in file order. A class carries a stable
    name when the name is its own value or the value of a class it absorbed.
    A value is a stable name only in the complete `STABLE_NAME_DESCRIPTOR`
    form; any other value with `#`, such as `Lp/Part#x;`, is a class name.
    """
    classes: dict[str, list[str]] = {}
    for klass, value in rows:
        if _STABLE_NAME_DESCRIPTOR.fullmatch(value):
            denoted = classes.setdefault(value, [])
            if klass not in denoted:
                denoted.append(klass)
    return classes


def _split_lines(data: bytes) -> list[bytes]:
    """The lines of a key file's content `data`. Redex ends every line with
    `\\n` and writes no other line break, so only `\\n` ends a line:
    `bytes.splitlines` would also end one at `\\r`."""
    lines = data.split(b"\n")
    return lines[:-1] if lines[-1] == b"" else lines


def _parse(path: str, data: bytes) -> list[tuple[str, str]]:
    rows: list[tuple[str, str]] = []
    for number, line in enumerate(_split_lines(data), 1):
        try:
            fields = line.decode("utf-8").split("\t")
        except UnicodeError as error:
            raise ValueError(f"{path}:{number}: not UTF-8: {line!r}") from error
        if not (
            len(fields) == 2
            and _CLASS_DESCRIPTOR.fullmatch(fields[0])
            and (fields[1] == "-" or _CLASS_DESCRIPTOR.fullmatch(fields[1]))
        ):
            raise ValueError(f"{path}:{number}: not a stable class key line: {line!r}")
        rows.append((fields[0], fields[1]))
    return rows
