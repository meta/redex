# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Checks each record's name against a name computed from the same rendered
fields with the reference hash, MinHash, kind and base32 code in `ref/`.

    python3 check_derivation.py <records from dump_strings --render>

It does not check the renderer, nor that every class has a record. Exits 1 on
a difference, a malformed record or no records. Needs gcc: `ref/v6key.py`
compiles `ref/fnv.c` on first import, so this copies both into a temporary
directory first.
"""

import importlib
import importlib.resources
import shutil
import struct
import sys
import tempfile
from pathlib import Path


def text(value: bytes) -> str:
    """Read UTF-8 text while preserving undecodable bytes for exact comparison."""
    return value.decode("utf-8", "surrogateescape")


def shown(value: str) -> str:
    """Returns `value` (from `text`) printable, with each byte that is not UTF-8,
    such as the surrogates of a character outside the Basic Multilingual Plane,
    shown as `\\xNN`."""
    return value.encode("utf-8", "surrogateescape").decode("utf-8", "backslashreplace")


# The fields `dump_strings --render` writes once per record, `class` first,
# and those it repeats.
SCALARS = (
    "class",
    "prefix",
    "token",
    "text",
    "origin_offset",
    "enclosing_name",
    "access",
    "super",
    "interfaces",
    "has_inner_class",
    "anonymous",
    "tokens",
)
REPEATED = ("interface", "t")


def _complete(rec: dict, pos: int) -> dict:
    missing = [f for f in SCALARS if f not in rec]
    if missing:
        raise ValueError(f"record ending at byte {pos} lacks {', '.join(missing)}")
    return rec


def records(data: bytes):
    """The records of a `dump_strings --render` file: `<name> <size>\\n`, the
    value's bytes, `\\n`; each record starts with `class`. ValueError on any
    other framing, an unknown field, a repeated scalar field or a missing field;
    `interface` and `t` may repeat."""
    pos = 0
    rec = {}
    while pos < len(data):
        nl = data.find(b"\n", pos)
        parts = data[pos:nl].decode().split(" ") if nl >= 0 else []
        if len(parts) != 2 or not parts[1].isdigit():
            raise ValueError(f"malformed field header at byte {pos}")
        name, size = parts
        start = nl + 1
        end = start + int(size)
        if end >= len(data) or data[end : end + 1] != b"\n":
            raise ValueError(f"truncated record field {name} at byte {pos}")
        value = data[start:end]
        if name == "class" and rec:
            yield _complete(rec, pos)
            rec = {}
        if not rec and name != "class":
            raise ValueError(f"record without class at byte {pos}")
        if name in REPEATED:
            rec.setdefault(name, []).append(value)
        elif name not in SCALARS or name in rec:
            raise ValueError(f"unknown or repeated field {name} at byte {pos}")
        else:
            rec[name] = value
        pos = end + 1
    if rec:
        yield _complete(rec, pos)


def reference_name(v6key, rec) -> str:
    rendering = rec["text"]
    origin_offset = int(rec["origin_offset"])
    if not 0 <= origin_offset <= len(rendering):
        raise ValueError(f"origin offset out of range for {text(rec['class'])}")
    for flag in ("has_inner_class", "anonymous"):
        if rec[flag] not in (b"0", b"1"):
            raise ValueError(f"{flag} is not 0 or 1 for {text(rec['class'])}")
    if rec["has_inner_class"] == b"0" and rec["anonymous"] == b"1":
        raise ValueError(f"anonymous without InnerClass for {text(rec['class'])}")
    access = int(rec["access"])
    if not 0 <= access <= 0xFFFFFFFF:
        raise ValueError(f"access out of range for {text(rec['class'])}")
    interfaces = [text(i) for i in rec.get("interface", [])]
    if len(interfaces) != int(rec["interfaces"]) or len(rec.get("t", [])) != int(
        rec["tokens"]
    ):
        raise ValueError(f"inconsistent record for {text(rec['class'])}")
    prefix = text(rec["prefix"])
    body = v6key.h64(rendering)
    host = v6key.h64(rendering[:origin_offset])
    site = v6key.h32(rec["enclosing_name"])
    origin = []
    if rec["has_inner_class"] == b"1":
        name = None if rec["anonymous"] == b"1" else "named"
        origin.append((None, "Ldalvik/annotation/InnerClass;", (("name", name),)))
    kind = v6key.kind_from(
        prefix,
        access,
        text(rec["super"]),
        interfaces,
        origin,
    )
    # Same hashing as `v6key.tokens`, which cannot be called because it builds
    # its tokens from the prototype renderer's parts. Each token's hash
    # includes its occurrence index.
    occurrences = {}
    hashes = []
    for t in rec.get("t", []):
        i = occurrences.get(t, 0)
        occurrences[t] = i + 1
        hashes.append(v6key.h64(t + b"\x00" + struct.pack("<I", i)))
    sk = v6key.minhash(hashes)
    # Same field packing as `v6key.key_of`, which cannot be called because it
    # starts from the prototype renderer's parts.
    head = v6key.b32(body, 64) + kind + v6key.b32(site, 32) + v6key.b32(host, 64)
    s8 = 0
    for v in sk:
        s8 = (s8 << 8) | (v & 0xFF)
    return prefix + "#" + head + v6key.b32(s8, 256)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        for f in ("v6key.py", "fnv.c"):
            source = Path(__file__).resolve().parent / "ref" / f
            if source.exists():
                shutil.copy(source, Path(tmp) / f)
            else:
                # Run as the Buck binary: ref/ is packaged as resources.
                data = importlib.resources.files(__package__).joinpath(f).read_bytes()
                (Path(tmp) / f).write_bytes(data)
        # Import the temporary copy so its compiled library is written there.
        sys.path.insert(0, tmp)
        v6key = importlib.import_module("v6key")

        total = 0
        bad = 0
        for rec in records(Path(sys.argv[1]).read_bytes()):
            total += 1
            expected = reference_name(v6key, rec)
            actual = text(rec["token"])
            if expected != actual:
                bad += 1
                if bad <= 10:
                    print(
                        f"DIFF {shown(text(rec['class']))}\n"
                        f"  redex {shown(actual)}\n  ref   {shown(expected)}"
                    )
        print(f"{total} names, {bad} differ from the reference")
        return 1 if bad or not total else 0


if __name__ == "__main__":
    sys.exit(main())
