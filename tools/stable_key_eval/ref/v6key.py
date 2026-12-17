# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Stable name, version 6: canonical rendering -> prefix#body kind site host sketch (lowercase base32, fixed width).

Every field is computed only from the class's prefix and its canonical rendering (the prototype's renderer, not
copied here, with members sorted by rendered form). Hashes: FNV-1a 64/32 (util/StableHash.h semantics).
"""
import ctypes
import re
import struct
import subprocess
from pathlib import Path

_here = Path(__file__).parent
_so = _here / "libfnv.so"
if not _so.exists() or _so.stat().st_mtime < (_here / "fnv.c").stat().st_mtime:
    subprocess.run(
        ["gcc", "-O2", "-shared", "-fPIC", "-o", str(_so), str(_here / "fnv.c")],
        check=True,
    )
_lib = ctypes.CDLL(str(_so))
_lib.fnv1a64.restype = ctypes.c_uint64
_lib.fnv1a64.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
_lib.fnv1a32.restype = ctypes.c_uint32
_lib.fnv1a32.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
_lib.minhash.restype = None
_lib.minhash.argtypes = [
    ctypes.POINTER(ctypes.c_uint64),
    ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_uint64),
    ctypes.c_size_t,
]

SLOTS = 32
B32 = "abcdefghijklmnopqrstuvwxyz234567"


def enc(s):
    return s.encode("utf-8", "surrogatepass") if isinstance(s, str) else s


def h64(b):
    return _lib.fnv1a64(b, len(b))


def h32(b):
    return _lib.fnv1a32(b, len(b))


def b32(v, bits):
    """n-bit value in the lowercase RFC 4648 base32 alphabet, MSB first, zero bits
    on the left (not RFC 4648's byte encoding), unpadded, fixed width
    ceil(bits/5)."""
    w = (bits + 4) // 5
    out = []
    for i in range(w):
        out.append(B32[(v >> (5 * (w - 1 - i))) & 31])
    return "".join(out)


def unb32(s):
    v = 0
    for c in s:
        v = v * 32 + B32.index(c)
    return v


def minhash(tok_hashes):
    n = len(tok_hashes)
    arr = (ctypes.c_uint64 * max(n, 1))(*tok_hashes)
    out = (ctypes.c_uint64 * SLOTS)()
    if n:
        _lib.minhash(arr, n, out, SLOTS)
    return tuple(out)


def _find(x, pred):
    if pred(x):
        return x
    if isinstance(x, (tuple, list)):
        for y in x:
            r = _find(y, pred)
            if r is not None:
                return r
    return None


# Kotlin's function interfaces are named with ASCII digits (`Function1`); `\d`
# would also match other scripts' digits.
KOTLIN_FN_IF = re.compile(r"^(?:Suspend)?Function(?:[0-9]+|N)$")


def kind_from(prefix, acc, sup, ifaces, origin):
    """Classify from the prefix and rendering: d D8-style synthetic, k Kotlin function or continuation, a anonymous, o other."""
    has_inner = any(a[1] == "Ldalvik/annotation/InnerClass;" for a in origin)
    if prefix.endswith("$") or (acc & 0x1000 and not has_inner):
        return "d"
    if (
        sup == "Lambda"
        or sup.endswith("SuspendLambda")
        or "Continuation" in sup
        or any(KOTLIN_FN_IF.match(i) for i in ifaces)
    ):
        return "k"
    for a in origin:
        if a[1] == "Ldalvik/annotation/InnerClass;":
            nm = dict(a[2]).get("name", "missing")
            if (
                nm is None
                or nm == ("null",)
                or (isinstance(nm, tuple) and len(nm) and nm[0] in ("null", None))
            ):
                return "a"
    return "o"


def enclosing_name(origin):
    e = _find(origin, lambda v: isinstance(v, str) and v.startswith("EM:"))
    return e.rsplit(".", 1)[1] if e else ""


def tokens(host_parts):
    """Sketch tokens: the rendering's items, each hashed with its occurrence index."""
    sup, ifaces, fields, methods = (
        host_parts[1],
        host_parts[2],
        host_parts[3],
        host_parts[4],
    )
    toks = (
        ["sup:" + sup]
        + ["if:" + i for i in ifaces]
        + ["fld:" + repr(f) for f in fields]
    )
    for m in methods:
        toks.append("sig:" + repr(m[1:3]))
        if len(m) > 3:
            for ins in m[3][0]:
                if isinstance(ins, bytes):
                    toks.append("op:%d" % ins[0])
                elif ins[0] == "const-string":
                    toks.append("str:" + ins[2])
                elif ins[0] == "goto":
                    toks.append("goto")
                elif (
                    isinstance(ins[0], bytes)
                    and len(ins) == 2
                    and isinstance(ins[1], str)
                ):
                    toks.append("ref:%d:%s" % (ins[0][0] if ins[0] else -1, ins[1]))
                elif isinstance(ins[0], bytes) and ins[0]:
                    toks.append("op:%d" % ins[0][0])
    occ = {}
    hs = []
    for t in toks:
        i = occ.get(t, 0)
        occ[t] = i + 1
        hs.append(h64(enc(t) + b"\x00" + struct.pack("<I", i)))
    return hs


def canonical(parts):
    """The prototype renderer's parts -> canonical tuple (members sorted by rendered form, origin sorted)."""
    return (
        parts["acc"],
        parts["super"],
        tuple(parts["ifaces"]),
        tuple(sorted(parts["fields"], key=repr)),
        tuple(sorted(parts["methods"], key=repr)),
        parts["svals"],
        tuple(sorted(parts.get("origin", ()), key=repr)),
    )


def key_of(prefix, parts):
    """Returns dict with body, kind, site, host, sk16 (32 slots, 16 bits each), encname (enclosing method name), tok8, tok16."""
    c = canonical(parts)
    host_parts = c[:6]
    origin = c[6]
    body = h64(enc(repr(c)))
    host = h64(enc(repr(host_parts)))
    en = enclosing_name(origin)
    site = h32(enc(en))
    kind = kind_from(prefix, c[0], c[1], c[2], origin)
    sk = minhash(tokens(host_parts))
    head = b32(body, 64) + kind + b32(site, 32) + b32(host, 64)
    s8 = 0
    s16 = 0
    for v in sk:
        s8 = (s8 << 8) | (v & 0xFF)
        s16 = (s16 << 16) | (v & 0xFFFF)
    return dict(
        body=body,
        kind=kind,
        site=site,
        host=host,
        sk16=tuple(v & 0xFFFF for v in sk),
        encname=en,
        tok8=prefix + "#" + head + b32(s8, 256),
        tok16=prefix + "#" + head + b32(s16, 512),
    )


def parse(tok, bits):
    """token -> (prefix, body, kind, site, host, slots) by position."""
    pre, rest = tok.split("#", 1)
    body = unb32(rest[0:13])
    kind = rest[13]
    site = unb32(rest[14:21])
    host = unb32(rest[21:34])
    sk = unb32(rest[34:])
    w = bits
    slots = tuple((sk >> (w * (SLOTS - 1 - j))) & ((1 << w) - 1) for j in range(SLOTS))
    return pre, body, kind, site, host, slots
