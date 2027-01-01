# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""The reference resolver: the matching rule for a list's stable-name rows,
the rule of Redex's `stable_class_key::resolve` (`libredex/StableClassKey.h`)
in Python.

`Index(names, items)` indexes the build being optimized: `names` maps each
numbered class to its stable name text, `items` each class to the number of
sketch items of its rendering (one per sketch token, `dump_strings`'s fourth
column). Pass one list at a time to the resolver. `resolve` treats bare, dotted
and descriptor spellings of a name as one row; `resolve_descriptors` takes
descriptors only, and any other row is `unmatched`. Both return
`{row: (classes, how)}` under every spelling given, `how` being exact, site,
sketch, outer, dup, ambiguous or unmatched. One descriptor given in both
decodings of its prefix is resolved once, so count rows by `dex_order` of their
descriptor, not by dict entries. A row that is not a valid stable name is
`unmatched`, as in Redex. `exact_only` runs the exact step alone, as Redex's
exact-only mode does, and returns every class of a twin set.

This is the matcher only. What a list does with the result is the policy of
the list's reader, not this module's.

The index sorts caller-supplied class keys with `dex_order`. For Redex's
ordering, use keys ordered by deobfuscated name and then by input dex name. This
keeps exact matches with the same displayed name distinct. Prefixes are compared
the same way: by UTF-16 code units, so two Python decodings of one
modified-UTF-8 DEX name sort and compare alike. This matches Redex's byte order
for NUL-free modified UTF-8. Unlike Redex, it also equates a standard-UTF-8 and
a modified-UTF-8 spelling of one supplementary character.

The rules:
- Distinct rows first, by `dex_order` of their descriptor; each is resolved
  once.
- Exact: every class with the row's prefix and body. These classes are claimed.
- Site (prefix, kind, site), for a row the exact step left:
  - a lone candidate (one class there, unclaimed, and no other unresolved row
    of the list at that site) is taken (`site`) if at least 2 of its 32 slots
    equal the row's (`LONE_SIM`), else the row is `ambiguous` and the class
    stays unclaimed;
  - otherwise the best candidate must match at least half the slots. The row
    must lead by at least the margin in two comparisons: against its next-best
    class, and against every rival row's score on the best class. A tie fails.
    The margin is max(0.1, 2 / (n + 2)) for the best class's n items, a
    heuristic chosen by measurement: one edited item can change a larger share
    of a small class's sketch, so a small lead can occur by chance. The row does
    not store its item count; use the best candidate's count instead;
  - a claimed best class drops the row: `dup` if it is the row's clear match,
    else `ambiguous`; the row is never redirected to the runner-up;
  - not clear: `ambiguous`. A row whose site has any class never reaches the
    outer step.
  Site and sketch picks use only the exact step's claims, so row order does not
  matter; their picks are then claimed before the outer step.
- Outer, only for a row whose site has no class: the one class of the outer
  class with the row's host digest, if it is unclaimed and the row is the only
  row of the list with that (outer, host) (`outer`).
- Everything else: `unmatched`.
"""

from collections import Counter, defaultdict

import stable_name as sn

T_SIM, M_SIM = 0.5, 0.1
# The similarity a lone candidate needs, 2 equal slots (Redex's
# `LONE_CLASS_FLOOR`).
LONE_SIM = 2 / sn.SLOTS


def dex_order(name: str) -> bytes:
    """A sort key of UTF-16 code units, so two Python decodings of one
    modified-UTF-8 DEX name sort and compare alike. This matches Redex's byte
    order for NUL-free modified UTF-8, and no class name holds NUL. Unlike
    Redex, it also equates a standard-UTF-8 and a modified-UTF-8 spelling of
    one supplementary character. The same character must compare equal whether
    Python represents it as one code point or as escaped dex bytes. Recover
    those bytes before comparing UTF-16 code units."""
    try:
        name = name.encode("utf-8", "surrogateescape").decode("utf-8", "surrogatepass")
    except UnicodeError:
        # Already decoded with `surrogatepass`: its surrogates are code units.
        pass
    return name.encode("utf-16-be", "surrogatepass")


def body_key(n: sn.StableName) -> tuple[bytes, int]:
    return dex_order(n.prefix), n.body


def site_key(n: sn.StableName) -> tuple[bytes, str, int]:
    return dex_order(n.prefix), n.kind, n.site


def host_key(n: sn.StableName) -> tuple[bytes, int]:
    return dex_order(n.outer()), n.host


def margin(items: int) -> float:
    """The sketch margin a pick needs when the best candidate has `items`."""
    return max(M_SIM, 2 / (items + 2))


class Index:
    def __init__(self, names: dict[str, str], items: dict[str, int]) -> None:
        self.by_body = defaultdict(list)
        self.by_site = defaultdict(list)
        self.by_host = defaultdict(list)
        self.slots = {}
        self.items = {cls: items[cls] for cls in names}
        for cls in sorted(names, key=dex_order):
            n = sn.parse(names[cls])
            self.by_body[body_key(n)].append(cls)
            self.by_site[site_key(n)].append(cls)
            self.by_host[host_key(n)].append(cls)
            self.slots[cls] = n.slots


def parsed(rows) -> dict[str, sn.StableName]:
    P = {}
    for r in rows:
        try:
            P[r] = sn.parse(r)
        except ValueError:
            pass
    return P


def descriptor(row: str) -> str:
    """An `L...;` row stays as is; any other row gets dots replaced by slashes
    and is wrapped in `L...;`, so alternate spellings do not compete."""
    if len(row) >= 2 and row[0] == "L" and row[-1] == ";":
        return row
    return "L" + row.replace(".", "/") + ";"


def resolve(
    rows, index: Index, exact_only: bool = False
) -> dict[str, tuple[tuple[str, ...], str]]:
    forms = {r: descriptor(r) for r in set(rows)}
    out = resolve_descriptors(set(forms.values()), index, exact_only)
    return {r: out[d] for r, d in forms.items()}


def resolve_descriptors(  # noqa: C901
    rows, index: Index, exact_only: bool = False
) -> dict[str, tuple[tuple[str, ...], str]]:
    unique = set(rows)
    P = parsed(sorted(r for r in unique if r.startswith("L") and r.endswith(";")))
    invalid = sorted(unique - P.keys())
    # Pick one spelling per `dex_order` key (the smallest) before resolving, so
    # that two decodings of one descriptor do not compete; answer under every
    # spelling.
    first = {}
    for r in sorted(P):
        first.setdefault(dex_order(r), r)
    spelling = {r: first[dex_order(r)] for r in P}
    R = sorted(set(spelling.values()))
    out: dict[str, tuple[tuple[str, ...], str]] = {
        r: ((), "unmatched") for r in invalid
    }
    claimed = set()
    for r in R:
        exact = index.by_body.get(body_key(P[r]))
        if exact:
            out[r] = (tuple(exact), "exact")
            claimed.update(exact)
    if exact_only:
        for r in R:
            out.setdefault(r, ((), "unmatched"))
        for r, s in spelling.items():
            out[r] = out[s]
        return out
    unresolved = [r for r in R if r not in out]
    at_site = defaultdict(list)
    for r in unresolved:
        at_site[site_key(P[r])].append(r)
    picks = {}
    no_site = []
    for r in unresolved:
        p = P[r]
        S = index.by_site.get(site_key(p), [])
        if not S:
            no_site.append(r)
            continue
        rivals = [x for x in at_site[site_key(p)] if x != r]
        if len(S) == 1 and not rivals and S[0] not in claimed:
            if sn.similarity(p.slots, index.slots[S[0]]) >= LONE_SIM:
                picks[r] = ((S[0],), "site")
            else:
                out[r] = ((), "ambiguous")
            continue
        scored = sorted(
            ((sn.similarity(p.slots, index.slots[q]), q) for q in S),
            key=lambda x: (-x[0], dex_order(x[1])),
        )
        s1, c1 = scored[0]
        s2 = scored[1][0] if len(scored) > 1 else 0.0
        o = max(
            (sn.similarity(P[x].slots, index.slots[c1]) for x in rivals), default=0.0
        )
        m = margin(index.items[c1])
        clear = s1 >= T_SIM and s1 - s2 >= m and s1 - o >= m
        if c1 in claimed:
            out[r] = ((), "dup" if clear else "ambiguous")
        elif clear:
            picks[r] = ((c1,), "sketch")
        else:
            out[r] = ((), "ambiguous")
    out.update(picks)
    claimed |= {p[0][0] for p in picks.values()}
    host_rows = Counter(host_key(P[r]) for r in R)
    for r in no_site:
        key = host_key(P[r])
        H = index.by_host.get(key, [])
        if len(H) == 1 and H[0] not in claimed and host_rows[key] == 1:
            out[r] = ((H[0],), "outer")
        else:
            out[r] = ((), "unmatched")
    for r, s in spelling.items():
        out[r] = out[s]
    return out
