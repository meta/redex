# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

import unittest

import resolve_ref as rr
import stable_name as sn


def name(prefix="a/Feed", body=1, kind="a", site=7, host=100, slots=None):
    if slots is None:
        slots = tuple(range(sn.SLOTS))
    return sn.StableName(prefix, body, kind, site, host, tuple(slots)).text()


def like(base, equal, offset=100):
    """Slots equal to `base` in the first `equal` slots, `base + offset` after;
    two results with different offsets agree only where both equal `base`."""
    return tuple(
        base[j] if j < equal else (base[j] + offset) % 256 for j in range(sn.SLOTS)
    )


BASE = tuple(range(sn.SLOTS))


def index(names, items=64):
    """An index whose classes all have `items` sketch items."""
    return rr.Index(names, {cls: items for cls in names})


class StableNameTest(unittest.TestCase):
    def test_round_trip(self) -> None:
        t = name(body=2**64 - 1, site=2**32 - 1, host=12345, slots=like(BASE, 5))
        self.assertEqual(len(t.split("#")[1]), sn.SUFFIX_WIDTH)
        self.assertEqual(sn.parse(t).text(), t)
        self.assertEqual(sn.parse("L" + t + ";").text(), t)

    def test_wire_format(self) -> None:
        # Numeric fields in fixed-width base32, most significant bit first,
        # zero bits on the left: body 1, site 2**31, host 0, and slot 0 = 1 and
        # slot 31 = 0x80 in a sketch of zeros; the kind is the letter `a`.
        text = (
            "a/Feed#"
            + "aaaaaaaaaaaab"
            + "a"
            + "caaaaaa"
            + "a" * 13
            + "aai"
            + "a" * 47
            + "ea"
        )
        slots = (1,) + (0,) * 30 + (0x80,)
        self.assertEqual(
            sn.parse(text), sn.StableName("a/Feed", 1, "a", 2**31, 0, slots)
        )
        self.assertEqual(name(body=1, site=2**31, host=0, slots=slots), text)

    def test_accepts_non_ascii_prefixes(self) -> None:
        # Dex allows non-ASCII characters in a simple name.
        t = name("a/F\u00e9ed")
        self.assertEqual(sn.parse(t).prefix, "a/F\u00e9ed")

    def test_accepts_prefixes_from_a_proguard_map(self) -> None:
        # A ProGuard map can spell characters dex forbids, such as the `!` of
        # a Kotlin class named `Feed!` with backticks; Redex writes and reads
        # such prefixes.
        t = name("p/Feed!$bind")
        self.assertEqual(sn.parse(t).prefix, "p/Feed!$bind")

    def test_rejects_what_redex_rejects(self) -> None:
        t = name()
        prefix, rest = t.split("#")
        for bad in (
            "#" + rest,  # empty prefix
            prefix + "#" + rest[:-1],  # short
            prefix + "#" + rest[:13] + "z" + rest[14:],  # kind
            prefix + "#" + "7" + rest[1:],  # body above 64 bits
            prefix + "#" + rest[:14] + "7" + rest[15:],  # site above 32 bits
            prefix + "#" + rest[:-1] + "A",  # uppercase
            "com/x/Named;|Lcom/x/Outer#" + rest,  # a regular expression
            "com//x/Feed#" + rest,  # empty segment
            "com.x.Feed#" + rest,  # dotted, not a slash-separated prefix
            "com/x/(Feed|Other)#" + rest,  # a regular expression
            "com/x/Feed$bad name#" + rest,  # a space, as in Redex
        ):
            with self.assertRaises(ValueError, msg=bad):
                sn.parse(bad)

    def test_outer_class(self) -> None:
        self.assertEqual(sn.parse(name("a/Feed$bind")).outer(), "a/Feed")
        self.assertEqual(sn.parse(name("a/Feed$")).outer(), "a/Feed")
        # A package may contain `$`.
        self.assertEqual(sn.parse(name("p$gen/Feed$begin")).outer(), "p$gen/Feed")
        self.assertEqual(sn.parse(name("a/$Feed$run")).outer(), "a/$Feed")


class ResolveTest(unittest.TestCase):
    def test_empty_list(self) -> None:
        self.assertEqual(rr.resolve([], index({})), {})

    def test_exact_takes_every_twin_in_class_name_order(self) -> None:
        idx = index({"La/Feed$2;": name(), "La/Feed$1;": name()})
        self.assertEqual(
            rr.resolve([name()], idx)[name()], (("La/Feed$1;", "La/Feed$2;"), "exact")
        )

    def test_twins_come_in_dex_string_order(self) -> None:
        # U+10400 is a surrogate pair in UTF-16 (D801 DC00), so its modified
        # UTF-8 bytes (ED ...) sort before those of U+FF21 (EF ...), though
        # its code point is larger.
        supplementary = "La/Feed$\U00010400$1;"
        fullwidth = "La/Feed$\uff21$1;"
        idx = index({fullwidth: name(), supplementary: name()})
        self.assertEqual(
            rr.resolve([name()], idx)[name()],
            ((supplementary, fullwidth), "exact"),
        )
        # The same order for names decoded from DEX bytes with
        # `surrogateescape`.
        escaped = "La/Feed$\udced\udca0\udc81\udced\udcb0\udc80$1;"
        idx = index({fullwidth: name(), escaped: name()})
        self.assertEqual(
            rr.resolve([name()], idx)[name()], ((escaped, fullwidth), "exact")
        )
        # And with the two conventions mixed: U+10400 escaped sorts before
        # U+10401 decoded as one code point, as their bytes do.
        next_letter = "La/Feed$\U00010401$1;"
        idx = index({next_letter: name(), escaped: name()})
        self.assertEqual(
            rr.resolve([name()], idx)[name()], ((escaped, next_letter), "exact")
        )

    def test_one_prefix_in_either_decoding_is_one_prefix(self) -> None:
        # Twins in a Java class named U+10400: one name decoded as one code
        # point, the other from DEX bytes with `surrogateescape`. Redex has
        # one prefix, so the row takes both.
        decoded = "a/\U00010400"
        escaped = "a/\udced\udca0\udc81\udced\udcb0\udc80"
        idx = index({"La/\U00010400$1;": name(decoded), "La/b$2;": name(escaped)})
        self.assertEqual(
            rr.resolve([name(decoded)], idx)[name(decoded)],
            (("La/b$2;", "La/\U00010400$1;"), "exact"),
        )
        self.assertEqual(
            rr.resolve([name(escaped)], idx)[name(escaped)],
            (("La/b$2;", "La/\U00010400$1;"), "exact"),
        )

    def test_proguard_map_prefix_resolves(self) -> None:
        idx = index({"Lp/a;": name("p/Feed!$bind")})
        out = rr.resolve([name("p/Feed!$bind"), name()], idx)
        self.assertEqual(out[name("p/Feed!$bind")], (("Lp/a;",), "exact"))
        self.assertEqual(out[name()], ((), "unmatched"))

    def test_invalid_row_is_unmatched(self) -> None:
        idx = index({"La/Feed$1;": name()})
        prefix, rest = name().split("#")
        bad = prefix + "#" + rest[:13] + "z" + rest[14:]
        out = rr.resolve([bad, name()], idx)
        self.assertEqual(out[bad], ((), "unmatched"))
        self.assertEqual(out[name()], (("La/Feed$1;",), "exact"))

    def test_repeated_rows_resolve_once(self) -> None:
        # A row repeated in the list is one row: not two rows with one outer
        # class and host digest, which would leave both unmatched.
        idx = index({"La/Feed$1;": name(body=9, site=8, host=100)})
        row = name(body=1, site=99, host=100)
        out = rr.resolve([row, row], idx)
        self.assertEqual(out, {row: (("La/Feed$1;",), "outer")})

    def test_one_row_in_either_decoding_is_one_row(self) -> None:
        # Both spellings of one edited row in one call: each alone takes the
        # one class at its site, and together they are no rivals.
        decoded = name("a/\U00010400", body=1)
        escaped = name("a/\udced\udca0\udc81\udced\udcb0\udc80", body=1)
        idx = index({"La/X$1;": name("a/\U00010400", body=9)})
        for rows in ([decoded], [escaped], [decoded, escaped]):
            out = rr.resolve(rows, idx)
            for r in rows:
                self.assertEqual(out[r], (("La/X$1;",), "site"), rows)

    def test_both_spellings_of_a_name_are_one_row(self) -> None:
        idx = index({"La/Feed$1;": name(body=2, slots=like(BASE, 2))})
        bare = name(body=1)
        desc = "L" + bare + ";"
        dotted = bare.replace("/", ".")
        out = rr.resolve([bare, desc, dotted], idx)
        for spelling in (bare, desc, dotted):
            self.assertEqual(out[spelling], (("La/Feed$1;",), "site"))
        # One logical row. `resolve_descriptors` takes descriptors only, so it
        # returns `unmatched` for the bare and dotted spellings.
        self.assertEqual(
            rr.resolve_descriptors({desc}, idx), {desc: (("La/Feed$1;",), "site")}
        )
        expected = {
            desc: (("La/Feed$1;",), "site"),
            bare: ((), "unmatched"),
            dotted: ((), "unmatched"),
        }
        self.assertEqual(rr.resolve_descriptors({bare, desc, dotted}, idx), expected)
        self.assertEqual(
            rr.resolve_descriptors(iter([bare, desc, dotted]), idx), expected
        )

    def test_lone_candidate_needs_two_equal_slots(self) -> None:
        row = name(body=1)
        idx = index({"La/Feed$1;": name(body=2, slots=like(BASE, 2))})
        self.assertEqual(rr.resolve([row], idx)[row], (("La/Feed$1;",), "site"))
        for equal in (0, 1):
            idx = index({"La/Feed$1;": name(body=2, slots=like(BASE, equal))})
            self.assertEqual(rr.resolve([row], idx)[row], ((), "ambiguous"))

    def test_refused_lone_candidate_stays_unclaimed(self) -> None:
        # Another row whose site has no class takes it in the outer step.
        idx = index({"La/Feed$1;": name(body=2, host=200, slots=like(BASE, 1))})
        row = name(body=1)
        other = name(prefix="a/Feed$go", body=3, site=8, host=200, slots=like(BASE, 1))
        out = rr.resolve([row, other], idx)
        self.assertEqual(out[row], ((), "ambiguous"))
        self.assertEqual(out[other], (("La/Feed$1;",), "outer"))

    def test_lone_candidate_with_a_rival_row_needs_a_clear_sketch(self) -> None:
        idx = index({"La/Feed$1;": name(body=3, slots=BASE)})
        r1 = name(body=1, slots=like(BASE, 10))
        r2 = name(body=2, slots=like(BASE, 12))
        out = rr.resolve([r1, r2], idx)
        self.assertEqual(out[r1], ((), "ambiguous"))
        self.assertEqual(out[r2], ((), "ambiguous"))
        # One rival clearly closer: it takes the class by its sketch.
        r3 = name(body=4, slots=like(BASE, 28, offset=200))
        out = rr.resolve([r1, r3], idx)
        self.assertEqual(out[r3], (("La/Feed$1;",), "sketch"))
        self.assertEqual(out[r1], ((), "ambiguous"))

    def test_lone_candidate_claimed_is_a_duplicate_when_clear(self) -> None:
        # This row clearly matches the class another row matched exactly, as an
        # older version would: it is `dup`.
        idx = index({"La/Feed$1;": name(body=9, slots=like(BASE, 30))})
        old = name(body=1, slots=BASE)
        new = name(body=9, slots=like(BASE, 30))
        out = rr.resolve([old, new], idx)
        self.assertEqual(out[new], (("La/Feed$1;",), "exact"))
        self.assertEqual(out[old], ((), "dup"))
        # Below the floor, the claimed class is not its match: ambiguous.
        far = name(body=2, slots=like(BASE, 10, offset=200))
        out = rr.resolve([far, new], idx)
        self.assertEqual(out[far], ((), "ambiguous"))
        # With an unclaimed runner-up at the site (22 of 32 slots against 30),
        # the row is still `dup`, not given the runner-up. Without the exact
        # row, it takes the 30-slot class over the 22-slot one.
        idx2 = index(
            {
                "La/Feed$1;": name(body=9, slots=like(BASE, 30)),
                "La/Feed$2;": name(body=3, slots=like(BASE, 22, offset=50)),
            }
        )
        out = rr.resolve([old, new], idx2)
        self.assertEqual(out[old], ((), "dup"))
        self.assertEqual(rr.resolve([old], idx2)[old], (("La/Feed$1;",), "sketch"))

    def test_claimed_site_never_falls_through_to_outer(self) -> None:
        idx = index(
            {
                "La/Feed$1;": name(body=9, host=101),
                "La/Feed$run$1;": name("a/Feed$run", body=5, site=99, host=100),
            }
        )
        row = name(body=1, host=100, slots=like(BASE, 4, offset=200))
        out = rr.resolve([name(body=9, host=101), row], idx)
        self.assertEqual(out[row], ((), "ambiguous"))

    def test_claimed_best_inside_a_tie_is_ambiguous(self) -> None:
        idx = index(
            {
                "La/Feed$1;": name(body=8, slots=like(BASE, 20)),
                "La/Feed$2;": name(body=9, slots=like(BASE, 20)),
            }
        )
        claimer = name(body=8, slots=like(BASE, 20))
        row = name(body=1)
        out = rr.resolve([claimer, row], idx)
        self.assertEqual(out[row], ((), "ambiguous"))

    def test_sketch_pick_needs_floor_and_margins(self) -> None:
        idx = index(
            {
                "La/Feed$1;": name(body=8, slots=like(BASE, 24)),
                "La/Feed$2;": name(body=9, slots=like(BASE, 8)),
            }
        )
        row = name(body=1)
        self.assertEqual(rr.resolve([row], idx)[row], (("La/Feed$1;",), "sketch"))
        # Runner-up within 0.1.
        idx = index(
            {
                "La/Feed$1;": name(body=8, slots=like(BASE, 24)),
                "La/Feed$2;": name(body=9, slots=like(BASE, 22)),
            }
        )
        self.assertEqual(rr.resolve([row], idx)[row], ((), "ambiguous"))
        # Below the 0.5 floor.
        idx = index(
            {
                "La/Feed$1;": name(body=8, slots=like(BASE, 15)),
                "La/Feed$2;": name(body=9, slots=like(BASE, 0)),
            }
        )
        self.assertEqual(rr.resolve([row], idx)[row], ((), "ambiguous"))

    def test_sketch_margin_grows_on_a_small_body(self) -> None:
        # A 6-slot lead (0.19) is a pick with 64 items; with 6 items the margin
        # is 2 / (6 + 2) = 0.25, so 6 slots fail and 9 (0.28) pass.
        def classes(equal1, equal2):
            return {
                "La/Feed$1;": name(body=8, slots=like(BASE, equal1)),
                "La/Feed$2;": name(body=9, slots=like(BASE, equal2)),
            }

        row = name(body=1)
        picked = (("La/Feed$1;",), "sketch")
        self.assertEqual(rr.resolve([row], index(classes(27, 21)))[row], picked)
        self.assertEqual(
            rr.resolve([row], index(classes(27, 21), items=6))[row],
            ((), "ambiguous"),
        )
        self.assertEqual(
            rr.resolve([row], index(classes(27, 18), items=6))[row], picked
        )

    def test_sketch_margin_is_4_slots_from_14_items(self) -> None:
        # 2 / (14 + 2) = 0.125 is 4 slots; 2 / (13 + 2) is more.
        classes = {
            "La/Feed$1;": name(body=8, slots=like(BASE, 24)),
            "La/Feed$2;": name(body=9, slots=like(BASE, 20)),
        }
        row = name(body=1)
        self.assertEqual(
            rr.resolve([row], index(classes, items=14))[row],
            (("La/Feed$1;",), "sketch"),
        )
        self.assertEqual(
            rr.resolve([row], index(classes, items=13))[row], ((), "ambiguous")
        )

    def test_mutual_check_against_a_rival_row(self) -> None:
        # The row matches $1 in 24 slots, the rival in 23 (its other slots
        # differ from both): within the 0.1 margin, so neither takes it.
        idx = index(
            {
                "La/Feed$1;": name(body=8, slots=like(BASE, 24)),
                "La/Feed$2;": name(body=9, slots=like(BASE, 0)),
            }
        )
        row = name(body=1)
        rival = name(body=2, slots=like(BASE, 23, offset=200))
        out = rr.resolve([row, rival], idx)
        self.assertEqual(out[row], ((), "ambiguous"))
        self.assertEqual(out[rival], ((), "ambiguous"))
        # The rival 4 slots behind (0.125): the row takes $1.
        rival = name(body=2, slots=like(BASE, 20, offset=200))
        out = rr.resolve([row, rival], idx)
        self.assertEqual(out[row], (("La/Feed$1;",), "sketch"))

    def test_terminal_abstention_skips_the_outer_step(self) -> None:
        # The site has a class, so an ambiguous row never reaches the outer
        # step, even though a unique class of the outer class has its host.
        outer = {"La/Feed$run$1;": name("a/Feed$run", body=5, site=99, host=100)}
        site = {
            "La/Feed$1;": name(body=8, host=101, slots=like(BASE, 0)),
            "La/Feed$2;": name(body=9, host=102, slots=like(BASE, 0)),
        }
        row = name(body=1, host=100)
        self.assertEqual(rr.resolve([row], index(site | outer))[row], ((), "ambiguous"))
        # Without the site's classes the same row takes the outer step.
        self.assertEqual(
            rr.resolve([row], index(outer))[row], (("La/Feed$run$1;",), "outer")
        )

    def test_outer_step_for_a_renamed_site(self) -> None:
        idx = index(
            {"La/Feed$start$1;": name("a/Feed$start", body=5, site=99, host=100)}
        )
        row = name("a/Feed$begin", body=1, site=7, host=100)
        self.assertEqual(rr.resolve([row], idx)[row], (("La/Feed$start$1;",), "outer"))
        # Two rows with that host: neither.
        other = name("a/Feed$go", body=2, site=8, host=100)
        out = rr.resolve([row, other], idx)
        self.assertEqual(out[row], ((), "unmatched"))
        self.assertEqual(out[other], ((), "unmatched"))
        # An exact match of another row (with another host digest) claims the
        # only candidate: not taken.
        exact = name("a/Feed$start", body=5, site=99, host=555)
        out = rr.resolve([row, exact], idx)
        self.assertEqual(out[exact], (("La/Feed$start$1;",), "exact"))
        self.assertEqual(out[row], ((), "unmatched"))
        # Nor a class another row's site pick claimed.
        at_site = name("a/Feed$start", body=6, site=99, host=555)
        out = rr.resolve([row, at_site], idx)
        self.assertEqual(out[at_site], (("La/Feed$start$1;",), "site"))
        self.assertEqual(out[row], ((), "unmatched"))
        # Another row with the same outer class and host blocks the outer step
        # even though that row's own site has classes (where it is ambiguous).
        with_site = index(
            {
                "La/Feed$start$1;": name("a/Feed$start", body=5, site=99, host=100),
                "La/Feed$go$1;": name(
                    "a/Feed$go", body=8, site=8, host=101, slots=like(BASE, 0)
                ),
                "La/Feed$go$2;": name(
                    "a/Feed$go", body=9, site=8, host=102, slots=like(BASE, 0)
                ),
            }
        )
        at_go = name("a/Feed$go", body=2, site=8, host=100)
        out = rr.resolve([row, at_go], with_site)
        self.assertEqual(out[at_go], ((), "ambiguous"))
        self.assertEqual(out[row], ((), "unmatched"))
        self.assertEqual(
            rr.resolve([row], with_site)[row], (("La/Feed$start$1;",), "outer")
        )
        # Two classes of the outer class with that host: neither.
        two = index(
            {
                "La/Feed$start$1;": name("a/Feed$start", body=5, site=99, host=100),
                "La/Feed$stop$1;": name("a/Feed$stop", body=6, site=98, host=100),
            }
        )
        self.assertEqual(rr.resolve([row], two)[row], ((), "unmatched"))

    def test_equal_similarity_is_ambiguous(self) -> None:
        idx = index(
            {
                "La/Feed$2;": name(body=9, slots=like(BASE, 24)),
                "La/Feed$1;": name(body=8, slots=like(BASE, 24)),
            }
        )
        row = name(body=1)
        self.assertEqual(rr.resolve([row], idx)[row], ((), "ambiguous"))

    def test_exact_only_mode(self) -> None:
        idx = index({"La/Feed$1;": name(), "La/Feed$2;": name(body=2)})
        # A lone candidate at the site, which the full mode takes.
        lone = index({"La/Feed$1;": name(body=2)})
        row = name(body=3)
        self.assertEqual(rr.resolve([row], lone)[row], (("La/Feed$1;",), "site"))
        self.assertEqual(
            rr.resolve([row], lone, exact_only=True)[row], ((), "unmatched")
        )
        self.assertEqual(
            rr.resolve([name()], idx, exact_only=True)[name()],
            (("La/Feed$1;",), "exact"),
        )
        # Every class of a twin set; the reader decides what to apply.
        twins = index({"La/Feed$1;": name(), "La/Feed$2;": name()})
        self.assertEqual(
            rr.resolve([name()], twins, exact_only=True)[name()],
            (("La/Feed$1;", "La/Feed$2;"), "exact"),
        )
