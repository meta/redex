# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

# pyre-strict

import os
import re
import tempfile
import unittest

import zstandard
from stable_class_keys import (
    classes_by_stable_name,
    read_stable_class_keys,
    STABLE_NAME_DESCRIPTOR,
    stable_name_descriptor,
)


def suffix(body: str = "a" * 13, kind: str = "d", site: str = "a" * 7) -> str:
    """86 characters after `#`; host and sketch at their largest values."""
    return body + kind + site + "p" + "7" * 12 + "b" + "7" * 51


SUFFIX: str = suffix()

KEYS: str = f"""Lcom/x/Feed$$ExternalSyntheticLambda7;\tLcom/x/Feed$#{SUFFIX};
Lcom/x/Feed$1;\tLcom/x/Feed#{suffix(kind="a")};
Lcom/x/Feed$2;\tLcom/x/Feed#{suffix(kind="a")};
Lcom/x/Merged;\tLcom/x/Merged;
Lcom/x/Merged;\tLcom/x/Feed$bind#{suffix(kind="k")};
Lcom/redex/Outlined$0$1;\t-
"""


class StableNameDescriptorTest(unittest.TestCase):
    def test_a_bare_name_in_either_spelling_gives_its_descriptor(self) -> None:
        descriptor = f"Lcom/x/Feed$#{SUFFIX};"
        for text in [descriptor, f"com/x/Feed$#{SUFFIX}", f"com.x.Feed$#{SUFFIX}"]:
            self.assertEqual(stable_name_descriptor(text), descriptor, text)

    def test_a_descriptor_is_read_as_written(self) -> None:
        # Its `.` stays, and Redex rejects a prefix with `.`.
        self.assertIsNone(stable_name_descriptor(f"Lcom.x.Feed$#{SUFFIX};"))

    def test_a_prefix_redex_rejects_is_no_stable_name(self) -> None:
        texts = [f"L/a/Feed#{SUFFIX};", f"La//Feed#{SUFFIX};", f"La/Feed/#{SUFFIX};"]
        texts += [f"{prefix}#{SUFFIX}" for prefix in ["/a/Feed", "a/Feed/", "a..Feed"]]
        texts += [f"a/Fe{c}ed#{SUFFIX}" for c in ";[():, \n\0"]
        for text in texts:
            self.assertIsNone(stable_name_descriptor(text), repr(text))

    def test_a_prefix_may_hold_any_other_character(self) -> None:
        for prefix in [
            "Feed",
            "a/Fe\ted",
            "a/Fe\red",
            "a/Fe!ed",
            "a/Fe-ed",
            "p/\U0001d538",
        ]:
            name = f"{prefix}#{SUFFIX}"
            self.assertEqual(stable_name_descriptor(name), f"L{name};", repr(name))

    def test_fields_at_their_largest_values_and_every_kind_are_a_stable_name(
        self,
    ) -> None:
        for kind in "dkao":
            name = (
                f"a/Feed#{suffix(body='p' + '7' * 12, kind=kind, site='d' + '7' * 6)}"
            )
            self.assertEqual(stable_name_descriptor(name), f"L{name};")

    def test_text_redex_rejects_is_no_stable_name(self) -> None:
        for text in [
            "com/x/Feed$1",
            "Lcom/x/Feed$1;",
            f"#{SUFFIX}",
            f"L#{SUFFIX};",
            f"a#b#{SUFFIX}",
            f"a/Feed#{SUFFIX[:-1]}",
            f"a/Feed#{SUFFIX}a",
            f"a/Feed#{SUFFIX.upper()}",
            f"a/Feed#{SUFFIX};",
            f"a/Feed#{SUFFIX[:-1]}0",
            f"a/Feed#{SUFFIX[:-1]}8",
            # A kind Redex never writes.
            f"a/Feed#{suffix(kind='b')}",
            # A bit above a field's width: body, site, host, sketch.
            f"a/Feed#{suffix(body='q' + 'a' * 12)}",
            f"a/Feed#{suffix(site='e' + 'a' * 6)}",
            f"a/Feed#{SUFFIX[:21]}q{SUFFIX[22:]}",
            f"a/Feed#{SUFFIX[:34]}c{SUFFIX[35:]}",
        ]:
            self.assertIsNone(stable_name_descriptor(text), text)

    def test_the_descriptor_pattern_embeds_without_groups(self) -> None:
        self.assertEqual(re.compile(STABLE_NAME_DESCRIPTOR).groups, 0)


class ReadStableClassKeysTest(unittest.TestCase):
    def setUp(self) -> None:
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.dir: str = temp_dir.name

    def _write(self, name: str, data: bytes) -> str:
        path = os.path.join(self.dir, name)
        with open(path, "wb") as output:
            output.write(data)
        return path

    def test_reads_plain_and_compressed_files_alike(self) -> None:
        plain = self._write("redex-stable-class-keys.txt", KEYS.encode())
        compressed = self._write(
            "redex-stable-class-keys.txt.zst",
            zstandard.ZstdCompressor().compress(KEYS.encode()),
        )
        rows = read_stable_class_keys(plain)
        self.assertEqual(
            rows[0],
            (
                "Lcom/x/Feed$$ExternalSyntheticLambda7;",
                f"Lcom/x/Feed$#{SUFFIX};",
            ),
        )
        self.assertEqual(rows[-1], ("Lcom/redex/Outlined$0$1;", "-"))
        self.assertEqual(len(rows), 6)
        self.assertEqual(read_stable_class_keys(compressed), rows)

    def test_an_empty_file_has_no_lines(self) -> None:
        self.assertEqual(read_stable_class_keys(self._write("keys.txt", b"")), [])
        empty = zstandard.ZstdCompressor().compress(b"")
        self.assertEqual(read_stable_class_keys(self._write("keys.txt.zst", empty)), [])

    def test_concatenated_frames_read_as_one_file(self) -> None:
        compressor = zstandard.ZstdCompressor()
        lines = KEYS.encode().splitlines(keepends=True)
        data = compressor.compress(b"".join(lines[:2])) + compressor.compress(
            b"".join(lines[2:])
        )
        self.assertEqual(
            read_stable_class_keys(self._write("keys.txt.zst", data)),
            read_stable_class_keys(self._write("keys.txt", KEYS.encode())),
        )

    def test_a_compressed_file_that_ends_inside_a_frame_fails(self) -> None:
        data = zstandard.ZstdCompressor().compress(KEYS.encode())
        for cut in [4, len(data) - 1]:
            path = self._write("keys.txt.zst", data[:cut])
            with self.assertRaisesRegex(ValueError, "ends inside a zstd frame"):
                read_stable_class_keys(path)

    def test_reads_utf8_class_names(self) -> None:
        # U+10400 as UTF-8 writes it: one 4-byte sequence.
        name = b"Lp/\xf0\x90\x90\x80$1;"
        rows = read_stable_class_keys(self._write("keys.txt", name + b"\t-\n"))
        self.assertEqual(rows, [("Lp/\U00010400$1;", "-")])

    def test_rejects_modified_utf8_surrogate_pairs(self) -> None:
        # U+10400 as modified UTF-8 writes it: two encoded surrogates, which
        # a UTF-8 key file never holds.
        name = b"Lp/\xed\xa0\x81\xed\xb0\x80$1;"
        path = self._write("keys.txt", name + b"\t-\n")
        with self.assertRaisesRegex(ValueError, "keys.txt:1: not UTF-8"):
            read_stable_class_keys(path)

    def test_a_name_may_hold_any_character_dex_allows(self) -> None:
        row = "Lp/A\u1680B$1;\t-\n"
        rows = read_stable_class_keys(self._write("keys.txt", row.encode()))
        self.assertEqual(rows, [("Lp/A\u1680B$1;", "-")])

    def test_a_line_of_any_other_shape_fails_with_its_number(self) -> None:
        for line in [
            b"Lcom/x/Feed$1;",
            b"Lcom/x/Feed$1;\t-\t-",
            b"com/x/Feed$1\t-",
            b"Lcom.x.Feed$1;\t-",
            b"Lcom//Feed$1;\t-",
            b"Lcom/x/Feed$1;\tLcom.x.Other;",
            f"Lcom/x/Feed$1;\tcom/x/Feed#{SUFFIX}".encode(),
            f"Lcom/x/Feed$1;\tLcom.x.Feed#{SUFFIX};".encode(),
            b"Lcom/x/\xff;\t-",
            # A lone surrogate.
            b"Lcom/x/\xed\xa0\x81;\t-",
        ]:
            path = self._write("keys.txt", b"Lcom/x/A;\t-\n" + line + b"\n")
            with self.assertRaisesRegex(ValueError, "keys.txt:2:", msg=repr(line)):
                read_stable_class_keys(path)

    def test_only_a_newline_ends_a_line(self) -> None:
        # Redex ends lines with `\n` only. A `\r` is part of its line, so each
        # input below has a malformed first line, even `\r` right before `\n`.
        for data in [b"Lcom/x/A;\t-\rLcom/x/B;\t-\n", b"Lcom/x/A;\t-\r\n"]:
            path = self._write("keys.txt", data)
            with self.assertRaisesRegex(ValueError, "keys.txt:1:", msg=repr(data)):
                read_stable_class_keys(path)

    def test_plain_names_with_hash(self) -> None:
        # A ProGuard map can restore a Kotlin class name with `#`, such as
        # `p/Part#x`, and Redex writes it in either column as a plain
        # descriptor. The other values are valid class descriptors that miss
        # the stable-name form, so they are plain class names too. One has a
        # cut suffix, some have a prefix character a stable name forbids, and
        # one has a site field starting with `e`, which sets bit 32, outside
        # the field's bits 0 to 31.
        values = [
            "Lp/Part#x;",
            "Lp/Inner#y;",
            f"Lcom/x/Feed#{SUFFIX[:-1]};",
            f"Lcom/x/Feed#{suffix(site='e' + 'a' * 6)};",
            *[f"Lcom/x/Fe{c}ed#{SUFFIX};" for c in "():, \0"],
        ]
        lines = [("Lp/Part#x;", value) for value in values]
        lines.append((f"Lcom/x/Feed#{SUFFIX};", "Lcom/x/Feed$1;"))
        data = "".join(f"{output}\t{value}\n" for output, value in lines)

        rows = read_stable_class_keys(self._write("keys.txt", data.encode()))

        self.assertEqual(rows, lines)
        self.assertEqual(classes_by_stable_name(rows), {})


class ClassesByStableNameTest(unittest.TestCase):
    def test_a_name_maps_to_the_classes_that_carry_it_each_once(self) -> None:
        anonymous = f"Lcom/x/Feed#{suffix(kind='a')};"
        member = f"Lcom/x/Feed$bind#{suffix(kind='k')};"
        rows = [
            ("Lcom/x/Feed$1;", anonymous),
            ("Lcom/x/Feed$2;", anonymous),
            ("Lcom/x/Merged;", "Lcom/x/Merged;"),
            ("Lcom/x/Merged;", member),
            ("Lcom/x/Merged;", member),
            ("Lcom/redex/Outlined$0$1;", "-"),
        ]
        self.assertEqual(
            classes_by_stable_name(rows),
            {
                anonymous: ["Lcom/x/Feed$1;", "Lcom/x/Feed$2;"],
                member: ["Lcom/x/Merged;"],
            },
        )

    def test_only_a_complete_stable_name_counts(self) -> None:
        # A ProGuard map can restore a Kotlin class name with `#`, such as
        # `p/Part#x`. `Lp/Part#x;` and a name with a cut suffix are plain class
        # names, so of the three values only the complete stable name is
        # indexed.
        stable = f"Lp/Part$1#{SUFFIX};"
        rows = [
            ("Lp/Part#x;", "Lp/Part#x;"),
            ("Lp/Part#x;", stable),
            ("Lp/Part#x;", f"Lcom/x/Feed#{SUFFIX[:-1]};"),
        ]
        self.assertEqual(classes_by_stable_name(rows), {stable: ["Lp/Part#x;"]})
