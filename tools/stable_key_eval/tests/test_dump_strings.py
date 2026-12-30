# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""End-to-end tests of `dump_strings` and `check_derivation`."""

import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

PACKAGE = "com/facebook/redextest/stablenames"
NAME = re.compile(r"L(?P<prefix>[^#;]+)#(?P<suffix>[a-z2-7]{86});")


def run(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(args, capture_output=True, text=True)


def parse_name(name: str) -> re.Match[str]:
    m = NAME.fullmatch(name)
    if m is None:
        raise AssertionError(f"not a stable name: {name}")
    return m


class DumpStringsTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.dex = os.environ["DEX_FILE"]

    def dump(self, *options: str, dex: str = "") -> dict[str, list[str]]:
        out = self.tmp / "names.tsv"
        proc = run(os.environ["DUMP_STRINGS"], *options, str(out), dex or self.dex)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        rows = {}
        # Names are modified UTF-8, as the dex spells them.
        for line in out.read_text(errors="surrogateescape").splitlines():
            cls, *rest = line.split("\t")
            rows[cls] = rest
        return rows

    def test_rows(self) -> None:
        rows = self.dump()
        self.assertEqual(sorted(rows), [f"L{PACKAGE}/Feed$1;", f"L{PACKAGE}/Feed$2;"])
        names = set()
        for name, code_units, items in rows.values():
            m = parse_name(name)
            self.assertEqual(m["prefix"], f"{PACKAGE}/Feed")
            # The kind: anonymous class.
            self.assertEqual(m["suffix"][13], "a")
            self.assertGreater(int(code_units), 0)
            self.assertGreater(int(items), 0)
            names.add(name)
        # The two bodies differ, so their names do.
        self.assertEqual(len(names), 2)

    def test_proguard_map_names_the_classes(self) -> None:
        # Redex names classes by their deobfuscated names: `Plain` becomes
        # `Other$1`, which carries an ordinal, and `Feed$1` becomes `Named`,
        # which does not.
        mapping = self.tmp / "mapping.txt"
        dotted = PACKAGE.replace("/", ".")
        mapping.write_text(
            f"{dotted}.Other$1 -> {dotted}.Plain:\n"
            f"{dotted}.Named -> {dotted}.Feed$1:\n"
        )
        rows = self.dump(f"--proguard-map={mapping}")
        self.assertEqual(sorted(rows), [f"L{PACKAGE}/Feed$2;", f"L{PACKAGE}/Other$1;"])
        self.assertEqual(
            parse_name(rows[f"L{PACKAGE}/Other$1;"][0])["prefix"],
            f"{PACKAGE}/Other",
        )

    def test_library_jars_give_redex_alls_names(self) -> None:
        # The name of `UsesLib$1` depends on whether `Lib` shows
        # `draw$ui_graphics` to be an instance method. With the jar,
        # dump_strings must give the name redex-all writes; without it, a
        # different one.
        dex = os.environ["USES_LIB_DEX_FILE"]
        jar = os.pathsep.join((os.environ["LIB_JAR"], os.environ["ANDROID_JAR"]))
        cls = f"L{PACKAGE}/UsesLib$1;"
        config = self.tmp / "config.json"
        # A comment, as Redex configurations have them; both tools read it.
        config.write_text(
            '# stable names\n{"redex": {"passes": []}, "emit_stable_class_keys": true}'
        )
        pg = self.tmp / "proguard.pro"
        pg.write_text("-keep class ** { *; }\n")
        out = self.tmp / "redex-out"
        out.mkdir()
        proc = run(
            os.environ["REDEX_ALL"],
            "-c",
            str(config),
            "-o",
            str(out),
            "-p",
            str(pg),
            "-j",
            jar,
            dex,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        keys = (out / "meta" / "redex-stable-class-keys.txt").read_text()
        redex_all = dict(line.split("\t") for line in keys.splitlines())
        with_jar = self.dump("-j", jar, f"--config={config}", dex=dex)
        self.assertEqual(with_jar[cls][0], redex_all[cls])
        # The same jar given through ProGuard `-libraryjars` must give the same
        # name as `-j`.
        pg_jars = self.tmp / "libraries.pro"
        pg_jars.write_text(f"-libraryjars {jar}\n")
        from_pg = self.dump(f"--proguard-config={pg_jars}", dex=dex)
        self.assertEqual(from_pg[cls][0], redex_all[cls])
        self.assertNotEqual(self.dump(dex=dex)[cls][0], redex_all[cls])

    def test_proguard_map_from_the_config(self) -> None:
        mapping = self.tmp / "mapping.txt"
        dotted = PACKAGE.replace("/", ".")
        mapping.write_text(f"{dotted}.Named -> {dotted}.Feed$1:\n")
        config = self.tmp / "config.json"
        config.write_text('{"proguard_map": "%s"}' % mapping)
        rows = self.dump(f"--config={config}")
        self.assertEqual(sorted(rows), [f"L{PACKAGE}/Feed$2;"])

    def test_failure_keeps_earlier_output(self) -> None:
        out = self.tmp / "names.tsv"
        out.write_text("earlier\n")
        proc = run(
            os.environ["DUMP_STRINGS"],
            "-j",
            str(self.tmp / "absent.jar"),
            str(out),
            self.dex,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(out.read_text(), "earlier\n")
        self.assertEqual(sorted(p.name for p in self.tmp.iterdir()), ["names.tsv"])

    def test_writes_under_a_umask_that_denies_writing(self) -> None:
        # The temporary file the run creates is read-only under this umask,
        # but the descriptor that created it writes it.
        out = self.tmp / "names.tsv"
        proc = subprocess.run(
            [os.environ["DUMP_STRINGS"], str(out), self.dex],
            capture_output=True,
            text=True,
            preexec_fn=lambda: os.umask(0o222),
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Feed$1", out.read_text())

    def test_refuses_to_overwrite_an_included_configuration(self) -> None:
        included = self.tmp / "included.pro"
        included.write_text("-dontobfuscate\n")
        pg = self.tmp / "main.pro"
        pg.write_text(f"-include {included}\n")
        proc = run(os.environ["DUMP_STRINGS"], "-p", str(pg), str(included), self.dex)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertEqual(included.read_text(), "-dontobfuscate\n")

    def test_refuses_a_directory_as_output(self) -> None:
        out = self.tmp / "out"
        out.mkdir()
        proc = run(os.environ["DUMP_STRINGS"], str(out), self.dex)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertTrue(out.is_dir())

    def test_a_failed_load_leaves_no_temporary_file(self) -> None:
        bad = self.tmp / "bad.dex"
        bad.write_bytes(b"dex\n035\0" + b"\0" * 100)
        out = self.tmp / "names.tsv"
        proc = run(os.environ["DUMP_STRINGS"], str(out), str(bad))
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(sorted(p.name for p in self.tmp.iterdir()), ["bad.dex"])

    def test_unwritable_records_keep_earlier_output(self) -> None:
        out = self.tmp / "names.tsv"
        out.write_text("earlier\n")
        records = self.tmp / "absent" / "names.rec"
        proc = run(
            os.environ["DUMP_STRINGS"], f"--render={records}", str(out), self.dex
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(out.read_text(), "earlier\n")

    def test_outputs_through_a_dangling_link_stay(self) -> None:
        # The table is a link to a file not created yet, and the run fails:
        # neither the link nor its target changes.
        target = self.tmp / "target.tsv"
        link = self.tmp / "link.tsv"
        link.symlink_to(target)
        records = self.tmp / "absent" / "names.rec"
        proc = run(
            os.environ["DUMP_STRINGS"], f"--render={records}", str(link), self.dex
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertTrue(link.is_symlink())
        self.assertFalse(target.exists())

    def test_refuses_to_overwrite_a_library_jar(self) -> None:
        jar = self.tmp / "library.jar"
        shutil.copyfile(os.environ["ANDROID_JAR"], jar)
        before = jar.read_bytes()
        proc = run(os.environ["DUMP_STRINGS"], "-j", str(jar), str(jar), self.dex)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        pg = self.tmp / "libraries.pro"
        pg.write_text(f"-libraryjars {jar}\n")
        proc = run(os.environ["DUMP_STRINGS"], "-p", str(pg), str(jar), self.dex)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertEqual(jar.read_bytes(), before)

    def test_refuses_outputs_it_would_clobber(self) -> None:
        mapping = self.tmp / "mapping.txt"
        mapping.write_text("")
        unreadable = self.tmp / "unreadable"
        unreadable.write_bytes(b"dex\n035\0")
        unreadable.chmod(0o200)
        for out, options in [
            (str(self.tmp / "out.dex"), []),
            (self.dex, []),
            (str(mapping), [f"--proguard-map={mapping}"]),
        ] + ([] if os.access(unreadable, os.R_OK) else [(str(unreadable), [])]):
            proc = run(os.environ["DUMP_STRINGS"], *options, out, self.dex)
            self.assertEqual(proc.returncode, 2, out)
        self.assertEqual(unreadable.stat().st_size, 8)
        # A link to an input, or to a dex not written yet.
        to_dex = self.tmp / "to_dex.tsv"
        to_dex.symlink_to(self.dex)
        dangling = self.tmp / "dangling.tsv"
        dangling.symlink_to(self.tmp / "new.dex")
        for out in [to_dex, dangling]:
            proc = run(os.environ["DUMP_STRINGS"], str(out), self.dex)
            self.assertEqual(proc.returncode, 2, out)
        self.assertFalse((self.tmp / "new.dex").exists())

    def test_render_matches_the_reference_code(self) -> None:
        if shutil.which("gcc") is None:
            self.skipTest("check_derivation compiles ref/fnv.c with gcc")
        rows = self.dump(f"--render={self.tmp / 'names.rec'}")
        records = (self.tmp / "names.rec").read_bytes()
        # One `t` field per sketch item.
        self.assertEqual(
            records.count(b"\nt "),
            sum(int(items) for _, _, items in rows.values()),
        )
        proc = run(os.environ["CHECK_DERIVATION"], str(self.tmp / "names.rec"))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("2 names, 0 differ", proc.stdout)

        # One changed character of one name is a difference.
        start = records.index(b"token ")
        start = records.index(b"#", start) + 1
        changed = b"b" if records[start : start + 1] != b"b" else b"c"
        bad = self.tmp / "bad.rec"
        bad.write_bytes(records[:start] + changed + records[start + 1 :])
        proc = run(os.environ["CHECK_DERIVATION"], str(bad))
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("2 names, 1 differ", proc.stdout)

    def test_names_outside_ascii_match_the_reference_code(self) -> None:
        if shutil.which("gcc") is None:
            self.skipTest("check_derivation compiles ref/fnv.c with gcc")
        # `Digits$1` implements `Function\u0661`, a legal Java name whose last
        # character (ARABIC-INDIC DIGIT ONE) is not the ASCII `1` of Kotlin's
        # `Function1`, so `Digits$1` is an anonymous class. `\U00010400Host$1`
        # is named with a letter outside the Basic Multilingual Plane.
        records = self.tmp / "digits.rec"
        self.dump(f"--render={records}", dex=os.environ["DIGITS_DEX_FILE"])
        proc = run(os.environ["CHECK_DERIVATION"], str(records))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("2 names, 0 differ", proc.stdout)

        # A mismatch report must show the class name's non-UTF-8 bytes as `\xNN`
        # escapes.
        data = records.read_bytes()
        # U+10400 in modified UTF-8: two 3-byte surrogates.
        host = b"\xed\xa0\x81\xed\xb0\x80Host$1"
        start = data.index(b"token ", data.index(host))
        start = data.index(b"#", start) + 1
        changed = b"b" if data[start : start + 1] != b"b" else b"c"
        bad = self.tmp / "bad.rec"
        bad.write_bytes(data[:start] + changed + data[start + 1 :])
        proc = run(os.environ["CHECK_DERIVATION"], str(bad))
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertIn("2 names, 1 differ", proc.stdout)
        self.assertIn(r"\xed\xa0\x81\xed\xb0\x80Host$1", proc.stdout)

    def test_resolve_matches_the_reference_resolver(self) -> None:
        rows = self.tmp / "rows"
        names = [name for name, _, _ in self.dump().values()]
        # A row with one body-digest character changed.
        i = names[0].index("#") + 1
        edited = names[0][:i] + ("c" if names[0][i] == "b" else "b") + names[0][i + 1 :]
        malformed = names[0][:-2] + ";"
        rows.write_text("".join(r + "\n" for r in names + [edited, malformed]))
        for exact in ([], ["--exact"]):
            self.dump(f"--resolve={rows}", *exact)
            resolved = (self.tmp / "rows.resolved").read_text().splitlines()
            self.assertEqual(
                resolved[0], "mode\texact_only" if exact else "mode\tall_steps"
            )
            self.assertEqual(len(resolved), 1 + len(names) + 2)
            # The original row claims the changed row's class exactly, so the
            # changed row is `dup`; with `--exact` it is `unmatched`.
            self.assertIn(f"{edited}\t{'unmatched' if exact else 'dup'}\t", resolved)
            proc = run(
                os.environ["COMPARE_RESOLVERS"],
                str(self.tmp / "names.tsv"),
                str(rows),
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_resolve_with_two_classes_one_name(self) -> None:
        # The map gives `Feed$2` the name `Feed$1`: two classes, one name.
        mapping = self.tmp / "mapping.txt"
        dotted = PACKAGE.replace("/", ".")
        mapping.write_text(f"{dotted}.Feed$1 -> {dotted}.Feed$2:\n")
        names = self.tmp / "names.tsv"
        rows = self.tmp / "rows"
        proc = run(
            os.environ["DUMP_STRINGS"],
            f"--proguard-map={mapping}",
            str(names),
            self.dex,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        lines = names.read_text().splitlines()
        self.assertEqual(
            [line.split("\t")[0] for line in lines], [f"L{PACKAGE}/Feed$1;"] * 2
        )
        rows.write_text("".join(line.split("\t")[1] + "\n" for line in lines))
        for exact in ([], ["--exact"]):
            proc = run(
                os.environ["DUMP_STRINGS"],
                f"--proguard-map={mapping}",
                f"--resolve={rows}",
                *exact,
                str(names),
                self.dex,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            proc = run(os.environ["COMPARE_RESOLVERS"], str(names), str(rows))
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
