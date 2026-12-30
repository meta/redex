# stable_key_eval

Tools to check and re-measure Redex's stable names
(`libredex/StableClassKey.h`) outside a Redex run. Nothing in a Redex build
depends on them.

- `dump_strings` (C++): the stable names Redex computes for a build's input
  dexes, one `<class>\t<stable name>\t<estimated code units>\t<sketch items>`
  line per compiler-numbered class, the class in the modified UTF-8 Redex
  holds it in. Pass it what the build passes redex-all: the Redex
  configuration (`--config`, read as redex-all reads `-c`, for its
  `jar_loader`, `proguard`, `dup_class_allowlist`, `proguard_map` and
  `use_new_rename_map`), the ProGuard configurations (`-p`, for their
  `-libraryjars`) and the `-j` lists, since library definitions decide how
  references resolve and whether a Kotlin helper's member is an instance
  method, whose module suffix becomes `$MOD`. `--proguard-map=<map>`
  overrides the configuration's map. Two classes the map gives one name get
  two lines with that name, ordered by their names in the input dex; the
  table does not say which is which. A run that fails leaves the output as
  it was.

  ```
  buck2 build fbsource//fbandroid/native/redex-stable/tools/stable_key_eval:dump_strings
  dump_strings -j <jars> -p <proguard config> --config=<redex config> \
    names.tsv <input dexes>
  ```

A change to the rendering or the derivation can change the stable names of
the classes it affects. Before one, and before each Kotlin or D8 default
flip, rerun the unit tests and the build-pair measurement. The measurement's
harness (the pinned build pairs, source truth and scorer) is not checked in
here; it lives with the measurement results its runs recorded.

`buck2 test fbsource//fbandroid/native/redex-stable/tools/stable_key_eval:`
runs the unit tests.
