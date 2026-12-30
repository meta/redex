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
  table does not say which is which. Every output is written in full before
  any replaces its file, so a run that fails before that leaves the outputs
  as they were. The renames are separate and run in order (the table, the
  `--render` file, the `--resolve` output): if one fails, the outputs before
  it have already been replaced. `--render=<file>` also writes each class's
  canonical rendering and the inputs of its name; `--resolve=<rows>` resolves
  a list of stable names on the build with Redex's resolver
  (`stable_class_key::resolve`; `--exact` for its exact-only mode).

  ```
  buck2 build fbsource//fbandroid/native/redex-stable/tools/stable_key_eval:dump_strings
  dump_strings -j <jars> -p <proguard config> --config=<redex config> \
    --render=names.rec names.tsv <input dexes>
  ```

- `check_derivation.py`: recomputes every name from the rendering with the
  reference code in `ref/` (`v6key.py` and `fnv.c`: the hash, MinHash, kind
  and base32 code of the prototype the stable-name rules were measured with,
  reformatted, its compiler call made to fail on an error, its docstrings
  corrected, its Kotlin function interface names read with ASCII digits only)
  and fails on any byte that differs from what Redex wrote. Needs gcc.

  ```
  python3 check_derivation.py names.rec
  ```

- `resolve_ref.py`: the reference resolver, the matching rule of Redex's
  `stable_class_key::resolve` in Python (restated in its docstring); what
  each list does with a match is its reader's policy.
  A change to the rendering or the derivation can change the stable names of
  the classes it affects; a change to the resolver changes which rows match. Before either, and before
  each Kotlin or D8 default flip, rerun the unit tests and the build-pair
  measurement. The measurement's harness (the pinned build pairs, source
  truth and scorer) is not checked in here; it lives with the measurement
  results its runs recorded.
- `compare_resolvers.py`: resolves a list of stable names on a build with
  `resolve_ref.py`, in the mode `dump_strings --resolve` recorded, and fails
  on any row whose match or classes differ from Redex's.

  ```
  dump_strings -j <jars> -p <proguard config> --config=<redex config> \
    --resolve=rows names.tsv <input dexes of the build>
  python3 compare_resolvers.py names.tsv rows
  ```

- `stable_name.py`: the text form, in pure Python.

`buck2 test fbsource//fbandroid/native/redex-stable/tools/stable_key_eval:`
runs the unit tests.
