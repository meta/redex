#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Generates the description of one Android API level that Redex reads with
`api::AndroidSDK` (service/api-levels/framework_classes_api_<level>.txt), from
that level's platform `android.jar`:

    tools/python/gen_framework_api_file.py \\
        --d8 $ANDROID_HOME/build-tools/36.0.0/d8 --api-level 36 \\
        $ANDROID_HOME/platforms/android-36/android.jar \\
        -o service/api-levels/framework_classes_api_36.txt
"""

import argparse
import io
import os
import subprocess
import sys
import tempfile

import dex


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("android_jar", help="The level's platform android.jar")
    parser.add_argument("--api-level", type=int, required=True)
    parser.add_argument("--d8", required=True, help="The SDK build-tools d8")
    parser.add_argument("-o", "--output", required=True)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    with tempfile.TemporaryDirectory() as dex_dir:
        # Desugaring would describe classes and methods the platform does not
        # have (`$-CC` companions of interfaces, default methods copied into
        # implementors) and drop `java.lang.Record`. Without it, D8 rejects default
        # and static interface methods below min API 24, so the level is passed.
        subprocess.run(
            [
                args.d8,
                "--no-desugaring",
                "--min-api",
                str(args.api_level),
                "--output",
                dex_dir,
                args.android_jar,
            ],
            check=True,
        )
        dexes = sorted(os.listdir(dex_dir))
        if dexes != ["classes.dex"]:
            sys.exit(f"Expected exactly one classes.dex from d8, got {dexes}")
        structure = io.StringIO()
        dex.File(
            os.path.join(dex_dir, "classes.dex"), use_bytecode_format=True
        ).dump_structure(argparse.Namespace(public_only=False), structure)

    with open(args.output, "wb") as f:
        f.write(structure.getvalue().encode())
        # The NUL byte makes source control treat these multi-MB files as
        # binary instead of rendering line diffs for them.
        f.write(b"\0\n")


if __name__ == "__main__":
    main()
