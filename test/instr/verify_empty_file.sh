#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

set -e

# Expects one file, which must exist and be empty.
if [ "$#" -ne 1 ]; then
    echo "Usage: $0 <file>"
    exit 1
fi
if [ ! -f "$1" ]; then
    echo "$1 does not exist"
    exit 1
fi
if [ -s "$1" ]; then
    echo "$1 is not empty:"
    head "$1"
    exit 1
fi
