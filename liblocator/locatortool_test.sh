#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

# Usage: locatortool_test.sh <locatortool>
#
# Encodes a locator with the tool, decodes it back, and checks that the
# hexdump mode prints the same bytes as the raw mode plus the NUL.

set -euo pipefail

tool="$1"

raw="$("$tool" e 1234 5 6)"
if [[ -z "$raw" ]]; then
  echo "FAIL: 'e 1234 5 6' printed no locator" >&2
  exit 1
fi

decoded="$(printf '%s\n' "$raw" | "$tool" d)"
expected_decoded="class: 1234
dex  : 5
store: 6"
if [[ "$decoded" != "$expected_decoded" ]]; then
  echo "FAIL: decoding '$raw' printed:" >&2
  echo "$decoded" >&2
  exit 1
fi

hex="$("$tool" e --hex 1234 5 6)"
expected_hex=""
for ((i = 0; i < ${#raw}; i++)); do
  expected_hex+="$(printf '%x' "'${raw:i:1}") "
done
expected_hex+="0 "
if [[ "$hex" != "$expected_hex" ]]; then
  echo "FAIL: 'e --hex 1234 5 6' printed '$hex'," >&2
  echo "expected '$expected_hex'" >&2
  exit 1
fi

echo "PASS: '$raw' round-trips"
