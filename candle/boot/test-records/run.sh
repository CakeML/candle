#!/bin/bash
set -euo pipefail

test_dir=$(dirname -- "$(readlink -f -- "${BASH_SOURCE[0]}")")

"$test_dir/../../../candle.sh" < "$test_dir/input.ml" | tail -n29 \
  | diff - "$test_dir/expected.txt"
