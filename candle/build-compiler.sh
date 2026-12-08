#!/bin/bash
# Build candle_to_sexp.cake, which compile.sh uses to print Candle source as
# an S-expression. May take up to one minute.
#
# Requires build-instructions.sh to have been run.

# Set up "strict mode" for bash
set -euo pipefail

candle_dir=$(dirname -- "$(readlink -f -- "${BASH_SOURCE[0]}")")
cd "$candle_dir/build"

python3 ../boot/prepend_parser.py ../boot/candle_to_sexp.cml candle_to_sexp.cml
make candle_to_sexp.cake
