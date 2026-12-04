#!/bin/bash
# Set up "strict mode" for bash
set -euo pipefail

# Create (if needed) + Change into the build directory
mkdir -p candle/build
cd candle/build

# Get the x64 CakeML compiler from here:
curl -OL https://cakeml.org/regression/artefacts/3736/cake-x64.tar.gz
tar xvzf cake-x64.tar.gz --strip-components=1

# By default, the CakeML compiler reserves a few kilobytes for constants and
# code produced by the dynamic compiler. Using Candle requires setting these
# to some megabytes (or hundreds of megabytes for some of the more heavier
# files in HOL Light, such as make_complex.ml).
patch cake.S ../cake.S.patch

# Patching in useful FFI calls
patch basis_ffi.c ../basis_ffi.c.patch

# Build the compiler binary
make

# Create the types.txt file necessary for insulate.py
./cake --types < /dev/null > types.txt 2>&1

# Generate insulate.ml
python3 ../insulate.py types.txt insulate.ml

# Generate candle_boot.cml and copy candle_boot.ml into the build directory
python3 ../boot/gen_candle_boot.py candle_boot.cml
cp ../boot/candle_boot.ml .

# You can now run Candle by writing:
#   $ ./candle.sh
# (without the $) at your prompt. Load the HOL Light sources by writing:
#   > #use "hol.ml";;
# (without > and with double semicolons) in the REPL.
#
