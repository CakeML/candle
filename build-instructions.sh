#!/bin/bash
# Set up "strict mode" for bash
set -euo pipefail

# Configuration

VERSION=3755

# Candle requires larger buffers for constants and code produced
# by the dynamic compiler
DATA_BUFFER_SIZE=655360000
CODE_BUFFER_SIZE=524288000

# Change into the directory of this file (assumed to be at Candle's root
# directory)
cd "$(dirname "$0")"

# Create (if needed) + Change into the build directory
mkdir -p candle/build
cd candle/build

# Download x64 or arm8 CakeML compiler
ARCH=$(uname -m)
case "$ARCH" in
  x86_64)  CAKE_ARCH=x64 ;;
  aarch64|arm64)
      CAKE_ARCH=arm8
      # On AArch64 we are currently using instructions that limit
      # branches to 128MiB, so we have to keep the code buffer below
      # that for now.
      CODE_BUFFER_SIZE=104857600
      ;;
  *) echo "Unsupported architecture: $ARCH" >&2; exit 1 ;;
esac

curl -fOL "https://cakeml.org/regression/artefacts/${VERSION}/cake-${CAKE_ARCH}.tar.gz"
tar xvzf "cake-${CAKE_ARCH}.tar.gz" --strip-components=1

# Patching in useful FFI calls
patch basis_ffi.c ../basis_ffi.c.patch

# Build the compiler binary
CFLAGS="${CFLAGS:-} \
  -DDATA_BUFFER_SIZE=${DATA_BUFFER_SIZE} \
  -DCODE_BUFFER_SIZE=${CODE_BUFFER_SIZE}" make cake

# Create the types.txt file necessary for insulate.py
./cake --types < /dev/null > types.txt 2>&1

# Generate insulate.ml
python3 ../insulate.py types.txt insulate.ml

# Generate candle_boot.cml
python3 ../boot/prepend_parser.py ../boot/repl_glue.cml candle_boot.cml

# You can now run Candle by writing:
#   $ ./candle.sh
# (without the $) at your prompt. Load the HOL Light sources by writing:
#   > #use "hol.ml";;
# (without > and with double semicolons) in the REPL.
#
