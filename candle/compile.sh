#!/bin/bash
# Compile a Candle .ml file into a native executable.
#
# Usage: compile.sh [--perf] INPUT.ml
#
# --perf  compile with --perf_callgraph=true
#
# With NAME the file name of INPUT without its .ml extension, all files are
# written to candle/build/out:
#   NAME.inlined.ml  hol.ml and INPUT with their loads inlined
#   NAME.sexp        the kernel and the inlined source as an S-expression
#   NAME.S           the assembly produced by cake
#   NAME             the executable
#
# Requires build-instructions.sh and then candle/build-compiler.sh to have been
# run.

# Set up "strict mode" for bash
set -euo pipefail

cake_flags=(--sexp=true)
if [ $# -ge 1 ] && [ "$1" = --perf ]; then
  cake_flags+=(--perf_callgraph=true)
  shift
fi

if [ $# -ne 1 ]; then
  echo "Usage: $0 [--perf] INPUT.ml" >&2
  exit 1
fi

input=$1

candle_dir=$(dirname -- "$(readlink -f -- "${BASH_SOURCE[0]}")")
build_dir=$candle_dir/build
out_dir=$build_dir/out
name=$out_dir/$(basename -- "${input%.ml}")

mkdir -p "$out_dir"

# Inline the load directives (needs, loads, #use), starting with hol.ml
echo "Inlining loads: $input -> $name.inlined.ml" >&2
python3 "$candle_dir/inline_loads.py" "$input" -o "$name.inlined.ml"

# Parse the inlined source and prepend the kernel, as an S-expression
echo "Converting to S-expression: $name.sexp" >&2
"$build_dir/candle_to_sexp.cake" "$build_dir/cake-sexpr" \
  < "$name.inlined.ml" > "$name.sexp"

# Compile the S-expression to assembly
echo "Compiling to assembly: $name.S" >&2
CML_HEAP_SIZE=18432 CML_STACK_SIZE=2048 \
  "$build_dir/cake" "${cake_flags[@]}" <"$name.sexp" > "$name.S"

# Link with the FFI primitives, as candle/build/Makefile does
echo "Linking: $name" >&2
cc -O2 "$name.S" "$build_dir/basis_ffi.c" -lm -o "$name"
