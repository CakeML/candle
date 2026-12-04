#!/bin/bash
set -euo pipefail

# Set up Candle
./build-instructions.sh

# Test record syntax
echo "Testing record syntax..."
if candle/boot/test-records/run.sh; then
  echo "Record syntax test passed."
else
  echo "Record syntax test FAILED (diff of actual vs. expected output above)." >&2
  exit 1
fi

# Run regression suite
python candle/regression.py -j2
