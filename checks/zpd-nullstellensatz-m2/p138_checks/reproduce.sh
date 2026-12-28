#!/usr/bin/env bash
# Independently verify the exact F2 SupportedMinimalConnected counterexample.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
OUT="$ROOT/.scratch/p138/checks"
mkdir -p "$OUT"
python3 "$HERE/verify_supported_component_counterexample.py"
g++ -O2 -std=c++20 -Wall -Wextra -pedantic \
  "$HERE/verify_supported_component_counterexample.cpp" \
  -o "$OUT/verify_supported_component_counterexample"
"$OUT/verify_supported_component_counterexample"
echo 'P138 SUPPORTED-MINIMAL COUNTEREXAMPLE CHECK OK (source-only; no PartitionProp model)'

g++ -O3 -std=c++17 "$HERE/check_parity_separator.cpp" \
  -o "$OUT/check_parity_separator"
"$OUT/check_parity_separator"
python3 "$HERE/check_parity_separator.py"
echo 'P138 DEPTH-FOUR PARITY-SEPARATOR FINITE CHECK OK (not kernel-elaborated)'
