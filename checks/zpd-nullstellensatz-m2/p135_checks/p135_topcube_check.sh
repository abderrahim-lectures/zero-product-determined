#!/usr/bin/env bash
# One reproduction command for the P135 top-cube separator finite certificate.
# Run from the p135_checks directory (run_checks.sh calls this script).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
CXX=${CXX:-g++}
"$CXX" -O3 -std=c++17 -Wall -Wextra -pedantic \
  "$HERE/p135_topcube/CubeSeparatorCertificate.cpp" \
  -o "$WORK/CubeSeparatorCertificate"
"$WORK/CubeSeparatorCertificate" | tee "$WORK/CubeSeparatorCertificate.out"
python3 - "$WORK/CubeSeparatorCertificate.out" <<'PY'
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
assert 'permutations=3628800 targetWords=604800 residualWords=1209600' in s
assert 'validBases=172800 uniqueTargetCubes=5400 successfulPairs10_31=5400' in s
assert 'CUBE SEPARATOR CERTIFICATE OK' in s
print('P135 TOP-CUBE SEPARATOR FINITE CHECK OK (all 5400 eligible cubes; finite computation, not kernel-elaborated)')
PY
