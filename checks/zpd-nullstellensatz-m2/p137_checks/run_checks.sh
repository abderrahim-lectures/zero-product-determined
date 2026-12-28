#!/usr/bin/env bash
# One reproduction command for the P137 finite checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p137_pattern_obstruction.py
python3 p137_repeated_matching_obstruction.py
python3 p137_two_cycle_check.py
python3 p137_tensor_fiber_check.py
python3 p137_word_orthogonal_check.py
echo "P137 CHECKS OK"
rm -rf __pycache__
