#!/usr/bin/env bash
# One reproduction command for the P142 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p142_check_thresholds.py
python3 p142_check_fixed_tail.py
python3 p142_check_three_cube_private.py
python3 p142_check_two_cycle.py
python3 p142_check_target_four_stratum.py
python3 p142_check_axioms.py
echo "P142 CHECKS OK"
rm -rf __pycache__
