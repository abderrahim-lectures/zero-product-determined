#!/usr/bin/env bash
# One reproduction command for the P143 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 q6_equality.py
python3 global_ratio_thresholds.py
python3 two_cycle_tail_source.py
python3 normalized_switch_probe.py > /dev/null
python3 check_cube_support_rigidity.py
g++ -O2 -std=c++17 run_survivor_check.cpp -o run_survivor_check
./run_survivor_check
rm -f run_survivor_check
python3 long_cube_checks.py
python3 p143_check_axioms.py
echo "P143 CHECKS OK"
rm -rf __pycache__
