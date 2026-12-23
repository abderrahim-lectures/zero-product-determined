#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 p28_a09_outside_dim7_check.py
python3 p38_a09_dim7_repair_check.py
python3 check_A3_s0_f2_minisat.py
echo "ALL ZPD-AFFINE-RANK-A4 CHECKS PASSED"
