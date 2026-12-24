#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 p28_a09_outside_dim7_check.py
python3 p38_a09_dim7_repair_check.py
python3 check_A3_s0_f2_minisat.py
if python3 -c 'import pysat' 2>/dev/null; then
  python3 p39_a09_a3_s0_check.py
else
  uv run --quiet --with python-sat --with sympy --with numpy python p39_a09_a3_s0_check.py
fi
python3 p44_a3_allbad_check.py
echo "ALL ZPD-AFFINE-RANK-A4 CHECKS PASSED"
