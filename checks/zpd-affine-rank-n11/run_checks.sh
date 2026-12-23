#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 p38_a09_dim7_repair_check.py
python3 check_n11_logs.py
echo "ALL ZPD-AFFINE-RANK-N11 CHECKS PASSED"
