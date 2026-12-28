#!/usr/bin/env bash
# One reproduction command for the P140 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p140_mixed_sum_aux_certificate.py
python3 p140_partition_relation_checks.py
python3 p140_check_axioms.py
g++ -std=c++17 -O2 lowrun_separator.cpp -o lowrun_separator
./lowrun_separator
rm -f lowrun_separator
python3 complement_lowrun_obstruction.py
echo "P140 CHECKS OK"
rm -rf __pycache__
