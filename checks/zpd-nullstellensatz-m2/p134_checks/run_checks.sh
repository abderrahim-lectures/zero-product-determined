#!/usr/bin/env bash
# One reproduction command for the P134 finite checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p134_cycle_distance_s4_check.py
python3 p134_cycle_distance_s6_check.py
python3 p134_rowspace_census.py
echo "P134 CHECKS OK"
rm -rf __pycache__
