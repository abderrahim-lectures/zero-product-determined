#!/usr/bin/env bash
# One reproduction command for the P131 common-word pattern census and
# depth-three nonvacuity certificates. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p131_pattern_census.py
python3 p111_middle_counterexample.py
echo "P131 CERTIFICATES OK"
rm -rf __pycache__
