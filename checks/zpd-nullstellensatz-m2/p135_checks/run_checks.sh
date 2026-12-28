#!/usr/bin/env bash
# One reproduction command for the P135 finite checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p135_cycle_lens_check.py
python3 p135_tensor_obstruction.py
python3 p135_single_cycle_check.py
python3 p135_multi_cycle_counterexamples.py
bash p135_topcube_check.sh
python3 p135_separator_transport_check.py
python3 p135_pattern_obstructions.py
echo "P135 CHECKS OK"
rm -rf __pycache__
