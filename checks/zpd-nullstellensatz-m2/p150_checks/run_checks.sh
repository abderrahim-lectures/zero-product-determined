#!/usr/bin/env bash
# One reproduction command for the P150 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p150_check_axioms.py
python3 p150_tokenscan.py --self-test
python3 p149_tokenscan.py --self-test
python3 p147_tokenscan.py --self-test
python3 p146_tokenscan.py --self-test
python3 p145_tokenscan.py --self-test
python3 p144_tokenscan.py --self-test
python3 p143_tokenscan.py --self-test
python3 target_four_five_geometry.py | diff -u target_four_five_geometry.expected.txt -
echo "P150 CHECKS OK"
rm -rf __pycache__
