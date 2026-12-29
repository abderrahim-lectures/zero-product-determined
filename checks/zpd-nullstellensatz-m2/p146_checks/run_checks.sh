#!/usr/bin/env bash
# One reproduction command for the P146 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p146_check_axioms.py
python3 p146_tokenscan.py --self-test
python3 finite_nondegenerate_checks.py
python3 search_two_pair.py
echo "P146 CHECKS OK"
rm -rf __pycache__
