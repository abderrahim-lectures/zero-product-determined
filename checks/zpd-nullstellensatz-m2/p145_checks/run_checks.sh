#!/usr/bin/env bash
# One reproduction command for the P145 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p145_check_axioms.py
python3 p145_tokenscan.py --self-test
echo "P145 CHECKS OK"
rm -rf __pycache__
