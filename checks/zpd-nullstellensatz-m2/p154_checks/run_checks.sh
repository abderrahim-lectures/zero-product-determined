#!/usr/bin/env bash
# One reproduction command for the P154 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p154_check_axioms.py
python3 p154_tokenscan.py --self-test
python3 p153_tokenscan.py --self-test
python3 p152_tokenscan.py --self-test
python3 p151_tokenscan.py --self-test
python3 p150_tokenscan.py --self-test
python3 p149_tokenscan.py --self-test
python3 p147_tokenscan.py --self-test
python3 p146_tokenscan.py --self-test
python3 p145_tokenscan.py --self-test
python3 p144_tokenscan.py --self-test
python3 p143_tokenscan.py --self-test
python3 p154_third_residual_census.py
echo "P154 CHECKS OK"
rm -rf __pycache__
