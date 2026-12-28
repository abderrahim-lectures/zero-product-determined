#!/usr/bin/env bash
# One reproduction command for the P129 endpoint-parity and limitation
# certificates. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 verify_parity_certificate.py
python3 parity_position_census.py
echo "P129 PARITY CHECKS OK"
rm -rf __pycache__
