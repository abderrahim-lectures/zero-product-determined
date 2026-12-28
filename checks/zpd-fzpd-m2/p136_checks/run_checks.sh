#!/usr/bin/env bash
# One reproduction command for the P136 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p136_check_mask6.py
python3 p136_audit_check.py
echo "P136 CHECKS OK"
rm -rf __pycache__
