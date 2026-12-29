#!/usr/bin/env bash
# One reproduction command for the P141 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p141_check_support4second.py
python3 p141_audit_check.py
echo "P141 CHECKS OK"
rm -rf __pycache__
