#!/usr/bin/env bash
# One reproduction command for the P139 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p139_check_mask7.py
python3 p139_check_v0f4_pos0.py
python3 p139_audit_check.py
echo "P139 CHECKS OK"
rm -rf __pycache__
