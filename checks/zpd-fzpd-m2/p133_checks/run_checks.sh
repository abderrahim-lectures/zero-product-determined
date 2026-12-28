#!/usr/bin/env bash
# One reproduction command for the P133 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p133_orbit_check.py
python3 p132_check_52753.py
python3 p133_audit_check.py
echo "P133 CHECKS OK"
rm -rf __pycache__
