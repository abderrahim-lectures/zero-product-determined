#!/usr/bin/env bash
# Run the exact checker for zpd-nullstellensatz-m3-d4 from this directory.
set -euo pipefail
cd "$(dirname "$0")"
exec python3 -I p15_a13_m3_d4_check.py
