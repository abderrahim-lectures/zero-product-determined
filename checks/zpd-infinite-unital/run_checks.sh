#!/usr/bin/env bash
# Run the exact checker for zpd-infinite-unital from this directory.
set -euo pipefail
cd "$(dirname "$0")"
exec python3 -I p51_a01_check.py
