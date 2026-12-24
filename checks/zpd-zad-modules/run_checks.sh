#!/usr/bin/env bash
# Run the exact checker for zpd-zad-modules from this directory.
set -euo pipefail
cd "$(dirname "$0")"
exec python3 -I p52_zad_modules_check.py
