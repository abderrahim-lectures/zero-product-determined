#!/usr/bin/env bash
# Run both exact checkers for zpd-munn-algebras from this directory.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I p50_a08_munn_check.py
python3 -I p54_a08_munn_check.py
