#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 p21_a09_dim7_kernel_check.py
python3 p25_a09_m42_decomp_check.py
