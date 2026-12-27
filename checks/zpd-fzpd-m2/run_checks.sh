#!/usr/bin/env bash
# One reproduction command for the paper Low-Degree f-Zero-Product-Determined
# Forms on M_2(F). Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 p32_a12_fzpd_lowdeg_check.py
python3 p37_a12_fzpd_deg3_uniform_check.py
python3 p34_a12_fzpd_deg4_check.py
python3 p40_a12_deg4_trace_check.py
python3 verify_p40_core.py
python3 verify_extras.py
rm -rf .scratch
echo "ALL ZPD-FZPD-M2 CHECKS PASSED"
