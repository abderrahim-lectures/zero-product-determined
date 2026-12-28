#!/usr/bin/env bash
# One reproduction command for the P138 finite checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p138_joint_position_certificate.py
python3 p138_mixed_sum_certificate.py
python3 p138_target_four_common_cover_certificate.py
bash reproduce.sh
echo "P138 CHECKS OK"
rm -rf __pycache__
