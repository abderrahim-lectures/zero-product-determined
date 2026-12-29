#!/usr/bin/env bash
# One reproduction command for the P148 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 p148_check_axioms.py
python3 p147_tokenscan.py --self-test
out="$(python3 color_geometry_census.py)"
printf '%s\n' "$out"
grep -q "P148 COLOR CENSUS OK: 34650 balanced words; 16 survivors; all gaps \[1,2,2,2,1\]" <<<"$out"
out="$(python3 four_cube_q4_census.py)"
printf '%s\n' "$out"
grep -q "counts Counter({'higher': 30, 'two_flip_pairs': 30, 'has_no_private_cover': 30, 'some_global_source': 30, 'no_fixed_source': 30})" <<<"$out"
out="$(python3 four_cube_q5_middle_census.py same 11000)"
printf '%s\n' "$out"
grep -q "DONE same Counter({'trials': 10626, 'nonempty': 10626, 'components_1': 10626})" <<<"$out"
grep -q "disconnected found 0" <<<"$out"
echo "P148 CHECKS OK"
rm -rf __pycache__
