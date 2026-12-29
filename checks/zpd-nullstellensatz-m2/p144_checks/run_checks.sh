#!/usr/bin/env bash
# One reproduction command for the P144 exact checks. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 three_cycle_budget.py
python3 four_cube_template_census.py
g++ -O3 -std=c++17 three_cube_triple_cover_probe.cpp -o three_cube_triple_cover_probe
./three_cube_triple_cover_probe
rm -f three_cube_triple_cover_probe
g++ -O3 -std=c++17 three_cube_triple_cover_sample.cpp -o three_cube_triple_cover_sample
./three_cube_triple_cover_sample 5 4 20000
./three_cube_triple_cover_sample 6 5 10000
rm -f three_cube_triple_cover_sample
python3 p144_check_axioms.py
echo "P144 CHECKS OK"
rm -rf __pycache__
