#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 p41_a10_check.py
python3 p45_a10_tensor_commutator_check.py
python3 p48_a10_reduced_torsion_check.py
