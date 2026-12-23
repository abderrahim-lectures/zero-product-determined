#!/usr/bin/env bash
set -euo pipefail
# Run from this directory:  bash p13_a07_bq_repro.sh
python3 p13_a07_bq_check.py
for q in 2 3 4 5 6; do python3 p13_rank_w0_f2.py "$q" 3000; done
mkdir -p .scratch/p13
gcc -O3 p13_rank_w0_f3.c -o .scratch/p13/p13_rank_w0_f3
for q in 2 3 4 5 6; do .scratch/p13/p13_rank_w0_f3 "$q" 5000; done
for q in 2 3 4 5 6; do python3 p13_rank_w0_q.py "$q" 4000; done
echo "ALL P13 B_q CHECKS PASSED"
