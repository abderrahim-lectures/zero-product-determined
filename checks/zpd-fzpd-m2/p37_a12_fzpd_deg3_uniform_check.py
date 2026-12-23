#!/usr/bin/env python3
"""One standalone exact reproduction command for ZPD-A12 degree-3 classification.

Run from this directory:
    python3 p37_a12_fzpd_deg3_uniform_check.py

Checks (all exact, no floating point):
  A. Odd-characteristic trace-zero plane T theorem (m4/smy08nrxm verifier).
  B. Theorem B (char != 2,3): universal word space, ann(UZ)=W, diagonal slices,
     conjugation closure, exact linear intersection lemma and its exceptional
     line, plus exhaustive F5/F7/F11/F13 scans of the linear lemma.
  C. Zero-with-nonzero-cyclic-trace theorem (m7): explicit P/D0/H zero
     families, S3 table, integer identity 16(SF3F6F9)^2=sum C_k Q_k, mod-2
     identity, F5/F7 F2/F3(F5) sanity.
  D. Characteristic-3 reduction: UZ(F3) rank 42, dim V3=22, unipotent
     quotient minor c(t^3-t)^2, W=W0+W2, slice kernels, linear lemma on F3,
     exhaustive F3 census (364 lines, 0 failures).
  E. Characteristic-2 core: UZ(F2) rank 39, ann dim 25, W dim 20, quotient
     dim 5, unipotent quotient 5x5 minor t^5(t+1)^5, W basis, conjugation
     g_1 action, F2 linear lemma and slice kernels.
  F. Exact projective G-orbit censuses over F2, F3, F4, F5, F7, F8, F9,
     F11, F13 and F16: every positive orbit representative is certified by
     actual zero tensors reaching rank 64-r_f; the number of negative lines
     matches the theorem (F2: 12; F4:2; F8:6; F16:14; all other listed: 0).
  G. Existing P32 low-degree verifier: exhaustive F2/F3/F4/F5 tables, F2
     witnesses, characteristic-2 Lie-family symbolic identities, F4 bad
     witness and GF(4) certificate.

The scripts/files used are all in p37/ plus p32_a12_fzpd_lowdeg_check.py.
"""
import os, sys, subprocess, tempfile, shutil, re

ROOT = os.path.dirname(os.path.abspath(__file__))
P37 = os.path.join(ROOT, 'p37')
SCRATCH = os.path.join(ROOT, '.scratch', 'p37_repro')
os.makedirs(SCRATCH, exist_ok=True)

def run(cmd, cwd=None, env=None, want_output=True):
    print('>>>', ' '.join(cmd), flush=True)
    e = os.environ.copy()
    if env: e.update(env)
    p = subprocess.run(cmd, cwd=cwd or ROOT, env=e, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if want_output and p.stdout:
        print(p.stdout)
    if p.returncode != 0:
        raise SystemExit('COMMAND FAILED (%s): %s' % (p.returncode, ' '.join(cmd)))
    return p.stdout

def main():
    # A. odd trace-zero plane T
    out = run([sys.executable, os.path.join(P37, 'verify_t_odd.py')])
    assert 'ALL EXACT CHECKS PASSED' in out

    # B. Theorem B (char != 2,3) + linear lemma scans
    out = run([sys.executable, os.path.join(P37, 'verify_theoremB.py')])
    assert 'ALL CHECKS PASSED' in out
    exe = os.path.join(SCRATCH, 'linlemma_scan')
    run(['g++', '-O2', '-std=c++17', os.path.join(P37, 'linlemma_scan.cpp'), '-o', exe])
    for p, lines, exc in [(5,3906,3),(7,19608,5),(11,177156,9),(13,402234,11)]:
        out = run([exe, str(p)])
        assert 'projective_lines=%d dimI!=1=%d exceptional=%d' % (lines, exc, exc) in out

    # C. zero-with-nonzero-trace theorem
    out = run([sys.executable, os.path.join(P37, 'verify_zero_trace.py'), '--no-fields'])
    assert 'ALL EXACT CHECKS PASSED' in out

    # D. characteristic 3
    uz3exe = os.path.join(SCRATCH, 'uz3_enum')
    run(['gcc', '-O3', os.path.join(P37, 'uz3_enum.c'), '-o', uz3exe])
    tmp3dir = os.path.join(SCRATCH, 'uz3run')
    os.makedirs(tmp3dir, exist_ok=True)
    out = run([uz3exe], cwd=tmp3dir)
    assert 'F3 universal-zero triples=21489 rank=42 ann_dim=22' in out
    out = run([sys.executable, os.path.join(P37, 'verify_char3.py')],
              env={'P37_UZ3_BASIS': os.path.join(tmp3dir, 'uz3_basis.txt')})
    assert 'ALL CHAR-3 REDUCTION CHECKS PASSED' in out
    f3exe = os.path.join(SCRATCH, 'f3_census')
    run(['gcc', '-O3', os.path.join(P37, 'f3_census.c'), '-o', f3exe])
    out = run([f3exe], cwd=SCRATCH)
    assert 'F3 projective lines=364  rf=3:40 rf=4:324  failures=0' in out

    # E. characteristic 2 core
    out = run([sys.executable, os.path.join(P37, 'char2_core.py')])
    assert 'ALL CHAR-2 CORE CHECKS PASSED' in out

    # F. exact censuses
    cenexe = os.path.join(SCRATCH, 'census')
    run(['gcc', '-O3', '-fopenmp', os.path.join(P37, 'census.c'), '-o', cenexe])
    expected = {2:12, 3:0, 4:2, 5:0, 7:0, 8:6, 9:0, 11:0, 13:0, 16:14}
    expected_lines = {2:63,3:364,4:1365,5:3906,7:19608,8:37449,9:66430,11:177156,13:402234,16:1118481}
    for q in [2,3,4,5,7,8,9,11,13,16]:
        out = run([cenexe, str(q)])
        m = re.search(r'negative_lines=(\d+)', out)
        assert m, out
        neg = int(m.group(1))
        assert neg == expected[q], (q, neg, expected[q])
        m2 = re.search(r'total_lines=(\d+)', out)
        assert m2 and int(m2.group(1)) == expected_lines[q]
        # positives must exist and were all certified by rank target in census.c
        assert 'positive_reps=' in out

    # G. P32 low-degree package (negative directions / small-field witnesses)
    out = run([sys.executable, os.path.join(ROOT, 'p32_a12_fzpd_lowdeg_check.py')])
    assert 'ALL P32 LOW-DEGREE PACKAGE CHECKS PASSED' in out

    print('\nALL P37 UNIFORM DEGREE-3 CLASSIFICATION CHECKS PASSED')

if __name__ == '__main__':
    main()
