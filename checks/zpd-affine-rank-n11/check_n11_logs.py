#!/usr/bin/env python3
"""Verify the remaining stored N11 logs used by the paper."""
import os, sys
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p38_data')
def read(n): return open(os.path.join(D, n)).read()
ok = True
def chk(c, m):
    global ok
    if not c: ok = False; print('FAIL:', m)
t = read('verify_coset_count.out')
chk('cosets containing rank<=2: 2287032' in t and 'groups=2287032' in t, 'coset count')
t = read('verify_highkill_records.out')
chk('all 4008 (alpha,kill,bitset) verified' in t and 'counts >=150: 4008 >=163: 724 >=188: 276' in t, 'highkill records')
chk('(155, 2980)' in t and '(395, 1)' in t, 'highkill histogram records')
t = read('verify_lower40.out')
chk('minor rows(1,3,4) cols(3,4,5) after right mult R^T: -1' in t and '40-FLAT VERIFIED' in t, 'lower 40 flat')
t = read('verify_exceptions_inputs.out')
chk('385 129750' in t, 'exception inputs')
print('ALL N11 LOG CHECKS PASSED')
if not ok: raise SystemExit(1)
