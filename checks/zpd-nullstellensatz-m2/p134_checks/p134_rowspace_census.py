#!/usr/bin/env python3
"""Exhaustive P134 row-space cut census at m=6, d=5, u=4.

This reruns all 16,383 nontrivial cuts from the P104 exact F2 checker,
not merely its original 60-cut sample.  A pass is finite evidence only, not a
proof of the general row-space cut identity or of thm:source.
"""
import p104_nullstellensatz_checks as p104

bad = p104.all_checks(6, 5)
assert bad == 0, bad
print("P134 ROWSPACE CENSUS OK (m=6,d=5,u=4; 16383 cuts; 0 failures; finite evidence only)")
