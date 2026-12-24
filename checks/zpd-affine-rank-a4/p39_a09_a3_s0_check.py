#!/usr/bin/env python3
"""P39 exact verification wrapper for ZPD-A09 A_3 s=0.

Fast mode (default): reruns the F_2 CNF check, the infinite-field certificate
checks (m2 group/flag certificate), the pi(X) projection audit, and validates
the stored exact F_3/F_4 SAT logs.

Use --sat to also rerun the F_3 (two cases, cadical195) and F_4 (253 pivot
pairs, incremental cadical195) SAT certificates.  This is the complete
reproduction command for the finite-field certificates; under load it may take
several minutes.
"""
import os, sys, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "p39_data"
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")

def run(cmd, cwd=None, check=True):
    t0 = time.time()
    r = subprocess.run(cmd, cwd=str(cwd) if cwd else None, env=ENV,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(f"$ {' '.join(map(str,cmd))}  [{time.time()-t0:.1f}s]")
    print(r.stdout.strip()[-2000:])
    if check and r.returncode != 0:
        raise SystemExit(f"FAILED: {cmd} exit {r.returncode}")
    return r

def fast_checks():
    # 1. F_2 exact CNF UNSAT
    r = run([sys.executable, str(DATA / "f2_check.py")])
    assert "UNSAT" in r.stdout
    # 2. Infinite-field certificates (m2)
    exp = DATA / "infinite"
    for script in ("toprove_model.py", "verify_fixed_logic.py", "verify_uniform.py"):
        r = run([sys.executable, script], cwd=exp)
        if script == "verify_uniform.py":
            assert "all 84 coordinate-flag certificates verified" in r.stdout
            assert "flag list matches G-stability lists union: 84" in r.stdout
        if script == "verify_fixed_logic.py":
            assert "Certificate covers all 84 D-stable coordinate flags" in r.stdout
        if script == "toprove_model.py":
            assert "All 9 root derivatives integral" in r.stdout
            assert "22 distinct" in r.stdout
    # 3. pi(X)=Y\E audit
    r = run([sys.executable, str(DATA / "piX_audit.py")], cwd=DATA)
    assert "mismatches=0" in r.stdout and "pi(X)=Y\\E exhaustively verified" in r.stdout
    # 4. Stored F_3 and F_4 certificates
    f3 = DATA / "f3"
    for fn in ("f3_case0.log", "f3_case1.log"):
        txt = (f3 / fn).read_text()
        assert "result False" in txt, fn
    f4log = (DATA / "f4" / "f4_pairs_full.log").read_text()
    assert f4log.count("result False") == 253, f4log.count("result False")
    assert "result True" not in f4log
    print("Stored F_3 (2 cases) and F_4 (253 pairs) UNSAT logs validated.")

def sat_rerun():
    print("=== rerunning F_3 SAT certificates (two cases in parallel) ===")
    f3 = DATA / "f3"
    p0 = subprocess.Popen([sys.executable, "sat_f3_reduced.py", "0"], cwd=str(f3),
                          env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    p1 = subprocess.Popen([sys.executable, "sat_f3_reduced.py", "1"], cwd=str(f3),
                          env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for p, tag in ((p0, "case0"), (p1, "case1")):
        out, _ = p.communicate()
        print(f"--- F_3 {tag} ---\n{out.strip()[-1000:]}")
        assert p.returncode == 0 and "result False" in out
    print("=== rerunning F_4 SAT certificate (all 253 pivot pairs) ===")
    f4 = DATA / "f4"
    r = run([sys.executable, "f4_pairs_incremental.py"], cwd=f4)
    lines = r.stdout.splitlines()
    false_count = sum(1 for l in lines if "result False" in l)
    print(f"F_4 pairs result False count = {false_count}")
    assert false_count == 253 and not any("result True" in l for l in lines)

if __name__ == "__main__":
    fast_checks()
    if "--sat" in sys.argv:
        sat_rerun()
    print("ALL P39 VERIFIED CHECKS PASSED")
