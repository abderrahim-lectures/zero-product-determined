# m5 report v2 (swarm smy0kvpxj, direction d1)

## Scope and status

Direction (a): residual Case A (`T ∩ K_{e0} = ∅`, normalized `f0 ∈ E0=span{q6,q10,q14,q17,q20}`)
over fields `|K| ≥ 3`, or a counterexample.

Rigorous output of this run:

1. **Audit and completion of Case B / item 5** over every field `|K| ≥ 3`:
   `pi(X) = Y \ E` is proved; de Seguins Pazzis Thm 1 + Thm 3 are applied
   correctly; Case B is impossible.
2. **New dichotomy in Case A** (valid for `|K| ≥ 4` or infinite, using the
   coordinate-hyperplane plane family `F_0 = {L : L ⊂ {x_0=0}}`):
   any avoiding `T` satisfies either
   * **(D1)** `dim(W ∩ kerP) ≥ 2`, or
   * **(D2)** `f0 ∈ span{q6,q10}` (nonzero), `f1_14=f1_17=f1_20=0`,
     `f2_14=f2_17=f2_20=0`, and the 12-coordinate P-block projections of
     `f1,f2` have all columns on one common line `K w ⊂ K^4`;
     equivalently the six columns of the two 6×3 matrices `M_0(f1),M_0(f2)`
     lie in a common 2-plane `H_0 ⊂ K^6` containing `(0,0,0,0,-α,-β)`.
   (No false reduction to D2: the possible contamination by the kernel
   `span{q15,q16}` of the `F_0` evaluation map is handled explicitly and is
   exactly what produces D1.)
3. **Exact F_3 certificate** for the D2-reduced system: with `f0 ∈ span{q6,q10}`,
   the 40 planes of `F_0,F_1,F_2,F_3` are UNSAT over F_3
   (cadical195, 4035 vars, 76800 clauses, 66.9 s; script `run_mix_q610.py`,
   log `work/log_f3_F0F3_q610.txt`).
4. Exact remaining gap and all files are listed in §§6–7.

No counterexample was found.  Numerical real sampling is not a proof; the
naive real candidates coming from coordinate triples have explicit real rank-1
points (`work/real_hit.py`).

---

## 1. Model, block decomposition

`K_3 ⊂ M_{7×4}(K)` with coordinates `q_0..q_22`; relations
```
A_{00}=0, A_{10}=0, A_{43}=0, A_{20}+A_{51}=0, A_{30}+A_{42}+A_{61}=0.
```
`E=K_3^⊥=span{e00,e10,e43,e20+e51,e30+e42+e61}` (dim 5).  First column of `A`
is `(0,0,q6,q10,q14,q17,q20)^T`, so
`K_{e0}={q6=q10=q14=q17=q20=0}` (dim 18) and
`K_{e0}^⊥=E0=span{q6*,q10*,q14*,q17*,q20*}`.

Under the trace pairing `q_i*` is represented by the elementary matrix at the
first support position of `q_i`.  There is a direct-sum decomposition
```
K_3 = P ⊕ B,
P = span{q0,q1,q2,q3,q4,q5,q7,q8,q9,q11,q12,q13} (12-dim, 4×3 top-right block),
B = span{q6,q10,q14,q15,q16,q17,q18,q19,q20,q21,q22} (11-dim, bottom 3×4 block, B_{03}=0),
```
and `kerP := (P^⊥ in K_3^*) = B^* = span{q6*,q10*,q14*,...,q22*}`.

---

## 2. Audit of Case B (`T ∩ K_{e0} ≠ ∅`) — impossible for all `|K|≥3`

Let `T={f0=1,f1=f2=0}` avoid `X=K_3^{≤2}`, and suppose `T∩K_{e0}≠∅`.

### 2.1 de Seguins equality

`K_{e0}` is 18-dimensional in `M_{7×3}` (first column zero, cols 1..3 kept).
`T∩K_{e0}` is affine of dimension ≥ `20+18−23=15`, all elements rank ≥3.
By de Seguins Pazzis (arXiv:1102.4027), Thm 1, codimension in `M_{7×3}` is
`≥ C(4,2)=6`, i.e. max dimension `21−6=15`; hence `dim =15` and lrk =3.
Thm 3 (`|K|≥3`) classifies equality: up to equivalence,
`T∩K_{e0} ~ i_{7,3}(W) = {M : top-left 3×3 block ∈ W}`, `W` maximal affine
nonsingular in `M_3(K)` (`dim W=3`, Thm 2 gives `W=I_3+P A_3(K)`).

Therefore the direction of `T∩K_{e0}` contains `Hom(K^3,S)` for a 4-dim
`S⊂K^7` (free bottom 4 rows).  Pulling back into the actual `K_{e0}⊂M_{7×4}`:
all `u w^T` with `u∈S` must satisfy the three `K_3` constraints with col0=0
(`M43=0`, `M51=0`, `M42+M61=0`), forcing `u4=u5=u6=0`.  Since `dim S=4`,
`S=span{e0,e1,e2,e3}`.  Hence the direction contains all matrices supported in
rows `0..3`, cols `1..3`, i.e. the 12-dim space `P`.  Direction of `T`
(dim 20) contains direction of `T∩K_{e0}`, so `P⊂dir(T)` and
**`W=span{f0,f1,f2} ⊂ kerP`**.

### 2.2 `pi(X)=Y\E`

Let `π:K_3→B` be the bottom-block projection (`dim B=11`).  Write
`B=[b_0 b_1 b_2 b_3]`, `b_j∈K^3`.  From the q-coordinates:
```
q6=-B11, q10=-B21-B02, q14=B00,q15=B01,q16=B02,q17=B10,q18=B12,q19=B13,
q20=B20,q21=B22,q22=B23.
```
For `A=[c_0|c_1|c_2|c_3]`, `c_0=(0,0,q6,q10,B00,B10,B20)^T` fixed by `B`,
and `c_j=(p_j,b_j)` (`p_j∈K^4` arbitrary P-block columns for `j=1,2,3`).
`rank A≤2` iff the four columns lie in a 2-plane `D`.

* `rank B≤1`: `P=0` already gives rank ≤2, so `B∈π(X)`.
* `rank B=2`: `D→K^3` is onto `W_B:=span(b_j)`, so `D` is graph of a linear
  `φ:W_B→K^4`; `c_j∈D ⇔ p_j=φ(b_j)`, and `c_0∈D ⇔ φ(b_0)=c_0'`, where
  `c_0'=(0,0,q6,q10)`.  Existence iff `b_0≠0` or (`b_0=0` and `c_0'=0`);
  it fails iff `b_0=0` and `c_0'≠0`, i.e. `B00=B10=B20=0` and
  `(B11,B21+B02)≠(0,0)`.

Thus `π(X)=Y\E` with `Y={B:B03=0,rank B≤2}` and
`E={B:rank B=2,b_0=0,c_0'≠0}`.  (`work/verify_piX.py` verifies this
exhaustively over F_3 and symbolically.)

### 2.3 Elimination of Case B

`T'=π(T)` is affine codim 3 (dim 8) in `B` (W⊂kerP), avoiding `Y\E`.

* If some first-column coordinate `B00,B10,B20` is nonconstant on `T'`, slice
  it to 1: get affine dim 7 in `M_{3×4}` all of rank 3, contradicting
  de Seguins max affine dim rank≥3 = `12−6=6`.
* If all three first-column coordinates are constant on `T'`, direction of `T'`
  (dim 8) equals the first-column-zero subspace `F_0` (dim 8).  Then `T'`
  contains `B=[v_0|0]` for its constant first column `v_0`; this matrix has
  rank ≤1, hence lies in `Y\E⊂π(X)`, contradiction.

Case B impossible over all `|K|≥3`.  ∎

---

## 3. New dichotomy in Case A (`T∩K_{e0}=∅`)

Normalize `f0 = α q6 + β q10 + γ q14 + δ q17 + ε q20 ∈ E0`.
Assume `|K|≥4` (or `K` infinite) and `T` avoids `X`.

### 3.1 The plane family `F_0`

Take `M=span{e_0^*,q}`, `q=(q1,q2,q3)`, `q3≠0` (so `L=M^⊥⊂{x0=0}`).
`K_M` has the 9-parameter basis (`b0,b1,b2,b3,b5,b6,c4,c5,c6`) with
```
q0=b0 q1, q1=b0 q2, q2=b0 q3,
q3=b1 q1, q4=b1 q2, q5=b1 q3,
q6=-b5 q1, q7=b2 q1, q8=b2 q2, q9=b2 q3,
q10=-b6 q1, q11=b3 q1, q12=b3 q2, q13=b3 q3,
q14=c4, q15=0, q16=0,
q17=c5, q18=b5 q2, q19=b5 q3,
q20=c6, q21=b6 q2, q22=b6 q3.
```
For any functional `f` with coefficients `f_i`,
```
Φ_q(f)=(L1(q),L2(q),L3(q),L4(q),L5(q),L6(q), f14,f17,f20) ∈ K^9,
L1=f0q1+f1q2+f2q3, L2=f3q1+f4q2+f5q3, L3=f7q1+f8q2+f9q3,
L4=f11q1+f12q2+f13q3, L5=-f6q1+f18q2+f19q3, L6=-f10q1+f21q2+f22q3.
```
Verified symbolically in `work/verify_F0_symbolic.py`.
Avoidance gives `Φ_q(f0)∈span(Φ_q(f1),Φ_q(f2))` for all `q3≠0`.

Write `C(f)=(f14,f17,f20)`, `L_f(q)=(L1..L6)`.
For `f0`:
```
C0=(γ,δ,ε),   L_0(q)=(0,0,0,0,-α q1,-β q1).
```
Call `K_inv := {h: Φ_q(h)=0 for all q3≠0} = span{q15*,q16*}` (direct from
the formula: `C(h)=0` and all six L-polynomials zero leaves only h15,h16).

### 3.2 Elementary lemma on linear dependence

(a) If two linear maps `L_1,L_2:K^3→K^6` are pointwise dependent on
`q3≠0`, then they are proportional by a constant.  (Wedge is a quadratic
polynomial vanishing on an open grid; `|K|≥3` suffices for homogeneous
linear maps.)
(b) If affine-linear maps `M_1,M_2:K^2→V` satisfy
`v∈span(M_1(t,s),M_2(t,s))` for all `s≠0` with fixed `v≠0`, and `|K|≥4`,
then there is a linear `H⊂V`, `dim H≤2`, containing `v` and all values
`M_i(t,s)`.  Proof: in `V/Kv` the wedge of the two affine maps is a
degree≤2 polynomial vanishing on `K×K^*`, hence zero; over `Frac K[t,s]` the
maps are proportional; the UFD `K[t,s]` then forces all projected values into
one fixed line (or a constant proportionality).  ∎

### 3.3 Analysis of `C0, C1, C2`

Put `C_i=C(f_i)` for `i=1,2`.

**Case C0 ≠ 0.**
* If `C1,C2` independent: the coefficients `λ,μ` with `C0=λC1+μC2` are unique;
  then `L_0=λL_1+μL_2` by 3.1/3.2(a).  Hence
  `h:=f0-λf1-μf2 ∈ K_inv = span{q15,q16}`.  Since `f0,f1,f2` are independent,
  `h≠0`.  Then `h∈W∩kerP`, and `f0∈W∩kerP` too (`f0∈E0⊂kerP`), with `f0,h`
  independent (`C0≠0` while `C(h)=0`).  Hence **dim(W∩kerP)≥2**.
* If `rank(C1,C2)=0`: `C0=0`, impossible.
* If `rank(C1,C2)=1`, after swap `C1≠0, C2=tC1`, and `C0=sC1`.  Then
  `L_{f0-s f1}=b(q)L_{f2-t f1}`; by 3.2(a) either it is a constant
  proportionality, or one side is identically zero.  In all cases
  `h:= (f2-t f1) - c(f0-s f1) ∈ K_inv` for some `c`, and `h≠0` (else
  `f0,f1,f2` dependent).  Thus again `W∩kerP` contains independent `f0,h`, so
  **dim(W∩kerP)≥2**.

**Case C0 = 0.** Then `γ=δ=ε=0`, so
```
f0 = α q6 + β q10 ≠ 0.
```
* If `rank(C1,C2)=2`: the zero combination requires coefficients 0, so
  `L_0(q)=0` for all q, impossible (`α,β` not both 0).
* If `rank(C1,C2)=1` (`C1≠0,C2=tC1`): the zero C-combination line gives
  `L_0(q)∈K·L_{f2-t f1}(q)`, so by 3.2(a)
  `L_{f2-t f1}=c L_0 +` (identically zero cases included).  Then
  `h:=f2-t f1-c f0 ∈ K_inv`; `h≠0` (else independence fails), and since
  `f0∈kerP` is supported on `{6,10}` while `h` is supported on `{15,16}`,
  `f0,h` are independent in `W∩kerP`.  Hence **dim(W∩kerP)≥2**.
* If `rank(C1,C2)=0`: then `C1=C2=0`, i.e.
  `f1_14=f1_17=f1_20=f2_14=f2_17=f2_20=0`, and
  `L_0(q)∈span(L_{f1}(q),L_{f2}(q))` for all `q3≠0`.

Thus we have proved the dichotomy:

> **Theorem 3 (F_0 dichotomy).** Over `|K|≥4` (or `K` infinite), an avoiding
> `T` in Case A satisfies either
> (D1) `dim(W∩kerP) ≥ 2`, or
> (D2) `f0=αq6+βq10` nonzero and `C(f1)=C(f2)=0`.

### 3.4 Rank constraints in branch D2

In D2, by homogeneity set `q=(1,t,s)`, `s≠0`, and put
`M_i(t,s)=L_{f_i}(1,t,s)`.  Then
`v0:=(0,0,0,0,-α,-β)∈span(M_1(t,s),M_2(t,s))` for all `s≠0`.  Lemma 3.2(b)
gives a 2-plane `H0⊂K^6` containing `v0` and all values `M_i(t,s)`.
Since `ker(π_4:K^6→K^4)` is exactly the last-two-coordinate plane and
contains `v0≠0`, `dim π_4(H0)≤1`.  Therefore:
* there is `w∈K^4` such that the three columns of
  ```
  T(f) = [f0 f1 f2; f3 f4 f5; f7 f8 f9; f11 f12 f13]
  ```
  lie in `K w` for both `f=f1,f2`;
* the 6×6 matrix `[M_0(f1) | M_0(f2)]` has rank ≤2, where `M_0(f)` is the
  6×3 matrix with rows `(f0,f1,f2),(f3,f4,f5),(f7,f8,f9),(f11,f12,f13),(-f6,f18,f19),(-f10,f21,f22)`.

---

## 4. The reduced `F_0`–`F_3` system; exact F_3 UNSAT certificate

For `j=1,2,3`, let `F_j` be the family `M=span{(1,p),(0,e_j)}` (`p_j=0` gauge),
equivalently planes `L⊂{x_j=0}`.  The chart evaluations are:

* `F_1` (`q=e1`):
  `A1(h)=(h0,h3,h7,h11,h15)∈K^5`,
  `B^{(1)}_p(h)=(h6+p1h7+p2h8+p3h9, h10+p1h11+p2h12+p3h13,
                  h17+p2h18+p3h19, h20+p2h21+p3h22)∈K^4`.
  For `f0=αq6+βq10`: `A1(f0)=0`, `B^{(1)}_p(f0)=(α,β,0,0)`.
* `F_2` (`q=e2`, gauge `p2=0`):
  `A2(h)=(h1,h4,h8,h12,h18,h21)∈K^6`,
  `D_p(h)=(h10-h16+p1h11+p3h13,
            h17+p3h19-p1h6-p1^2h7-p1p3h9,
            h20+p3h22-p1h16)∈K^3`.
  `A2(f0)=0`, `D_p(f0)=(β,-αp1,0)`.
* `F_3` (`q=e3`, gauge `p3=0`):
  `A3(h)=(h2,h5,h9,h13,h19,h22)∈K^6`,
  `D'_p(h)=(h14+p1h15+p2h16-p2h10-p1p2h11-p2^2h12,
            h17+p2h18-p1h6-p1^2h7-p1p2h8,
            h20+p2h21-p1h10-p1^2h11-p1p2h12)∈K^3` (with h19,h22 absent in gauge? see
  exact formulas in `gf_sat_tools.py`; the SAT encoding uses full KL bases).
  `A3(f0)=0`, `D'_p(f0)=(-βp2,-αp1,-βp1)`.

Since the `f0` constant blocks vanish and its variable blocks are nonzero for
generic `p`, if `A_j(f1),A_j(f2)` were independent then any combination killing
the constant block would be zero vector combination, impossible; hence
**rank `A_j(V)≤1` for each `j`**.  Each kernel is nonzero, giving a finite
rank case split.

Over F_3, restricting to `f0∈span{q6,q10}` (branch D2), the 40 distinct planes
of `F_0,F_1,F_2,F_3` are already UNSAT:
```
python3 run_mix_q610.py p0123 100 010 001
# planes 40, vars 4035, clauses 76800
# result False time 66.93 (cadical195)
```
Log: `work/log_f3_F0F3_q610.txt`.  (This does not cover branch D1, and is only
a characteristic-3 certificate.)

---

## 5. Remaining cases and field caveats

Our rigorous results give:

* Case B (`T∩K_{e0}≠∅`) eliminated over all `|K|≥3` (Theorem 2).
* Case A over `|K|≥4` (or infinite) satisfies the dichotomy (D1)/(D2)
  (Theorem 3), with explicit rank constraints in (D2).

**Exact remaining gap:** eliminate branch (D1) (`dim(W∩kerP)≥2`) and branch
(D2) over `|K|≥5` and infinite `K` (finite F_2,F_3,F_4 are certified
separately; F_5,F_7,F_8 claims from smy0gsgla/m7 still need audit).

No counterexample over any field was constructed.

---

## 6. Files

* `run_mix_q610.py`, `run_caseA.py`, `run_caseA2.py`, `gf_sat_tools.py`,
  `coord_subspaces.py` — exact F_3 plane families/CNF encodings.
* `work/verify_F0_symbolic.py` — sympy verification of the `Φ_q` formula (OK).
* `work/verify_piX.py` — exact verification of `π(X)=Y\E` (Q/F_3).
* `work/log_f3_F0F3_q610.txt` — exact F_3 UNSAT log for 40 planes (branch D2).
* `work/real_hit.py` — real numerical search for rank≤2 points (testing only).
