# ZPD-A09 over every infinite field (all characteristics)

**Theorem.** Let $K$ be any infinite field (characteristic arbitrary, including
$\mathbb Q,\mathbb R,\mathbb F_q(t)$).  Every affine codimension-3 subspace
$T\le K_3$ meets $K_3^{\le2}$.

This proves the statement for all infinite fields independently of the
finite-field SAT/degree arguments.  Algebraically closed fields (all
characteristics) are a special case.  Finite fields $|K|\le 4$ are certified
separately in the previous swarm; the only fields not covered by this document
are finite fields with $|K|\ge 5$ (being treated in other directions).

All computational claims below are exact integer/rational identities; the
scripts in this directory reproduce them.

---

## 1. Dual formulation and the closed flag locus

Let $V=K_3$ and $V^*=K_3^*$ (dimension 23).  For a 2-plane
$L\le K^4$ put
$$
K_L=\{A\in V:\ A|_L=0\},\qquad I_L=K_L^\perp\subset V^*.
$$
For $T=\{A\in V: f_0(A)=1,\ f_1(A)=f_2(A)=0\}$ with independent
$f_0,f_1,f_2\in V^*$, put
$$
H=\langle f_1,f_2\rangle,\qquad W=\langle f_0,f_1,f_2\rangle .
$$
Then, over any field,
\begin{equation}\label{eq:hit}
T\cap K_L=\varnothing
\iff f_0|_{K_L}\in \langle f_1|_{K_L},f_2|_{K_L}\rangle
\iff f_0\in H+I_L
\iff W\subset H+I_L .
\end{equation}
Indeed the linear system $f_0=1,f_1=f_2=0$ on $K_L$ is inconsistent iff a
nontrivial linear combination of its equations has zero left-hand side and
nonzero right-hand side, i.e. iff $f_0\in H+I_L$.

Let $\mathrm{Fl}=\mathrm{Fl}(2,3;V^*)$ be the projective flag variety of pairs
$H\subset W$, $\dim H=2,\dim W=3$.  For $L\in\mathrm{Gr}(2,4)(K)$ define
$$
S_L=\{(H,W)\in\mathrm{Fl}: W\subset H+I_L\}\subset\mathrm{Fl}.
$$
This is a closed subset defined over $K$ (a Schubert-type incidence condition
for the fixed subspace $I_L$).  If $T$ avoids $K_3^{\le2}(K)$, then by
\eqref{eq:hit}
$$
X:=\bigcap_{L\in\mathrm{Gr}(2,4)(K)} S_L
$$
is a nonempty closed subset of $\mathrm{Fl}$ (containing the $K$-point
$(H,W)$).

---

## 2. A split connected solvable group preserving $X$

We enlarge the diagonal torus of the previous swarm to a group that removes
its unique multiplicity-2 weight space.

### 2.1 Torus $T_0$

For $P=\operatorname{diag}(\alpha_0,\dots,\alpha_6)$ and
$Q=\operatorname{diag}(\beta_0,\dots,\beta_3)$ acting by
$A\mapsto P A Q$, require
$$
\alpha_2\beta_0=\alpha_5\beta_1,\qquad
\alpha_3\beta_0=\alpha_4\beta_2=\alpha_6\beta_1 .
$$
This is a split torus $T_0\cong(\mathbf G_m)^8$ defined over $\mathbb Z$
(free parameters $\alpha_0,\alpha_1,\alpha_4,\alpha_5,\beta_0,\dots,\beta_3$);
it preserves $K_3$ as checked directly on the five defining equations
$A_{00}=A_{10}=A_{43}=A_{20}+A_{51}=A_{30}+A_{42}+A_{61}=0$.
It permutes the planes $L\le K^4$ by $L\mapsto QL$ (more precisely $A|_L=0$
implies $PAQ|_{Q^{-1}L}=0$), hence permutes $\{I_L\}$ and $\{S_L\}$.

The weights on $V^*$ in the coordinate dual basis $q_0^*,\dots,q_{22}^*$ are
all distinct except
$$
\operatorname{wt}(q_{10}^*)=\operatorname{wt}(q_{16}^*)
=(\alpha_3\beta_0)=(\alpha_4\beta_2);
$$
thus there are 22 distinct weights, the only multiplicity-2 weight space being
$$
U=\langle q_{10}^*,q_{16}^*\rangle .
$$
(`toprove_model.py` checks this table exactly.)

### 2.2 Nine unipotent root subgroups

For each of the following pairs of strictly sparse integer matrices
$(X,Y)\in\mathfrak{gl}_7\times\mathfrak{gl}_4$ (nonzero entries listed),
put
$$
P(t)=I_7+tX,\qquad Q(t)=I_4+tY,\qquad g_t(A)=P(t)AQ(t).
$$
$$
\begin{array}{c|c|c}
 & X & Y\\ \hline
r_1 & X_{0,1}=1 & 0\\
r_4 & X_{2,0}=1 & 0\\
r_5 & X_{2,1}=1 & 0\\
r_6 & X_{3,0}=1 & 0\\
r_7 & X_{3,1}=1 & 0\\
r_9 & X_{3,2}=1,\ X_{6,5}=1 & 0\\
r_{12} & X_{2,5}=-1,\ X_{3,6}=-1 & Y_{0,1}=1\\
r_{13} & X_{3,4}=-1 & Y_{0,2}=1\\
r_{15} & X_{6,4}=-1 & Y_{1,2}=1
\end{array}
$$
For all nine pairs:
* $X^2=Y^2=0$, hence $P(t),Q(t)$ are invertible for every $t$;
* the identity $g_t(K_3)\subset K_3$ holds **identically in $t$ over
  $\mathbb Z$** (verified symbolically coefficient-by-coefficient in the five
  defining equations; `toprove_model.py`);
* in the row basis ordered $[e_1,e_0,e_5,e_2,e_4,e_6,e_3]$ every $X$ is
  strictly lower triangular, and in the standard column basis every $Y$ is
  strictly upper triangular.

Therefore all $P(t),Q(t)$ and $T_0$ lie in a product of triangular Borel
groups, and the Zariski-closed subgroup
$$
G:=\overline{\langle T_0,\ U_{r_i}(K)\ (i=1,\dots,9)\rangle}\ \le\ 
\mathrm{GL}_7\times\mathrm{GL}_4
$$
is a split connected solvable algebraic group defined over $K$.  For infinite
$K$, $G(K)$ is Zariski dense in $G$ (the K-points of each split torus and
additive root subgroup are dense and generate $G$).  Every $g=P\cdot Q\in G$
preserves $K_3$ and permutes the family $\{K_L\}$, hence permutes
$\{I_L\}$ and $\{S_L\}$ for $K$-rational $L$.  Consequently $X$ is stable
under $G(K)$; by density, $X_{\overline K}$ is stable under
$G_{\overline K}$.

By Borel's fixed point theorem, since $X\ne\varnothing$ is closed in the
complete variety $\mathrm{Fl}$, $G_{\overline K}$ has a fixed point
$(H,W)\in X(\overline K)$.

---

## 3. Every $G$-fixed flag in $\mathrm{Fl}$ is a coordinate flag

Work over $\overline K$, any characteristic.  Let $D_{r_i}$ denote the
derivative at $t=0$ of the action of $g_t$ on $V^*$.  Differentiation in $t$
shows that any $G$-stable subspace is $D_{r_i}$-stable for all nine roots.
(The exact integer matrices $L_i$ of $D_{r_i}$ in the basis $q_0^*,\dots,
q_{22}^*$ are in `G_model.json`; all their nonzero entries are $\pm1,\pm2$.)

Let $(H,W)$ be $G$-fixed.  It is in particular $T_0$-stable, so it is a direct
sum of weight subspaces, except that it may contain arbitrary subspaces of
the multiplicity-2 space $U=\langle q_{10}^*,q_{16}^*\rangle$.

* If $W\cap U=0$, then $W$ and $H$ are spanned by coordinate weight vectors
  $q_i^*$ (all other weight spaces are 1-dimensional).  Thus $(H,W)$ is a
  coordinate flag.

* Suppose $W\cap U\ne0$.  The action of four root derivatives on the two
  basis vectors of $U$ is (exactly, verified in `verify_fixed_logic.py`):
  $$
  \begin{array}{c|cc}
   & q_{10}^* & q_{16}^*\\ \hline
  D_{r_9} & q_6^* & 0\\
  D_{r_{12}} & -q_{20}^* & 0\\
  D_{r_{13}} & -q_{14}^* & q_{14}^*\\
  D_{r_{15}} & 0 & q_{15}^*
  \end{array}
  $$
  (all maps have no other nonzero components on $U$).
  First, $W\not\supset U$: otherwise $U\subset W$ and
  $D_{r_9}(q_{10}^*)=q_6^*$, $D_{r_{12}}(q_{10}^*)=-q_{20}^*$,
  $D_{r_{13}}(q_{10}^*)=-q_{14}^*$ would put three further independent weight
  vectors in $W$, giving $\dim W\ge5$.

  Hence $W\cap U=\langle \ell\rangle$ with $\ell=a q_{10}^*+b q_{16}^*$,
  $(a,b)\ne(0,0)$.  Then $W$ contains
  $$
  a q_6^*,\quad -a q_{20}^*,\quad (-a+b)q_{14}^*,\quad b q_{15}^*
  $$
  whenever the corresponding scalar is nonzero.
  * $a\ne0$, $b\ne0$, $b\ne a$: four further weight vectors, $\dim W\ge5$;
  * $a\ne0$, $b=a$: $q_6^*,q_{20}^*,q_{15}^*$ are nonzero, $\dim W\ge4$;
  * $a\ne0$, $b=0$: $q_6^*,q_{20}^*,q_{14}^*$ are nonzero, $\dim W\ge4$;
  * $a=0$, $b\ne0$: $W$ contains $q_{16}^*,q_{14}^*,q_{15}^*$, hence
    $W=\langle q_{14}^*,q_{15}^*,q_{16}^*\rangle$.
  In the last case $H\subset W$ is $T_0$-stable of dimension 2, so $H$ is
  spanned by two of these three coordinate vectors.  Thus again $(H,W)$ is
  a coordinate flag.

So **every $G$-fixed flag is a coordinate flag** in this statement:
$W=\langle q_i^*,q_j^*,q_k^*\rangle$ and
$H=\langle q_i^*,q_j^*\rangle$ for some distinct $i,j,k$.

---

## 4. Exact field-uniform elimination of the coordinate flags

A coordinate flag fixed by $G$ must also be $D_{r_i}$-stable for all nine
roots.  Reducing the integer matrices $L_i$ modulo the characteristic gives
two possible support patterns:

* characteristic $\ne2$: 83 coordinate flags (`Gflags.json`);
* characteristic $2$: 84 coordinate flags (`Gflags_p2.json`; only the extra
  flag $H=\langle q_0^*,q_3^*\rangle,\ W=\langle q_0^*,q_3^*,q_7^*\rangle$,
  because entries $2$ vanish mod 2).

For every one of the 84 flags in the union, the certificate
`uniform_coordflag_cert.json` gives one of the three coordinate planes
$$
M_0=\langle e_0,e_1\rangle,\quad M_1=\langle e_0,e_2\rangle,\quad
M_2=\langle e_0,e_3\rangle\quad\subset K^4
$$
such that, putting $L_j=M_j^\perp$ (so $L_0=\langle e_2,e_3\rangle$,
$L_1=\langle e_1,e_3\rangle$, $L_2=\langle e_1,e_2\rangle$) and
$K_{M_j}=\{A\in K_3:\text{ every row of }A\text{ lies in }M_j\}=K_{L_j}$,
the integer evaluation matrices of $H$ and $W$ on a basis of $K_{M_j}$
satisfy:
* every $r_W\times r_W$ minor of the evaluation matrix of $H$ is
  identically zero as an integer;
* the gcd of all $r_W\times r_W$ minors of the evaluation matrix of $W$ is
  $1$.
 
Hence over **every field** $K$,
$$
\operatorname{rank}(W|_{K_{L_j}})=r_W>\operatorname{rank}(H|_{K_{L_j}}),
$$
so $W\not\subset H+I_{L_j}$, i.e. $(H,W)\notin S_{L_j}$.

Field-uniformity of the bases of $K_{M_j}$ is certified as well:
`uniform_coordflag_cert.json` records the integer equation matrices for
$K_{M_j}$ and their Smith normal forms (all nonzero invariant factors $1$),
and primitive kernel bases (Smith normal form all $1$).  Therefore the same
basis spans $K_{M_j}$ over every field.

`verify_uniform.py` independently verifies all these exact integer statements:
it recomputes the Smith normal forms, checks the basis equations, checks all
vanishing minors of $H$, and checks that the gcd of the $W$-minors is $1$ for
all 84 flags.  A typical output:
```
plane certificates verified (SNF unit invariants, bases primitive): 3
all 84 coordinate-flag certificates verified: H has all rW minors 0; gcd of W rW-minors =1
flag list matches G-stability lists union: 84
```

But the Borel fixed point $(H,W)\in X(\overline K)\subset S_{L_j}$ for every
$K$-rational $L_j$, a contradiction.  Therefore no avoiding $T$ exists over
any infinite field $K$.  $\square$

---

## 5. Reproducibility / files

In this directory (`.ultramath/smy0kvpxj/m2/`):

* `toprove_model.py` — builds $K_3$, checks the torus weights, checks the nine
  root pairs preserve $K_3$ symbolically over $\mathbb Z$, verifies
  triangularity, computes the derivative matrices $L_{r_i}$, writes
  `G_model.json`, `Gflags.json`, `Gflags_p2.json`.  Run:
  `python3 toprove_model.py`.
* `build_cert.sage` — computes Smith normal forms and the coordinate-plane
  certificate `uniform_coordflag_cert.json`.  Run:
  `/opt/math/bin/sage build_cert.sage` (after `toprove_model.py`).
* `verify_uniform.py` — independent exact integer/Python verification of the
  certificate.  Run: `python3 verify_uniform.py`.
* `verify_fixed_logic.py` — checks the weight table and the four root actions
  used in the $G$-fixed flag classification, and the coverage of the 84
  flags.  Run: `python3 verify_fixed_logic.py`.
* Logs: `log_toprove_model.txt`, `log_verify_uniform.txt`,
  `log_verify_fixed_logic.txt`.

---

## 6. What this settles and what remains

* Covered here: **all infinite fields**, all characteristics (hence also all
  algebraically closed fields, repairing the weight-multiplicity gap in the
  previous `proof_algclosed.md`).
* Previously certified in `smy0gsgla` (not re-done here): $K=\mathbb F_2$
  (CNF UNSAT), $K=\mathbb F_3$ (exact SAT UNSAT), $|K|=4$ (bit-pair CNF),
  and finite $|K|\ge9$ by the degree bound in `proof_algclosed.md` (subject
  to the finite-field audit of the rank-drop case).
* Remaining finite fields: $\mathbb F_5,\mathbb F_7,\mathbb F_8$ (and the
  rank-stratified proof for $|K|\ge5$ if one wants to replace the
  degree-bound argument).
