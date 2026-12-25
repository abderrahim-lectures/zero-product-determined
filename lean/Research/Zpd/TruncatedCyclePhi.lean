import Research.Zpd.TruncatedCycle

/-!
# The two-sided zero-pair functional `Phi_q` for the truncated cycle algebra

This module formalizes Section 4--6 of `papers/zpd-truncated-cycle.tex`:

* the functional `Phi_q` of formula (4.1);
* the block-matrix encoding of multiplication and the identity
  `Phi_q(x,y) = trace (A(x) C(y))`;
* the upper-triangular idempotent projection lemma on the standard flag of `F^q`;
* `thm:phi-vanishes`: `Phi_q(x,y) = 0` whenever `x*y = y*x = 0`;
* the witness tensor `t_q` and `prop:witness`;
* `cor:bq-not-2zpd`: `B_q` is zpd but not two-sided zpd;
* `prop:multiplication`, `prop:rank-t`, and `prop:w0-bound`.

All arguments are characteristic free.
-/

set_option linter.unusedSectionVars false

open scoped TensorProduct
open LinearMap

namespace TruncatedCycle

namespace Bq

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

/-! ## Coefficient functionals and bilinear tensor coordinates -/

/-- The linear functional extracting the basis coefficient `x_{i,r}`. -/
def coeffLin (i : Fin q) (r : Fin (q+1)) : Bq F q →ₗ[F] F where
  toFun x := x.coeff i r
  map_add' x y := coeff_add x y i r
  map_smul' c x := by rw [coeff_smul, smul_eq_mul]; rfl

@[simp] lemma coeffLin_apply (i : Fin q) (r : Fin (q+1)) (x : Bq F q) :
    coeffLin (F := F) (q := q) i r x = x.coeff i r := rfl

/-- The bilinear form `(x,y) ↦ x_{i,r} y_{j,s}` on `B_q`. -/
def bilinCoeff (i : Fin q) (r : Fin (q+1)) (j : Fin q) (s : Fin (q+1)) :
    Bq F q →ₗ[F] Bq F q →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => x.coeff i r * y.coeff j s)
    (by intro x y z; rw [coeff_add, add_mul])
    (by intro c x y; rw [coeff_smul, smul_eq_mul, mul_assoc])
    (by intro x y z; rw [coeff_add, mul_add])
    (by intro c x y; rw [coeff_smul, smul_eq_mul, mul_left_comm])

/-- The linear functional on `B_q ⊗ B_q` extracting the coefficient of
`p_{i,r} ⊗ p_{j,s}` in the basis expansion of a tensor. On pure tensors it is
`x_{i,r} y_{j,s}`. -/
noncomputable def tensorCoeff (i : Fin q) (r : Fin (q+1)) (j : Fin q) (s : Fin (q+1)) :
    Bq F q ⊗[F] Bq F q →ₗ[F] F :=
  TensorProduct.lift (bilinCoeff (F := F) (q := q) i r j s)

@[simp] lemma tensorCoeff_tmul (i : Fin q) (r : Fin (q+1)) (j : Fin q) (s : Fin (q+1))
    (x y : Bq F q) :
    tensorCoeff (F := F) (q := q) i r j s (x ⊗ₜ[F] y) = x.coeff i r * y.coeff j s := rfl

/-! ## The functional `Phi_q` (formula (4.1)) -/

/-- The bilinear functional `Phi_q : B_q × B_q → F` of formula (4.1):
`Phi_q(x,y) = Σ_{i=0}^{q-1} Σ_{r=0}^{q-i-1} x_{i,r} y_{i+r,q-r}`. -/
noncomputable def phiBilin : Bq F q →ₗ[F] Bq F q →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun x y => ∑ i : Fin q, ∑ r : Fin (q+1),
      if i.val + r.val < q then
        x.coeff i r * y.coeff (shift i r.val) ⟨q - r.val, by
          exact Nat.lt_succ_of_le (Nat.sub_le q r.val)⟩
      else 0)
    (by
      intro x y z
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [coeff_add, add_mul]
      split_ifs <;> ring)
    (by
      intro c x y
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [coeff_smul]
      split_ifs <;> ring)
    (by
      intro x y z
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [coeff_add, mul_add]
      split_ifs <;> ring)
    (by
      intro c x y
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [coeff_smul]
      split_ifs <;> ring)

@[simp] lemma phiBilin_apply (x y : Bq F q) :
    phiBilin (F := F) (q := q) x y =
      ∑ i : Fin q, ∑ r : Fin (q+1),
        if i.val + r.val < q then
          x.coeff i r * y.coeff (shift i r.val) ⟨q - r.val, by
            exact Nat.lt_succ_of_le (Nat.sub_le q r.val)⟩
        else 0 := rfl

/-- `Phi_q` as a linear functional on the tensor product `B_q ⊗ B_q`. -/
noncomputable def phiLin : Bq F q ⊗[F] Bq F q →ₗ[F] F :=
  TensorProduct.lift (phiBilin (F := F) (q := q))

@[simp] lemma phiLin_tmul (x y : Bq F q) :
    phiLin (F := F) (q := q) (x ⊗ₜ[F] y) = phiBilin (F := F) (q := q) x y := rfl

/-- Evaluation of `Phi_q` on two basis paths. It is `1` exactly when the
first length `r` fits before the cut (`a + r < q`), the second start is
`a + r` modulo `q`, and the lengths add to `q`. -/
lemma phiBilin_p (a b : Fin q) (r s : Fin (q+1)) :
    phiBilin (F := F) (q := q) (p a r.val) (p b s.val) =
      if a.val + r.val < q ∧ b = shift a r.val ∧ s.val = q - r.val then (1 : F) else 0 := by
  classical
  rw [phiBilin_apply]
  by_cases hcond : a.val + r.val < q ∧ b = shift a r.val ∧ s.val = q - r.val
  · rw [if_pos hcond]
    obtain ⟨h1, h2, h3⟩ := hcond
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos h1, coeff_p, coeff_p]
        rw [if_pos (by simp : a = a ∧ r.val = r.val)]
        rw [if_pos (by exact ⟨h2.symm, h3.symm⟩)]
        ring
      · intro t _ ht
        by_cases h1t : a.val + t.val < q
        · rw [if_pos h1t]
          have hfirst : (p a r.val : Bq F q).coeff a t = 0 := by
            rw [coeff_p, if_neg]
            intro hc
            exact ht (Fin.ext hc.2)
          rw [hfirst, zero_mul]
        · rw [if_neg h1t]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro t _
      by_cases h1t : a'.val + t.val < q
      · rw [if_pos h1t]
        have hfirst : (p a r.val : Bq F q).coeff a' t = 0 := by
          rw [coeff_p, if_neg]
          intro hc
          exact ha' hc.1
        rw [hfirst, zero_mul]
      · rw [if_neg h1t]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro a' _
    apply Finset.sum_eq_zero
    intro t _
    by_cases h1t : a'.val + t.val < q
    · rw [if_pos h1t]
      by_cases hpair : a' = a ∧ t.val = r.val
      · have hfirst : (p a r.val : Bq F q).coeff a' t = 1 := by
          rw [coeff_p, if_pos]
          exact ⟨hpair.1, hpair.2⟩
        have hsecond : (p b s.val : Bq F q).coeff (shift a' t.val)
            ⟨q - t.val, Nat.lt_succ_of_le (Nat.sub_le q t.val)⟩ = 0 := by
          rw [coeff_p, if_neg]
          intro hc
          apply hcond
          have h1t' : a.val + r.val < q := by
            rw [← hpair.1, ← hpair.2]
            exact h1t
          refine ⟨h1t', ?_, ?_⟩
          · have hc1 := hc.1
            rw [hpair.1, hpair.2] at hc1
            exact hc1.symm
          · have hc2 := hc.2
            rw [hpair.2] at hc2
            exact hc2.symm
        rw [hfirst, hsecond, mul_zero]
      · have hfirst : (p a r.val : Bq F q).coeff a' t = 0 := by
          rw [coeff_p, if_neg]
          exact hpair
        rw [hfirst, zero_mul]
    · rw [if_neg h1t]


/-! ## The block-matrix encoding (formula (4.2)) -/

/-- The upper-triangular matrix `A(x)` of formula (4.2):
`A_ab = x_{a, b-a}` for `a ≤ b` and `0` otherwise. -/
def matA (x : Bq F q) : Matrix (Fin q) (Fin q) F :=
  fun a b =>
    if a.val ≤ b.val then
      x.coeff a ⟨b.val - a.val, by
        exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le b.val a.val) b.isLt)⟩
    else 0

/-- The lower-triangular matrix `C(x)` of formula (4.2):
`C_ab = x_{a, q+b-a}` for `b ≤ a` and `0` otherwise. -/
def matC (x : Bq F q) : Matrix (Fin q) (Fin q) F :=
  fun a b =>
    if h : b.val ≤ a.val then
      x.coeff a ⟨q + b.val - a.val, by
        have hle : q + b.val - a.val ≤ q :=
          (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left h q)
        exact Nat.lt_succ_of_le hle⟩
    else 0

lemma matA_apply_of_le (x : Bq F q) (a b : Fin q) (h : a.val ≤ b.val) :
    matA (F := F) (q := q) x a b =
      x.coeff a ⟨b.val - a.val, by
        exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le b.val a.val) b.isLt)⟩ := by
  rw [matA, if_pos h]

lemma matA_apply_of_gt (x : Bq F q) (a b : Fin q) (h : b.val < a.val) :
    matA (F := F) (q := q) x a b = 0 := by
  rw [matA, if_neg (by linarith)]

lemma matC_apply_of_le (x : Bq F q) (a b : Fin q) (h : b.val ≤ a.val) :
    matC (F := F) (q := q) x a b =
      x.coeff a ⟨q + b.val - a.val, by
        have hle : q + b.val - a.val ≤ q :=
          (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left h q)
        exact Nat.lt_succ_of_le hle⟩ := by
  rw [matC, dif_pos h]

lemma matC_apply_of_gt (x : Bq F q) (a b : Fin q) (h : a.val < b.val) :
    matC (F := F) (q := q) x a b = 0 := by
  rw [matC, dif_neg (by linarith)]

lemma matA_upper (x : Bq F q) (a b : Fin q) (h : b.val < a.val) :
    matA (F := F) (q := q) x a b = 0 := matA_apply_of_gt x a b h

lemma matC_lower (x : Bq F q) (a b : Fin q) (h : a.val < b.val) :
    matC (F := F) (q := q) x a b = 0 := matC_apply_of_gt x a b h


lemma shift_eq_mk_of_lt (a : Fin q) (r : ℕ) (h : a.val + r < q) :
    shift a r = ⟨a.val + r, h⟩ := by
  apply Fin.ext
  simp only [shift_val]
  exact Nat.mod_eq_of_lt h

lemma shift_eq_mk_of_ge (a : Fin q) (r : ℕ) (h : q ≤ a.val + r) (hlt : a.val + r < 2 * q) :
    shift a r = ⟨a.val + r - q, by
      rw [tsub_lt_iff_right h]
      linarith⟩ := by
  apply Fin.ext
  simp only [shift_val]
  have hdecomp : a.val + r = q + (a.val + r - q) := (Nat.add_sub_cancel' h).symm
  have hlt' : a.val + r - q < q := by
    rw [tsub_lt_iff_right h]
    linarith
  rw [hdecomp, Nat.add_mod, Nat.mod_self, zero_add, Nat.add_sub_cancel_left]
  simp only [Nat.mod_eq_of_lt hlt']

/-- Coefficient formula for a non-wrapping product: for `a + t < q`, the
coefficient of `p_{a,t}` in `x*y` is the `(a, a+t)` entry of `A(x) A(y)`. -/
lemma coeff_mul_nonwrap (x y : Bq F q) (a : Fin q) (t : Fin (q+1))
    (h : a.val + t.val < q) :
    (x * y).coeff a t =
      (matA x * matA y) a ⟨a.val + t.val, h⟩ := by
  classical
  rw [mul_eq, coeff_mul, Matrix.mul_apply]
  -- rewrite the matrix product sum into a filtered sum over k in [a, a+t]
  have hterm : ∀ k : Fin q,
      matA x a k * matA y k ⟨a.val + t.val, h⟩ =
        if a.val ≤ k.val ∧ k.val ≤ a.val + t.val then
          x.coeff a ⟨k.val - a.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩ *
          y.coeff k ⟨a.val + t.val - k.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le (a.val + t.val) k.val) h)⟩
        else 0 := by
    intro k
    by_cases h1 : a.val ≤ k.val
    · by_cases h2 : k.val ≤ a.val + t.val
      · rw [matA_apply_of_le x a k h1,
          matA_apply_of_le y k ⟨a.val + t.val, h⟩ h2,
          if_pos ⟨h1, h2⟩]
      · rw [matA_apply_of_le x a k h1,
          matA_apply_of_gt y k ⟨a.val + t.val, h⟩ (by linarith), mul_zero,
          if_neg (by intro hc; exact h2 hc.2)]
    · rw [matA_apply_of_gt x a k (by linarith), zero_mul,
        if_neg (by intro hc; exact h1 hc.1)]
  have hsum : (∑ k : Fin q, matA x a k * matA y k ⟨a.val + t.val, h⟩) =
      ∑ k : Fin q, (if a.val ≤ k.val ∧ k.val ≤ a.val + t.val then
          x.coeff a ⟨k.val - a.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩ *
          y.coeff k ⟨a.val + t.val - k.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le (a.val + t.val) k.val) h)⟩
        else 0) := Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  rw [← Finset.sum_filter (s := Finset.univ)
    (p := fun k : Fin q => a.val ≤ k.val ∧ k.val ≤ a.val + t.val)]
  have hdite : (∑ r : Fin (q+1),
      if h : r.val ≤ t.val then
        x.coeff a r * y.coeff (shift a r.val) ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩ else 0) =
      ∑ r : Fin (q+1),
      if r.val ≤ t.val then
        x.coeff a r * y.coeff (shift a r.val) ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r.val ≤ t.val
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  rw [hdite]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun r : Fin (q+1) => r.val ≤ t.val)]
  refine Finset.sum_bij (fun r hr => ⟨a.val + r.val, by
      have hr' : r.val ≤ t.val := (Finset.mem_filter.mp hr).2
      linarith⟩) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : r.val ≤ t.val := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor <;> linarith
  · intro r1 hr1 r2 hr2 heq
    have hval : a.val + r1.val = a.val + r2.val := congrArg Fin.val heq
    exact Fin.ext (by linarith)
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, h1, h2⟩ := hk
    refine ⟨⟨k.val - a.val, Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show k.val - a.val ≤ t.val
      rw [Nat.sub_le_iff_le_add]
      linarith
    · apply Fin.ext
      simp only
      exact Nat.add_sub_cancel' h1
  · intro r hr
    have hr' : r.val ≤ t.val := (Finset.mem_filter.mp hr).2
    have hrq : r.val < q + 1 := r.isLt
    rw [shift_eq_mk_of_lt a r.val (by linarith)]
    congr 2
    · apply Fin.ext; simp only; rw [Nat.add_sub_cancel_left]
    · apply Fin.ext; simp only; rw [Nat.add_sub_add_left]


/-- The wrapping column index `b = a + t - q` for `a ∈ Fin q` and `t ∈ Fin (q+1)`
with `q ≤ a + t`. -/
def wrapIdx (a : Fin q) (t : Fin (q+1)) (h : q ≤ a.val + t.val) : Fin q :=
  ⟨a.val + t.val - q, by
    have ht : t.val ≤ q := Nat.le_of_lt_succ t.isLt
    have hle : a.val + t.val - q ≤ a.val :=
      (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left ht a.val)
    exact lt_of_le_of_lt hle a.isLt⟩

@[simp] lemma wrapIdx_val (a : Fin q) (t : Fin (q+1)) (h : q ≤ a.val + t.val) :
    (wrapIdx a t h).val = a.val + t.val - q := rfl

lemma wrapIdx_le (a : Fin q) (t : Fin (q+1)) (h : q ≤ a.val + t.val) :
    (wrapIdx a t h).val ≤ a.val := by
  rw [wrapIdx_val]
  exact (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left (Nat.le_of_lt_succ t.isLt) a.val)

/-- A total coordinate function used to write the `C(y)` entry without a
dependent `if`. In the range where it is used it equals `q + b - k`. -/
def wrapCoord (b k : Fin q) : Fin (q+1) :=
  if h : q + b.val - k.val < q + 1 then ⟨q + b.val - k.val, h⟩ else 0

lemma wrapCoord_eq (b k : Fin q) (h : q + b.val - k.val < q + 1) :
    wrapCoord b k = ⟨q + b.val - k.val, h⟩ := by
  rw [wrapCoord, dif_pos h]

/-- The `(a, a+t-q)` entry of `A(x) C(y)` in the wrapping range. -/
lemma matA_mul_matC_wrap (x y : Bq F q) (a : Fin q) (t : Fin (q+1))
    (h : q ≤ a.val + t.val) :
    (matA x * matC y) a (wrapIdx a t h) =
      ∑ r : Fin (q+1), if r.val < q - a.val then
        x.coeff a r * y.coeff (shift a r.val)
          ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  set b := wrapIdx a t h with hbdef
  have hbval : b.val = a.val + t.val - q := rfl
  have hba : b.val ≤ a.val := wrapIdx_le a t h
  have hqb : q + b.val = a.val + t.val := by
    rw [hbval]
    exact Nat.add_sub_cancel' h
  have hterm : ∀ k : Fin q,
      matA x a k * matC y k b =
        if a.val ≤ k.val then
          x.coeff a ⟨k.val - a.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩ *
          y.coeff k (wrapCoord b k)
        else 0 := by
    intro k
    by_cases h1 : a.val ≤ k.val
    · have hbk : b.val ≤ k.val := le_trans hba h1
      have hcoordle : q + b.val - k.val ≤ q :=
        (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left hbk q)
      have hcoordlt : q + b.val - k.val < q + 1 := Nat.lt_succ_of_le hcoordle
      rw [matA_apply_of_le x a k h1, matC_apply_of_le y k b hbk, if_pos h1,
        wrapCoord_eq b k hcoordlt]
    · have hka : k.val < a.val := Nat.lt_of_not_le h1
      rw [matA_apply_of_gt x a k hka, zero_mul, if_neg h1]
  have hsum : (∑ k : Fin q, matA x a k * matC y k b) =
      ∑ k : Fin q, (if a.val ≤ k.val then
          x.coeff a ⟨k.val - a.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩ *
          y.coeff k (wrapCoord b k)
        else 0) := Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun k : Fin q => a.val ≤ k.val)]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun r : Fin (q+1) => r.val < q - a.val)]
  refine Finset.sum_bij (fun k hk => ⟨k.val - a.val, by
      exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le k.val a.val) k.isLt)⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : a.val ≤ k.val := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show k.val - a.val < q - a.val
    have hkq : k.val < q := k.isLt
    have hsum' : k.val - a.val + a.val < q - a.val + a.val := by
      rw [Nat.sub_add_cancel hk', Nat.sub_add_cancel (le_of_lt a.isLt)]
      exact hkq
    exact Nat.lt_of_add_lt_add_right hsum'
  · intro k1 hk1 k2 hk2 heq
    have h1 : a.val ≤ k1.val := (Finset.mem_filter.mp hk1).2
    have h2 : a.val ≤ k2.val := (Finset.mem_filter.mp hk2).2
    have hval : k1.val - a.val = k2.val - a.val := congrArg Fin.val heq
    exact Fin.ext (by
      have := congrArg (fun x => a.val + x) hval
      rw [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at this
      exact this)
  · intro r hr
    have hr' : r.val < q - a.val := (Finset.mem_filter.mp hr).2
    have har : a.val + r.val < q := by
      rw [Nat.add_comm]
      exact (Nat.lt_sub_iff_add_lt).mp hr'
    refine ⟨⟨a.val + r.val, har⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      linarith
    · apply Fin.ext
      simp only
      exact Nat.add_sub_cancel_left a.val r.val
  · intro k hk
    have hk' : a.val ≤ k.val := (Finset.mem_filter.mp hk).2
    have hshift : shift a (k.val - a.val) = k := by
      have hklt : a.val + (k.val - a.val) < q := by
        rw [Nat.add_sub_cancel' hk']
        exact k.isLt
      rw [shift_eq_mk_of_lt a (k.val - a.val) hklt]
      apply Fin.ext
      simp only
      exact Nat.add_sub_cancel' hk'
    have hidx : q + b.val - k.val = t.val - (k.val - a.val) := by
      rw [hqb]
      have hkadd : a.val + (k.val - a.val) = k.val := Nat.add_sub_cancel' hk'
      calc a.val + t.val - k.val
          = a.val + t.val - (a.val + (k.val - a.val)) := by rw [hkadd]
        _ = t.val - (k.val - a.val) := Nat.add_sub_add_left ..
    have hcoord : wrapCoord b k =
        ⟨t.val - (k.val - a.val),
          Nat.lt_of_le_of_lt (Nat.sub_le t.val (k.val - a.val)) t.isLt⟩ := by
      rw [wrapCoord_eq b k]
      · apply Fin.ext
        simp only [hidx]
      · rw [hidx]
        exact Nat.lt_of_le_of_lt (Nat.sub_le t.val (k.val - a.val)) t.isLt
    rw [hcoord, hshift]


/-- The `(a, a+t-q)` entry of `C(x) A(y)` in the wrapping range. -/
lemma matC_mul_matA_wrap (x y : Bq F q) (a : Fin q) (t : Fin (q+1))
    (h : q ≤ a.val + t.val) :
    (matC x * matA y) a (wrapIdx a t h) =
      ∑ r : Fin (q+1), if q - a.val ≤ r.val ∧ r.val ≤ t.val then
        x.coeff a r * y.coeff (shift a r.val)
          ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  set b := wrapIdx a t h with hbdef
  have hbval : b.val = a.val + t.val - q := rfl
  have hba : b.val ≤ a.val := wrapIdx_le a t h
  have hqb : q + b.val = a.val + t.val := by
    rw [hbval]
    exact Nat.add_sub_cancel' h
  have hq_ac : q = a.val + (q - a.val) :=
    (Nat.add_sub_cancel' (le_of_lt a.isLt)).symm
  have hqk : ∀ k : Fin q, q + k.val - a.val = k.val + (q - a.val) := by
    intro k
    rw [Nat.add_comm q k.val, Nat.add_sub_assoc (le_of_lt a.isLt) k.val]
  have ht_bc : t.val = b.val + (q - a.val) := by
    have ht_eq : t.val = q + b.val - a.val := by
      rw [hqb, Nat.add_sub_cancel_left]
    rw [ht_eq, hqk b]
  have hq_ge : q - a.val ≤ t.val := by
    rw [ht_bc]
    exact Nat.le_add_left _ _
  have hterm : ∀ k : Fin q,
      matC x a k * matA y k b =
        if k.val ≤ b.val then
          x.coeff a (wrapCoord k a) *
          y.coeff k ⟨b.val - k.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le b.val k.val) b.isLt)⟩
        else 0 := by
    intro k
    by_cases h1 : k.val ≤ b.val
    · have hka : k.val ≤ a.val := le_trans h1 hba
      have hcoordle : q + k.val - a.val ≤ q :=
        (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left hka q)
      have hcoordlt : q + k.val - a.val < q + 1 := Nat.lt_succ_of_le hcoordle
      rw [matC_apply_of_le x a k hka, matA_apply_of_le y k b h1, if_pos h1,
        wrapCoord_eq k a hcoordlt]
    · have hbk : b.val < k.val := Nat.lt_of_not_le h1
      rw [matA_apply_of_gt y k b hbk, mul_zero, if_neg h1]
  have hsum : (∑ k : Fin q, matC x a k * matA y k b) =
      ∑ k : Fin q, (if k.val ≤ b.val then
          x.coeff a (wrapCoord k a) *
          y.coeff k ⟨b.val - k.val, by
            exact Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le b.val k.val) b.isLt)⟩
        else 0) := Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun k : Fin q => k.val ≤ b.val)]
  rw [← Finset.sum_filter (s := Finset.univ)
    (p := fun r : Fin (q+1) => q - a.val ≤ r.val ∧ r.val ≤ t.val)]
  refine Finset.sum_bij (fun k hk => ⟨q + k.val - a.val, by
      have hk' : k.val ≤ b.val := (Finset.mem_filter.mp hk).2
      have hka : k.val ≤ a.val := le_trans hk' hba
      have hcoordle : q + k.val - a.val ≤ q :=
        (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left hka q)
      exact Nat.lt_succ_of_le hcoordle⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k.val ≤ b.val := (Finset.mem_filter.mp hk).2
    have hka : k.val ≤ a.val := le_trans hk' hba
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · exact Nat.sub_le_sub_right (by linarith : q ≤ q + k.val) a.val
    · show q + k.val - a.val ≤ t.val
      rw [ht_bc]
      rw [hqk k]
      exact Nat.add_le_add_right hk' (q - a.val)
  · intro k1 hk1 k2 hk2 heq
    have hval : q + k1.val - a.val = q + k2.val - a.val := congrArg Fin.val heq
    have hka1 : k1.val ≤ a.val := le_trans (Finset.mem_filter.mp hk1).2 hba
    have hka2 : k2.val ≤ a.val := le_trans (Finset.mem_filter.mp hk2).2 hba
    have h1a : a.val ≤ q + k1.val := by linarith
    have h2a : a.val ≤ q + k2.val := by linarith
    have hEq := congrArg (fun x => x + a.val) hval
    rw [Nat.sub_add_cancel h1a, Nat.sub_add_cancel h2a] at hEq
    exact Fin.ext (by linarith)
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨-, hrlo, hrhi⟩ := hr
    have har_le : a.val + r.val ≤ q + b.val := by
      rw [hqb]
      linarith
    have hk_le_b : a.val + r.val - q ≤ b.val :=
      (Nat.sub_le_iff_le_add).mpr (by linarith)
    have hk_lt : a.val + r.val - q < q := lt_of_le_of_lt hk_le_b b.isLt
    refine ⟨⟨a.val + r.val - q, hk_lt⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hk_le_b⟩
    · apply Fin.ext
      simp only
      have hq_le' : q ≤ r.val + a.val := (Nat.sub_le_iff_le_add).mp hrlo
      have hq_le : q ≤ a.val + r.val := by
        rw [Nat.add_comm]
        exact hq_le'
      have hdec : q + (a.val + r.val - q) = a.val + r.val := Nat.add_sub_cancel' hq_le
      rw [hdec, Nat.add_sub_cancel_left]
  · intro k hk
    have hk' : k.val ≤ b.val := (Finset.mem_filter.mp hk).2
    have hka : k.val ≤ a.val := le_trans hk' hba
    have hcoordle : q + k.val - a.val ≤ q :=
      (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left hka q)
    have hcoordlt : q + k.val - a.val < q + 1 := Nat.lt_succ_of_le hcoordle
    have hcoord : wrapCoord k a = ⟨q + k.val - a.val, hcoordlt⟩ :=
      wrapCoord_eq k a hcoordlt
    have hshift : shift a (q + k.val - a.val) = k := by
      have hsum_val : a.val + (q + k.val - a.val) = q + k.val := by
        rw [hqk k]
        calc a.val + (k.val + (q - a.val))
            = (a.val + (q - a.val)) + k.val := by ac_rfl
          _ = q + k.val := by rw [Nat.add_sub_cancel' (le_of_lt a.isLt)]
      have hqle : q ≤ a.val + (q + k.val - a.val) := by
        rw [hsum_val]
        exact Nat.le_add_right q k.val
      have hlt : a.val + (q + k.val - a.val) < 2 * q := by
        rw [hsum_val]
        have hkq : k.val < q := k.isLt
        linarith
      rw [shift_eq_mk_of_ge a (q + k.val - a.val) hqle hlt]
      apply Fin.ext
      simp only
      rw [hsum_val]
      exact Nat.add_sub_cancel_left q k.val
    have hidx : b.val - k.val = t.val - (q + k.val - a.val) := by
      rw [ht_bc]
      have hdecomp : b.val + (q - a.val) =
          (q + k.val - a.val) + (b.val - k.val) := by
        rw [hqk k]
        calc b.val + (q - a.val)
            = (k.val + (b.val - k.val)) + (q - a.val) := by
                rw [Nat.add_sub_cancel' hk']
          _ = (k.val + (q - a.val)) + (b.val - k.val) := by ac_rfl
      rw [hdecomp, Nat.add_sub_cancel_left]
    rw [hcoord, hshift]
    congr 1
    apply congrArg (fun z : Fin (q + 1) => y.coeff k z)
    apply Fin.ext
    simp only [hidx]


/-- Coefficient formula for a wrapping product: for `q ≤ a + t`, the
coefficient of `p_{a,t}` in `x*y` is the `(a, a+t-q)` entry of
`A(x) C(y) + C(x) A(y)`. -/
lemma coeff_mul_wrap (x y : Bq F q) (a : Fin q) (t : Fin (q+1))
    (h : q ≤ a.val + t.val) :
    (x * y).coeff a t =
      (matA x * matC y + matC x * matA y) a (wrapIdx a t h) := by
  rw [mul_eq, coeff_mul, Matrix.add_apply,
    matA_mul_matC_wrap x y a t h, matC_mul_matA_wrap x y a t h]
  have hqa : q - a.val ≤ t.val := by
    rw [Nat.sub_le_iff_le_add, Nat.add_comm]
    exact h
  -- convert the dependent `if` in `coeff_mul` into a plain one
  have hdite : (∑ r : Fin (q+1),
      if hr : r.val ≤ t.val then
        x.coeff a r * y.coeff (shift a r.val)
          ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
      else 0) =
      ∑ r : Fin (q+1),
        if r.val ≤ t.val then
          x.coeff a r * y.coeff (shift a r.val)
            ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
        else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r.val ≤ t.val
    · rw [dif_pos hr, if_pos hr]
    · rw [dif_neg hr, if_neg hr]
  rw [hdite]
  have hsplit : (∑ r : Fin (q+1),
        if r.val ≤ t.val then
          x.coeff a r * y.coeff (shift a r.val)
            ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
        else 0) =
      (∑ r : Fin (q+1), if r.val < q - a.val then
          x.coeff a r * y.coeff (shift a r.val)
            ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
        else 0) +
      (∑ r : Fin (q+1), if q - a.val ≤ r.val ∧ r.val ≤ t.val then
          x.coeff a r * y.coeff (shift a r.val)
            ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hlt : r.val < q - a.val
    · have hrt : r.val ≤ t.val := le_trans (le_of_lt hlt) hqa
      have hnot : ¬ (q - a.val ≤ r.val) := by linarith
      rw [if_pos hrt, if_pos hlt, if_neg (fun hc => hnot hc.1), add_zero]
    · by_cases hrt : r.val ≤ t.val
      · have hge : q - a.val ≤ r.val := le_of_not_gt hlt
        rw [if_pos hrt, if_neg hlt, if_pos ⟨hge, hrt⟩, zero_add]
      · rw [if_neg hrt, if_neg hlt,
          if_neg (by intro hc; exact hrt hc.2), add_zero]
  rw [hsplit]


/-! ## Consequences of the block encoding -/

/-- A product of two upper-triangular matrices is upper triangular. -/
lemma mul_upper_triangular {M N : Matrix (Fin q) (Fin q) F}
    (hM : ∀ i j : Fin q, j.val < i.val → M i j = 0)
    (hN : ∀ i j : Fin q, j.val < i.val → N i j = 0) :
    ∀ i j : Fin q, j.val < i.val → (M * N) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i.val ≤ k.val
  · have hjk : j.val < k.val := lt_of_lt_of_le hji hik
    rw [hN k j hjk, mul_zero]
  · have hki : k.val < i.val := Nat.lt_of_not_le hik
    rw [hM i k hki, zero_mul]

/-- Lemma `lem:block-encoding` (a): the non-wrapping and wrapping coefficients of
`xy` are the entries of `A(x)A(y)` and of the lower-triangular part of
`A(x)C(y) + C(x)A(y)`. -/
lemma mul_eq_zero_iff_mats (x y : Bq F q) :
    x * y = 0 ↔
      (matA x * matA y = 0 ∧
       ∀ a b : Fin q, b.val ≤ a.val →
         (matA x * matC y + matC x * matA y) a b = 0) := by
  classical
  constructor
  · intro hxy
    constructor
    · ext a b
      by_cases hle : a.val ≤ b.val
      · have ht_lt : b.val - a.val < q :=
          lt_of_le_of_lt (Nat.sub_le b.val a.val) b.isLt
        let t : Fin (q+1) := ⟨b.val - a.val, Nat.lt_succ_of_lt ht_lt⟩
        have hnon : a.val + t.val < q := by
          have hval : a.val + t.val = b.val := by
            simp only [t]
            exact Nat.add_sub_cancel' hle
          rw [hval]
          exact b.isLt
        have heq := coeff_mul_nonwrap x y a t hnon
        have hb : (⟨a.val + t.val, hnon⟩ : Fin q) = b := by
          apply Fin.ext
          simp only [t]
          exact Nat.add_sub_cancel' hle
        have hcoeff : (x * y).coeff a t = 0 := by
          rw [hxy]
          exact coeff_zero a t
        rw [hcoeff] at heq
        rw [hb] at heq
        rw [Matrix.zero_apply]
        exact heq.symm
      · have hgt : b.val < a.val := Nat.lt_of_not_le hle
        have h := mul_upper_triangular
          (fun i j hji => matA_apply_of_gt x i j hji)
          (fun i j hji => matA_apply_of_gt y i j hji) a b hgt
        rw [h, Matrix.zero_apply]
    · intro a b hba
      have ht_lt : q + b.val - a.val < q + 1 := by
        have hle : q + b.val - a.val ≤ q :=
          (Nat.sub_le_iff_le_add).mpr (Nat.add_le_add_left hba q)
        exact Nat.lt_succ_of_le hle
      let t : Fin (q+1) := ⟨q + b.val - a.val, ht_lt⟩
      have hval : a.val + t.val = q + b.val := Nat.add_sub_cancel' (by
        have ha : a.val < q := a.isLt
        linarith)
      have hwrap : q ≤ a.val + t.val := by
        rw [hval]
        exact Nat.le_add_right q b.val
      have hwrapidx : wrapIdx a t hwrap = b := by
        apply Fin.ext
        simp only [wrapIdx_val]
        rw [hval]
        exact Nat.add_sub_cancel_left q b.val
      have heq := coeff_mul_wrap x y a t hwrap
      rw [hwrapidx] at heq
      have hcoeff : (x * y).coeff a t = 0 := by
        rw [hxy]
        exact coeff_zero a t
      rw [← heq, hcoeff]
  · intro h
    ext a t
    rw [coeff_zero]
    by_cases hlt : a.val + t.val < q
    · rw [coeff_mul_nonwrap x y a t hlt]
      have hAB := congrFun (congrFun h.1 a) ⟨a.val + t.val, hlt⟩
      rw [Matrix.zero_apply] at hAB
      exact hAB
    · have hge : q ≤ a.val + t.val := Nat.le_of_not_gt hlt
      rw [coeff_mul_wrap x y a t hge]
      exact h.2 a (wrapIdx a t hge) (wrapIdx_le a t hge)

/-- Lemma `lem:block-encoding` (c): `Phi_q(x,y) = trace (A(x) C(y))`. -/
lemma phiBilin_eq_trace (x y : Bq F q) :
    phiBilin (F := F) (q := q) x y = Matrix.trace (matA x * matC y) := by
  classical
  rw [phiBilin_apply, Matrix.trace]
  simp only [Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro a _
  let tq : Fin (q+1) := ⟨q, Nat.lt_succ_self q⟩
  have hge : q ≤ a.val + tq.val := by
    simp only [tq]
    exact Nat.le_add_left q a.val
  have hwrap : wrapIdx a tq hge = a := by
    apply Fin.ext
    simp only [wrapIdx_val, tq]
    exact Nat.add_sub_cancel_right a.val q
  have hlem := matA_mul_matC_wrap x y a tq hge
  rw [hwrap] at hlem
  simp only [tq] at hlem
  rw [hlem]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : a.val + r.val < q
  · have hlt : r.val < q - a.val := by
      apply (Nat.lt_sub_iff_add_lt).mpr
      rw [Nat.add_comm]
      exact hr
    rw [if_pos hr, if_pos hlt]
  · have hlt : ¬ r.val < q - a.val := by
      intro hc
      apply hr
      have := (Nat.lt_sub_iff_add_lt).mp hc
      rw [Nat.add_comm]
      exact this
    rw [if_neg hr, if_neg hlt]


/-- Standard basis vector `e_k` of `F^q`. -/
def eb (k : Fin q) : Fin q → F := fun i => if i = k then (1 : F) else 0

@[simp] lemma eb_apply_same (k : Fin q) : eb (F := F) (q := q) k k = 1 := by
  change (if k = k then (1 : F) else 0) = 1
  rw [if_pos rfl]

lemma eb_apply_ne {k i : Fin q} (h : i ≠ k) : eb (F := F) (q := q) k i = 0 := by
  simp only [eb, if_neg h]

/-- The subspace of vectors supported in coordinates `0, ..., j`. -/
def Fj (j : ℕ) : Submodule F (Fin q → F) where
  carrier := {v | ∀ k : Fin q, j < k.val → v k = 0}
  zero_mem' := by intro k _; rfl
  add_mem' := by
    intro a b ha hb k hk
    simp only [Pi.add_apply, ha k hk, hb k hk, add_zero]
  smul_mem' := by
    intro c a ha k hk
    simp only [Pi.smul_apply, ha k hk, smul_zero]

lemma mem_Fj_iff (j : ℕ) (v : Fin q → F) :
    v ∈ Fj (F := F) (q := q) j ↔ ∀ k : Fin q, j < k.val → v k = 0 := Iff.rfl

lemma mono_Fj {j j' : ℕ} (h : j ≤ j') : Fj (F := F) (q := q) j ≤ Fj j' := by
  intro v hv k hk
  exact hv k (lt_of_le_of_lt h hk)

lemma smul_eb_expr (v : Fin q → F) :
    (∑ k : Fin q, v k • eb (F := F) (q := q) k) = v := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [eb_apply_same i, _root_.mul_one]
  · intro k _ hk
    have hki : i ≠ k := Ne.symm hk
    rw [eb_apply_ne hki, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

lemma eb_mem_Fj_iff (j : ℕ) (k : Fin q) :
    eb (F := F) (q := q) k ∈ Fj j ↔ k.val ≤ j := by
  constructor
  · intro h
    by_contra hk
    have hgt : j < k.val := Nat.lt_of_not_le hk
    have := h k hgt
    simp only [eb_apply_same] at this
    exact one_ne_zero this
  · intro hk i hi
    have hne : i ≠ k := by
      intro h; rw [h] at hi; exact Nat.not_lt_of_le hk hi
    exact eb_apply_ne hne

/-- The induction invariant for the flag projection construction. -/
def Good (W : Submodule F (Fin q → F)) (j : ℕ)
    (E : (Fin q → F) →ₗ[F] (Fin q → F)) : Prop :=
  (∀ k : Fin q, j < k.val → E (eb k) = 0) ∧
  (∀ v, E v ∈ Fj j) ∧
  (∀ v ∈ W, v ∈ Fj j → E v = v) ∧
  (∀ v, E v ∈ W) ∧
  (∀ k : Fin q, E (eb k) ∈ Fj k.val)

lemma Good.idem {W : Submodule F (Fin q → F)} {j : ℕ}
    {E : (Fin q → F) →ₗ[F] (Fin q → F)} (hE : Good W j E) (v : Fin q → F) :
    E (E v) = E v :=
  hE.2.2.1 (E v) (hE.2.2.2.1 v) (hE.2.1 v)

lemma eq_smul_eb_zero_of_mem_Fj_zero (v : Fin q → F)
    (hv : v ∈ Fj (F := F) (q := q) 0)
    (z0 : Fin q) (hz0 : z0.val = 0) :
    v = v z0 • eb (F := F) (q := q) z0 := by
  ext i
  by_cases hi : i = z0
  · subst i
    change v z0 = v z0 * eb z0 z0
    rw [eb_apply_same, _root_.mul_one]
  · have hval : 0 < i.val := by
      have : i.val ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        rw [h0]
        exact hz0.symm
      exact Nat.pos_of_ne_zero this
    have hvzero := hv i hval
    have heb : eb (F := F) (q := q) z0 i = 0 := eb_apply_ne hi
    rw [Pi.smul_apply, heb, smul_eq_mul, mul_zero, hvzero]

lemma exists_good_zero (W : Submodule F (Fin q → F)) :
    ∃ E : (Fin q → F) →ₗ[F] (Fin q → F), Good W 0 E := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let z0 : Fin q := ⟨0, hqpos⟩
  have hz0 : z0.val = 0 := rfl
  by_cases hmem : eb (F := F) (q := q) z0 ∈ W
  · let E : (Fin q → F) →ₗ[F] (Fin q → F) :=
      (LinearMap.proj (R := F) (φ := fun _ : Fin q => F) z0).smulRight (eb z0)
    refine ⟨E, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hne : k ≠ z0 := by
        intro hkz; rw [hkz] at hk; exact Nat.lt_asymm hk hk
      have hkz : eb (F := F) (q := q) k z0 = 0 := eb_apply_ne (Ne.symm hne)
      simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply, hkz, zero_smul]
    · intro v k hk
      have hkne : k ≠ z0 := by
        intro hkz; rw [hkz] at hk; exact Nat.not_lt_zero 0 hk
      simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.smul_apply, eb_apply_ne hkne, smul_zero, smul_eq_mul, mul_zero]
    · intro v hvW hvFj
      have hv := eq_smul_eb_zero_of_mem_Fj_zero v hvFj z0 hz0
      rw [hv]
      simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.smul_apply, eb_apply_same, smul_eq_mul, _root_.mul_one]
    · intro v
      simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply]
      exact Submodule.smul_mem W (v z0) hmem
    · intro k
      by_cases hk : k = z0
      · subst k
        have hEz : E (eb (F := F) (q := q) z0) = eb z0 := by
          simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply,
            eb_apply_same, one_smul]
        rw [hEz, eb_mem_Fj_iff]
      · have hkz : eb (F := F) (q := q) k z0 = 0 := eb_apply_ne (Ne.symm hk)
        have hEk : E (eb (F := F) (q := q) k) = 0 := by
          simp only [E, LinearMap.smulRight_apply, LinearMap.proj_apply, hkz, zero_smul]
        rw [hEk]
        exact Submodule.zero_mem _
  · refine ⟨0, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k _; exact rfl
    · intro v; exact Submodule.zero_mem _
    · intro v hvW hvFj
      have hv := eq_smul_eb_zero_of_mem_Fj_zero v hvFj z0 hz0
      have hzero : v z0 = 0 := by
        by_contra hne
        let a := v z0
        have hv_a : v = a • eb (F := F) (q := q) z0 := hv
        have hmem' : eb (F := F) (q := q) z0 ∈ W := by
          have hsmul : a⁻¹ • v ∈ W := Submodule.smul_mem W a⁻¹ hvW
          have heq : a⁻¹ • v = eb (F := F) (q := q) z0 := by
            rw [hv_a, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [← heq]
          exact hsmul
        exact hmem hmem'
      rw [hv, hzero]
      simp only [zero_smul, map_zero]
    · intro v; exact Submodule.zero_mem _
    · intro k; exact Submodule.zero_mem _

lemma exists_good_succ (W : Submodule F (Fin q → F)) (j : ℕ)
    (E : (Fin q → F) →ₗ[F] (Fin q → F)) (hE : Good W j E)
    (hj : j + 1 < q) :
    ∃ E' : (Fin q → F) →ₗ[F] (Fin q → F), Good W (j + 1) E' := by
  classical
  by_cases hsame : ∀ v, v ∈ W → v ∈ Fj (F := F) (q := q) (j + 1) → v ∈ Fj j
  · refine ⟨E, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact hE.1 k (lt_trans (Nat.lt_succ_self j) hk)
    · intro v
      exact mono_Fj (Nat.le_succ j) (hE.2.1 v)
    · intro v hvW hvFj
      exact hE.2.2.1 v hvW (hsame v hvW hvFj)
    · intro v
      exact hE.2.2.2.1 v
    · intro k
      exact hE.2.2.2.2 k
  · push_neg at hsame
    obtain ⟨v, hvW, hvFj1, hvnotFj⟩ := hsame
    rw [mem_Fj_iff] at hvnotFj
    push_neg at hvnotFj
    obtain ⟨k, hjk, hvk⟩ := hvnotFj
    have hkval : k.val = j + 1 := by
      by_contra hne
      have hk_le : k.val ≤ j + 1 := by
        by_contra hle
        have hgt : j + 1 < k.val := Nat.lt_of_not_le hle
        exact hvk (hvFj1 k hgt)
      have hlt : k.val < j + 1 := lt_of_le_of_ne hk_le hne
      have hle : k.val ≤ j := Nat.lt_succ_iff.mp hlt
      exact Nat.not_lt_of_le hle hjk
    let j1 : Fin q := ⟨j + 1, hj⟩
    have hkj1 : k = j1 := by
      apply Fin.ext
      exact hkval
    have hvj1 : v j1 ≠ 0 := by
      rw [← hkj1]
      exact hvk
    let w : Fin q → F := (v j1)⁻¹ • v
    have hwW : w ∈ W := Submodule.smul_mem W (v j1)⁻¹ hvW
    have hwFj1 : w ∈ Fj (F := F) (q := q) (j + 1) :=
      Submodule.smul_mem _ (v j1)⁻¹ hvFj1
    have hwj1 : w j1 = 1 := by
      simp only [w, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hvj1
    let c : Fin q → F := w - eb (F := F) (q := q) j1
    have hcFj : c ∈ Fj (F := F) (q := q) j := by
      intro kk hkk
      by_cases hkk1 : kk = j1
      · subst kk
        simp only [c, Pi.sub_apply, hwj1, eb_apply_same, sub_self]
      · have hgt : j + 1 < kk.val := by
          have hle : j + 1 ≤ kk.val := Nat.succ_le_of_lt hkk
          exact lt_of_le_of_ne hle (by intro heq; apply hkk1; exact Fin.ext heq.symm)
        have hwzero := hwFj1 kk hgt
        have hebzero : eb (F := F) (q := q) j1 kk = 0 :=
          eb_apply_ne hkk1
        simp only [c, Pi.sub_apply, hwzero, hebzero, sub_zero]
    let Ec : Fin q → F := E c
    have hEcW : Ec ∈ W := hE.2.2.2.1 c
    have hEcFj : Ec ∈ Fj j := hE.2.1 c
    let u : Fin q → F := w - Ec
    have huW : u ∈ W := Submodule.sub_mem W hwW hEcW
    have huFj : u ∈ Fj (F := F) (q := q) (j + 1) :=
      Submodule.sub_mem _ hwFj1 (mono_Fj (Nat.le_succ j) hEcFj)
    have huj1 : u j1 = 1 := by
      have hzero : Ec j1 = 0 := hEcFj j1 (Nat.lt_succ_self j)
      simp only [u, Pi.sub_apply, hwj1, hzero, sub_zero]
    let E' : (Fin q → F) →ₗ[F] (Fin q → F) :=
      E + (LinearMap.proj (R := F) (φ := fun _ : Fin q => F) j1).smulRight u
    refine ⟨E', ?_⟩
    have hE'_apply : ∀ x : Fin q → F, E' x = E x + x j1 • u := by
      intro x
      simp only [E', LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hkj1 : k ≠ j1 := by
        intro hke; rw [hke] at hk; exact Nat.lt_asymm hk hk
      have hEk : E (eb k) = 0 := hE.1 k (Nat.lt_of_succ_lt hk)
      have hxk : eb (F := F) (q := q) k j1 = 0 := eb_apply_ne (Ne.symm hkj1)
      rw [hE'_apply, hEk, hxk, zero_smul, add_zero]
    · intro x
      rw [hE'_apply]
      exact Submodule.add_mem _ (mono_Fj (Nat.le_succ j) (hE.2.1 x))
        (Submodule.smul_mem _ (x j1) huFj)
    · intro x hxW hxFj1
      -- decompose x = x0 + x j1 * w with x0 in W ∩ Fj j
      let x0 : Fin q → F := x - x j1 • w
      have hx0W : x0 ∈ W := Submodule.sub_mem W hxW (Submodule.smul_mem W (x j1) hwW)
      have hx0Fj : x0 ∈ Fj (F := F) (q := q) j := by
        intro kk hkk
        by_cases hkk1 : kk = j1
        · subst kk
          simp only [x0, Pi.sub_apply, Pi.smul_apply, hwj1, smul_eq_mul, _root_.mul_one, sub_self]
        · have hgt : j + 1 < kk.val := by
            have hle : j + 1 ≤ kk.val := Nat.succ_le_of_lt hkk
            exact lt_of_le_of_ne hle (by intro heq; apply hkk1; exact Fin.ext heq.symm)
          have hxzero := hxFj1 kk hgt
          have hwzero := hwFj1 kk hgt
          simp only [x0, Pi.sub_apply, Pi.smul_apply, hxzero, hwzero,
            smul_eq_mul, mul_zero, sub_zero]
      have hEx0 : E x0 = x0 := hE.2.2.1 x0 hx0W hx0Fj
      have hEw : E w = Ec := by
        have hw_eq : w = eb (F := F) (q := q) j1 + c := by
          simp only [c]
          abel
        rw [hw_eq, map_add]
        have hEb1 : E (eb (F := F) (q := q) j1) = 0 := hE.1 j1 (Nat.lt_succ_self j)
        rw [hEb1, zero_add]
      have hEx : E x = x0 + x j1 • Ec := by
        have hx_eq : x = x0 + x j1 • w := by
          simp only [x0]
          abel
        have hdiff : x - x0 = x j1 • w := by
          simp only [x0]
          abel
        have h1 : E x - E x0 = x j1 • Ec := by
          rw [← map_sub, hdiff, map_smul, hEw]
        have h2 := congrArg (fun z => z + E x0) h1
        rw [sub_add_cancel, hEx0] at h2
        simpa only [add_comm] using h2
      rw [hE'_apply, hEx]
      have hsum : x0 + x j1 • Ec + x j1 • u = x0 + x j1 • w := by
        rw [add_assoc, ← smul_add]
        have hu_eq : Ec + u = w := by
          simp only [u]
          abel
        rw [hu_eq]
      rw [hsum]
      simp only [x0, sub_add_cancel]
    · intro x
      rw [hE'_apply]
      exact Submodule.add_mem W (hE.2.2.2.1 x) (Submodule.smul_mem W (x j1) huW)
    · intro k
      rw [hE'_apply]
      by_cases hk : k = j1
      · subst k
        have hEk : E (eb (F := F) (q := q) j1) = 0 := hE.1 j1 (Nat.lt_succ_self j)
        have hx : eb (F := F) (q := q) j1 j1 = 1 := eb_apply_same j1
        rw [hEk, hx, one_smul, zero_add]
        exact huFj
      · have hkj1 : k ≠ j1 := hk
        have hxk : eb (F := F) (q := q) k j1 = 0 := eb_apply_ne (Ne.symm hkj1)
        rw [hxk, zero_smul, add_zero]
        exact hE.2.2.2.2 k


lemma exists_good_all (W : Submodule F (Fin q → F)) :
    ∀ n : ℕ, n < q → ∃ E : (Fin q → F) →ₗ[F] (Fin q → F), Good W n E := by
  intro n
  induction n with
  | zero =>
      intro _
      exact exists_good_zero W
  | succ n ih =>
      intro hn
      obtain ⟨E, hE⟩ := ih (Nat.lt_of_succ_lt hn)
      exact exists_good_succ W n E hE hn

/-- Lemma 2.3: for every subspace `W` of `F^q` there is a flag-preserving
(hence upper-triangular) idempotent projecting onto `W`. -/
lemma exists_upper_projection (W : Submodule F (Fin q → F)) :
    ∃ E : (Fin q → F) →ₗ[F] (Fin q → F),
      (∀ i j : Fin q, j.val < i.val → E (eb j) i = 0) ∧
      E.comp E = E ∧
      (∀ v, E v ∈ W) ∧
      (∀ v ∈ W, E v = v) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hlt : q - 1 < q := Nat.sub_one_lt (NeZero.ne q)
  obtain ⟨E, hE⟩ := exists_good_all W (q - 1) hlt
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro i j hji
    exact hE.2.2.2.2 j i hji
  · apply LinearMap.ext
    intro v
    exact hE.idem v
  · intro v
    exact hE.2.2.2.1 v
  · intro v hvW
    apply hE.2.2.1 v hvW
    intro k hk
    have hkq : k.val < q := k.isLt
    have h1le : 1 ≤ q := hqpos
    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel h1le
    have hle : q ≤ k.val :=
      le_of_eq_of_le hqeq.symm (Nat.succ_le_of_lt hk)
    exact absurd hkq (Nat.not_lt_of_le hle)

/-! ## Matrices of linear endomorphisms of `F^q` -/

/-- The matrix of an endomorphism `E` of `F^q` in the standard basis. -/
def matOfLin (E : (Fin q → F) →ₗ[F] (Fin q → F)) : Matrix (Fin q) (Fin q) F :=
  fun i j => E (eb (F := F) (q := q) j) i

lemma matOfLin_zero : matOfLin (F := F) (q := q) (0 : (Fin q → F) →ₗ[F] (Fin q → F)) = 0 := by
  ext i j
  rfl

lemma matOfLin_add (E E' : (Fin q → F) →ₗ[F] (Fin q → F)) :
    matOfLin (E + E') = matOfLin E + matOfLin E' := by
  ext i j
  rfl

/-- Matrix of a composition is the product of the matrices. -/
lemma matOfLin_comp (E E' : (Fin q → F) →ₗ[F] (Fin q → F)) :
    matOfLin (E.comp E') = matOfLin E * matOfLin E' := by
  ext i j
  rw [Matrix.mul_apply]
  have hexp : E' (eb (F := F) (q := q) j) =
      ∑ k : Fin q, (E' (eb j) k) • eb k :=
    (smul_eb_expr (E' (eb j))).symm
  have hval : (E (E' (eb j))) i = ∑ k : Fin q, (matOfLin E i k) * (matOfLin E' k j) := by
    rw [hexp, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matOfLin]
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact hval

lemma matOfLin_mulVecLin (M : Matrix (Fin q) (Fin q) F) :
    matOfLin (F := F) (q := q) (Matrix.mulVecLin M) = M := by
  ext i j
  simp only [matOfLin, Matrix.mulVecLin_apply]
  rw [show M.mulVec (eb (F := F) (q := q) j) i =
      ∑ k : Fin q, M i k * eb (F := F) (q := q) j k from rfl]
  rw [Finset.sum_eq_single j]
  · rw [eb_apply_same, _root_.mul_one]
  · intro k _ hkj
    rw [eb_apply_ne hkj, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot


/-! ## Theorem `thm:phi-vanishes` -/

/-- Theorem `thm:phi-vanishes`: `Phi_q(x,y) = 0` whenever `x*y = y*x = 0`. -/
theorem thm_phi_vanishes (hq : 2 ≤ q) (x y : Bq F q)
    (hxy : x * y = 0) (hyx : y * x = 0) :
    phiBilin (F := F) (q := q) x y = 0 := by
  classical
  obtain ⟨hAB, hN⟩ := (mul_eq_zero_iff_mats x y).mp hxy
  have hBA : matA y * matA x = 0 := ((mul_eq_zero_iff_mats y x).mp hyx).1
  let W : Submodule F (Fin q → F) := LinearMap.range (Matrix.mulVecLin (matA x))
  obtain ⟨E, hEupper, hEidem, hErange, hEfix⟩ := exists_upper_projection W
  let S : Matrix (Fin q) (Fin q) F := matOfLin E
  have hSupper : ∀ i j : Fin q, j.val < i.val → S i j = 0 := by
    intro i j hji
    exact hEupper i j hji
  have hS_A : S * matA x = matA x := by
    have hcomp : E.comp (Matrix.mulVecLin (matA x)) = Matrix.mulVecLin (matA x) := by
      apply LinearMap.ext
      intro v
      apply hEfix
      exact ⟨v, rfl⟩
    have hmat := congrArg matOfLin hcomp
    rw [matOfLin_comp, matOfLin_mulVecLin] at hmat
    simpa [S] using hmat
  have hB_S : matA y * S = 0 := by
    have hcomp : (Matrix.mulVecLin (matA y)).comp E = 0 := by
      apply LinearMap.ext
      intro v
      rcases hErange v with ⟨w, hw⟩
      change (Matrix.mulVecLin (matA y)) (E v) = 0
      rw [← hw]
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hBA,
        Matrix.zero_mulVec]
    have hmat := congrArg matOfLin hcomp
    rw [matOfLin_comp, matOfLin_zero, matOfLin_mulVecLin] at hmat
    simpa [S] using hmat
  have htrace_zero :
      Matrix.trace (S * (matA x * matC y + matC x * matA y)) = 0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i.val ≤ j.val
    · rw [hN j i hij, mul_zero]
    · have hji : j.val < i.val := Nat.lt_of_not_le hij
      rw [hSupper i j hji, zero_mul]
  have htrace_eq :
      Matrix.trace (S * (matA x * matC y + matC x * matA y)) =
        Matrix.trace (matA x * matC y) := by
    have h1 : Matrix.trace (S * (matA x * matC y)) = Matrix.trace (matA x * matC y) := by
      rw [← Matrix.mul_assoc, hS_A]
    have h2 : Matrix.trace (S * (matC x * matA y)) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (S * matC x) (matA y),
        ← Matrix.mul_assoc, hB_S, Matrix.zero_mul, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero]
  calc
    phiBilin (F := F) (q := q) x y = Matrix.trace (matA x * matC y) :=
      phiBilin_eq_trace x y
    _ = Matrix.trace (S * (matA x * matC y + matC x * matA y)) := htrace_eq.symm
    _ = 0 := htrace_zero

/-- `Phi_q` vanishes on the two-sided zero-product tensor span `W_0(B_q)`. -/
theorem phiLin_eq_zero_of_mem_Z2TwoSided (hq : 2 ≤ q)
    {z : Bq F q ⊗[F] Bq F q}
    (hz : z ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q)) :
    phiLin (F := F) (q := q) z = 0 := by
  rw [Zpd.Z2TwoSided] at hz
  refine Submodule.span_induction ?mem ?zero ?add ?smul hz
  · rintro t ⟨x, y, hxy, hyx, rfl⟩
    rw [phiLin_tmul]
    exact thm_phi_vanishes hq x y hxy hyx
  · exact map_zero _
  · intro u v hu hv ihu ihv
    rw [map_add, ihu, ihv, add_zero]
  · intro c u hu ihu
    rw [map_smul, ihu, smul_zero]


/-! ## The witness tensor `t_q` and Proposition `prop:witness` -/

lemma p_mul_p_of {i j : Fin q} {r s : ℕ}
    (hj : j = shift i r) (hrs : r + s ≤ q) :
    (p i r : Bq F q) * p j s = p i (r + s) := by
  rw [mul_eq, mul_p, if_pos ⟨hj, hrs⟩]

lemma p_mul_p_zero_q (i : Fin q) : (p i 0 : Bq F q) * p i q = p i q := by
  rw [p_mul_p_of (by rw [shift_zero]) (by rw [Nat.zero_add])]
  rw [Nat.zero_add]

lemma p_mul_p_q_zero (i : Fin q) : (p i q : Bq F q) * p i 0 = p i q := by
  rw [p_mul_p_of (by rw [shift_q]) (by rw [Nat.add_zero])]
  rw [Nat.add_zero]

lemma p_mul_p_one (hq1 : 1 ≤ q) (i : Fin q) :
    (p i 1 : Bq F q) * p (shift i 1) (q - 1) = p i q := by
  rw [p_mul_p_of (by rfl) (by rw [Nat.add_sub_cancel' hq1])]
  congr 1
  exact Nat.add_sub_cancel' hq1

lemma p_qminus_one_mul_p_one (hq1 : 1 ≤ q) (i : Fin q) :
    (p (shift i 1) (q - 1) : Bq F q) * p i 1 = p (shift i 1) q := by
  rw [p_mul_p_of ?_ (by rw [Nat.sub_add_cancel hq1])]
  · congr 1
    exact Nat.sub_add_cancel hq1
  · rw [shift_add, show 1 + (q - 1) = q from Nat.add_sub_cancel' hq1, shift_q]

lemma sum_shift_one_eq {M : Type*} [AddCommMonoid M] (hq1 : 1 ≤ q) (f : Fin q → M) :
    (∑ i : Fin q, f (shift i 1)) = ∑ i : Fin q, f i := by
  refine Finset.sum_nbij' (fun i => shift i 1) (fun i => shift i (q - 1)) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i _; exact Finset.mem_univ _
  · intro i _
    rw [shift_add, show 1 + (q - 1) = q from Nat.add_sub_cancel' hq1, shift_q]
  · intro i _
    rw [shift_add, show (q - 1) + 1 = q from Nat.sub_add_cancel hq1, shift_q]
  · intro i _; rfl

/-- The witness tensor `t_q` of formula (5.1). -/
noncomputable def tq : Bq F q ⊗[F] Bq F q :=
  (∑ i : Fin q, p i 0 ⊗ₜ[F] p i q) -
    (∑ i : Fin q, p i 1 ⊗ₜ[F] p (shift i 1) (q - 1))

lemma twoSidedMulMap_tq (hq : 2 ≤ q) :
    Zpd.twoSidedMulMap (K := F) (A := Bq F q) (tq (F := F) (q := q)) = 0 := by
  have hq1 : 1 ≤ q := by linarith
  have hT : Zpd.twoSidedMulMap (K := F) (A := Bq F q) (tq (F := F) (q := q)) =
      (∑ i : Fin q, ((p i q : Bq F q), p i q)) -
        (∑ i : Fin q, ((p i q : Bq F q), p (shift i 1) q)) := by
    simp only [tq, map_sub, map_sum, Zpd.twoSidedMulMap_tmul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [p_mul_p_zero_q, p_mul_p_q_zero]
    · apply Finset.sum_congr rfl
      intro i _
      rw [p_mul_p_one hq1, p_qminus_one_mul_p_one hq1]
  rw [hT]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.fst_sum, Prod.fst_zero]
    exact sub_self _
  · simp only [Prod.snd_sub, Prod.snd_sum, Prod.snd_zero]
    rw [← sum_shift_one_eq (q := q) hq1 (fun i => p i q)]
    exact sub_self _

/-- The last index `q - 1` of `Fin q`. -/
def lastFin : Fin q := ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩

@[simp] lemma lastFin_val : (lastFin (q := q)).val = q - 1 := rfl

lemma pred_succ_lt_iff_ne_last (hq1 : 1 ≤ q) (i : Fin q) :
    i.val + 1 < q ↔ i ≠ lastFin (q := q) := by
  have hqsub : (q - 1) + 1 = q := Nat.sub_add_cancel hq1
  constructor
  · intro h hlast
    subst hlast
    rw [lastFin_val] at h
    rw [hqsub] at h
    exact Nat.lt_irrefl q h
  · intro hne
    have hle : i.val ≤ q - 1 := by
      have : i.val < (q - 1) + 1 := by
        rw [hqsub]
        exact i.isLt
      exact Nat.le_of_lt_succ this
    have hneq : i.val ≠ q - 1 := by
      intro hv
      apply hne
      apply Fin.ext
      rw [hv]
      rfl
    have hlt : i.val < q - 1 := lt_of_le_of_ne hle hneq
    have hlt' : i.val + 1 < (q - 1) + 1 := Nat.succ_lt_succ hlt
    rw [hqsub] at hlt'
    exact hlt'

lemma sum_pred_succ_lt (hq1 : 1 ≤ q) :
    (∑ i : Fin q, if i.val + 1 < q then (1 : F) else 0) = ((q - 1 : ℕ) : F) := by
  classical
  let last : Fin q := lastFin (q := q)
  have hfilter : Finset.univ.filter (fun i : Fin q => i.val + 1 < q) =
      Finset.univ.erase last := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have hlast : last = lastFin (q := q) := rfl
    rw [hlast]
    simpa using pred_succ_lt_iff_ne_last hq1 i
  have hsum_eq : (∑ i : Fin q, if i.val + 1 < q then (1 : F) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val + 1 < q), (1 : F) := by
    rw [Finset.sum_filter]
  rw [hsum_eq, hfilter, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, _root_.mul_one]

lemma phiLin_tq (hq : 2 ≤ q) :
    phiLin (F := F) (q := q) (tq (F := F) (q := q)) = 1 := by
  have hq1 : 1 ≤ q := by linarith
  rw [tq, map_sub, map_sum, map_sum]
  simp only [phiLin_tmul]
  have hsum1 : (∑ i : Fin q, phiBilin (F := F) (q := q) (p i 0) (p i q)) = (q : F) := by
    have hterm : ∀ i : Fin q, phiBilin (F := F) (q := q) (p i 0) (p i q) = 1 := by
      intro i
      have h := phiBilin_p (F := F) (q := q) i i
        (⟨0, Nat.zero_lt_succ q⟩ : Fin (q+1)) (⟨q, Nat.lt_succ_self q⟩ : Fin (q+1))
      rw [h]
      have hcond : i.val + (0 : ℕ) < q ∧ i = shift i 0 ∧ q = q - 0 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_zero]
          exact i.isLt
        · rw [shift_zero]
        · rw [Nat.sub_zero]
      rw [if_pos hcond]
    simp only [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, _root_.mul_one, Finset.card_univ, Fintype.card_fin]
  have hsum2 : (∑ i : Fin q, phiBilin (F := F) (q := q) (p i 1)
      (p (shift i 1) (q - 1))) = ((q - 1 : ℕ) : F) := by
    have hterm : ∀ i : Fin q, phiBilin (F := F) (q := q) (p i 1)
        (p (shift i 1) (q - 1)) = if i.val + 1 < q then (1 : F) else 0 := by
      intro i
      have h := phiBilin_p (F := F) (q := q) i (shift i 1)
        (⟨1, by linarith⟩ : Fin (q+1)) (⟨q - 1, Nat.lt_succ_of_lt (Nat.sub_one_lt (NeZero.ne q))⟩ : Fin (q+1))
      rw [h]
      by_cases hi : i.val + 1 < q
      · rw [if_pos hi]
        have hcond : i.val + (1 : ℕ) < q ∧ shift i 1 = shift i 1 ∧ q - 1 = q - 1 :=
          ⟨hi, rfl, rfl⟩
        rw [if_pos hcond]
      · rw [if_neg hi, if_neg]
        intro hc
        exact hi hc.1
    simp only [hterm]
    exact sum_pred_succ_lt hq1
  rw [hsum1, hsum2]
  have hqeq : ((q : ℕ) : F) = ((q - 1 : ℕ) : F) + 1 := by
    have hcast := congrArg (fun n : ℕ => (n : F)) (Nat.sub_add_cancel hq1).symm
    rw [Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  rw [hqeq]
  ring

/-- Proposition `prop:witness`: `T_{B_q}(t_q) = 0` and `Phi_q(t_q) = 1`. -/
theorem prop_witness (hq : 2 ≤ q) :
    Zpd.twoSidedMulMap (K := F) (A := Bq F q) (tq (F := F) (q := q)) = 0 ∧
      phiLin (F := F) (q := q) (tq (F := F) (q := q)) = 1 :=
  ⟨twoSidedMulMap_tq hq, phiLin_tq hq⟩

/-- Corollary `cor:bq-not-2zpd`: `B_q` is zpd but not two-sided zpd. -/
theorem cor_bq_not_twoSidedZPD (hq : 2 ≤ q) :
    Zpd.IsZPDAlgebra (K := F) (A := Bq F q) ∧
      ¬ Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Bq F q) := by
  refine ⟨TruncatedCycle.thm_bq_zpd (F := F) (q := q) hq, ?_⟩
  intro h2
  have hker : Zpd.Z2TwoSided (K := F) (A := Bq F q) =
      LinearMap.ker (Zpd.twoSidedMulMap (K := F) (A := Bq F q)) :=
    (TruncatedCycle.lem_tensor_criterion (K := F) (A := Bq F q)).mp h2
  have htq : tq (F := F) (q := q) ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q) := by
    rw [hker]
    exact twoSidedMulMap_tq hq
  have hzero := phiLin_eq_zero_of_mem_Z2TwoSided (F := F) (q := q) hq htq
  rw [phiLin_tq hq] at hzero
  exact one_ne_zero hzero


/-! ## Proposition `prop:multiplication` -/

/-- Proposition `prop:multiplication`: the multiplication map is onto and
`dim ker m = dim W_left = n^2 - n` with `n = q(q+1)`. -/
theorem prop_multiplication (hq : 2 ≤ q) :
    LinearMap.range (Zpd.mulMap (K := F) (A := Bq F q)) = ⊤ ∧
      Module.finrank F (LinearMap.ker (Zpd.mulMap (K := F) (A := Bq F q))) =
        (q * (q + 1)) ^ 2 - q * (q + 1) ∧
      Module.finrank F (Zpd.Z2Algebra (K := F) (A := Bq F q)) =
        (q * (q + 1)) ^ 2 - q * (q + 1) := by
  classical
  have hsurj : Function.Surjective (Zpd.mulMap (K := F) (A := Bq F q)) := by
    intro x
    refine ⟨(1 : Bq F q) ⊗ₜ[F] x, ?_⟩
    rw [Zpd.mulMap_tmul]
    show mul (1 : Bq F q) x = x
    exact Bq.one_mul x
  have hrange : LinearMap.range (Zpd.mulMap (K := F) (A := Bq F q)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hker : Module.finrank F (LinearMap.ker (Zpd.mulMap (K := F) (A := Bq F q))) =
      (q * (q + 1)) ^ 2 - q * (q + 1) := by
    have hradd := LinearMap.finrank_range_add_finrank_ker
      (Zpd.mulMap (K := F) (A := Bq F q))
    rw [hrange, finrank_top, Bq.finrank_eq] at hradd
    have hdom : Module.finrank F (Bq F q ⊗[F] Bq F q) =
        (q * (q + 1)) ^ 2 := by
      rw [Module.finrank_tensorProduct, Bq.finrank_eq, sq]
    rw [hdom] at hradd
    rw [← hradd, Nat.add_sub_cancel_left]
  have hzeq : LinearMap.ker (Zpd.mulMap (K := F) (A := Bq F q)) =
      Zpd.Z2Algebra (K := F) (A := Bq F q) :=
    (TruncatedCycle.prop_recall_zpd_tensor (K := F) (A := Bq F q)).mp
      (TruncatedCycle.thm_bq_zpd (F := F) (q := q) hq)
  have hW : Module.finrank F (Zpd.Z2Algebra (K := F) (A := Bq F q)) =
      (q * (q + 1)) ^ 2 - q * (q + 1) := by
    rw [← hzeq]
    exact hker
  exact ⟨hrange, hker, hW⟩


/-! ## Proposition `prop:w0-bound` -/

/-- Proposition `prop:w0-bound`: `dim W_0(B_q) ≤ dim ker T_{B_q} - 1`. -/
theorem prop_w0_bound (hq : 2 ≤ q) :
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := Bq F q)) ≤
      Module.finrank F (LinearMap.ker (Zpd.twoSidedMulMap (K := F) (A := Bq F q))) - 1 := by
  classical
  let T := Zpd.twoSidedMulMap (K := F) (A := Bq F q)
  let Ksub := LinearMap.ker T
  let phiK : Ksub →ₗ[F] F := (phiLin (F := F) (q := q)).comp Ksub.subtype
  have htqK : tq (F := F) (q := q) ∈ Ksub := twoSidedMulMap_tq hq
  have hphi_tq : phiK ⟨tq (F := F) (q := q), htqK⟩ = 1 := phiLin_tq hq
  have hsurj : Function.Surjective phiK := by
    intro c
    refine ⟨c • (⟨tq (F := F) (q := q), htqK⟩ : Ksub), ?_⟩
    simp only [phiK, LinearMap.comp_apply, Submodule.coe_subtype, map_smul,
      hphi_tq, smul_eq_mul, _root_.mul_one]
  have hrange : LinearMap.range phiK = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfin : Module.finrank F Ksub =
      1 + Module.finrank F (LinearMap.ker phiK) := by
    have hradd := LinearMap.finrank_range_add_finrank_ker phiK
    rw [hrange, finrank_top, Module.finrank_self] at hradd
    exact hradd.symm
  have hker_fin : Module.finrank F (LinearMap.ker phiK) =
      Module.finrank F Ksub - 1 := by
    rw [hfin, Nat.add_sub_cancel_left]
  let Zsub := Zpd.Z2TwoSided (K := F) (A := Bq F q)
  have hsub_le : Zsub ≤ Ksub :=
    Zpd.Z2TwoSided_le_ker_twoSidedMulMap (K := F) (A := Bq F q)
  let L : Zsub →ₗ[F] (LinearMap.ker phiK) :=
    { toFun := fun z =>
        ⟨⟨z.val, hsub_le z.property⟩, by
          have h0 : phiLin (F := F) (q := q) z.val = 0 :=
            phiLin_eq_zero_of_mem_Z2TwoSided hq z.property
          change phiLin (F := F) (q := q) z.val = 0
          exact h0⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  have hLinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun w : LinearMap.ker phiK => w.val.val) hxy
  have hfin_le : Module.finrank F Zsub ≤ Module.finrank F (LinearMap.ker phiK) :=
    LinearMap.finrank_le_finrank_of_injective hLinj
  calc
    Module.finrank F Zsub ≤ Module.finrank F (LinearMap.ker phiK) := hfin_le
    _ = Module.finrank F Ksub - 1 := hker_fin
    _ = Module.finrank F (LinearMap.ker T) - 1 := rfl


/-! ## The commutator quotient and the dual of `T_{B_q}` -/

/-- Degree `0` in `Fin (q+1)`. -/
def zeroDeg : Fin (q+1) := ⟨0, Nat.zero_lt_succ q⟩

/-- Degree `q` in `Fin (q+1)`. -/
def topDeg : Fin (q+1) := ⟨q, Nat.lt_succ_self q⟩

/-- Reflection `r ↦ q - r` of `Fin (q+1)`. -/
def revLen (r : Fin (q+1)) : Fin (q+1) :=
  ⟨q - r.val, Nat.lt_succ_of_le (Nat.sub_le q r.val)⟩

@[simp] lemma revLen_val (r : Fin (q+1)) : (revLen (q := q) r).val = q - r.val := rfl
@[simp] lemma revLen_revLen (r : Fin (q+1)) : revLen (revLen r) = r := by
  apply Fin.ext
  simp only [revLen_val]
  have hle : r.val ≤ q := Nat.le_of_lt_succ r.isLt
  exact Nat.sub_sub_self hle

lemma coeff_mul_zero (x y : Bq F q) (i : Fin q) :
    (x * y).coeff i zeroDeg =
      x.coeff i zeroDeg * y.coeff i zeroDeg := by
  rw [mul_eq, coeff_mul]
  rw [Finset.sum_eq_single zeroDeg]
  · rw [dif_pos (by simp only [zeroDeg]; exact Nat.zero_le _)]
    have hshift : shift i (zeroDeg : Fin (q+1)).val = i := by
      simp only [zeroDeg]
      exact shift_zero i
    have hidx : (⟨(zeroDeg : Fin (q+1)).val - zeroDeg.val, by
        rw [Nat.sub_self]
        exact Nat.zero_lt_succ q⟩ : Fin (q+1)) = zeroDeg := by
      apply Fin.ext
      simp only [zeroDeg]
    rw [hshift, hidx]
  · intro r _ hr
    have hrpos : 0 < r.val := by
      by_contra h0
      have hzero : r.val = 0 := by linarith
      exact hr (Fin.ext hzero)
    rw [dif_neg]
    show ¬ r.val ≤ (zeroDeg : Fin (q+1)).val
    simp only [zeroDeg]
    linarith
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma coeff_mul_top (x y : Bq F q) (i : Fin q) :
    (x * y).coeff i topDeg =
      ∑ r : Fin (q+1), x.coeff i r *
        y.coeff (shift i r.val) (revLen r) := by
  rw [mul_eq, coeff_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [dif_pos (by simp only [topDeg]; exact Nat.le_of_lt_succ r.isLt)]
  congr 2

lemma sum_top_mul_comm (x y : Bq F q) :
    (∑ i : Fin q, (x * y).coeff i topDeg) =
      ∑ i : Fin q, (y * x).coeff i topDeg := by
  classical
  simp only [coeff_mul_top]
  simp only [← Fintype.sum_prod_type']
  let phi : Fin q × Fin (q+1) → Fin q × Fin (q+1) :=
    fun p => (shift p.1 p.2.val, revLen p.2)
  have hphi : ∀ p : Fin q × Fin (q+1), phi (phi p) = p := by
    intro p
    rcases p with ⟨i, r⟩
    apply Prod.ext
    · show shift (shift i r.val) (revLen r).val = i
      rw [revLen_val, shift_add]
      have hsum : r.val + (q - r.val) = q := Nat.add_sub_cancel' (Nat.le_of_lt_succ r.isLt)
      rw [hsum, shift_q]
    · show revLen (revLen r) = r
      exact revLen_revLen r
  refine Finset.sum_nbij' phi phi ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro p _; exact Finset.mem_univ _
  · intro p _; exact hphi p
  · intro p _; exact hphi p
  · intro p _
    rcases p with ⟨i, r⟩
    change x.coeff i r * y.coeff (shift i r.val) (revLen r) =
      y.coeff (shift i r.val) (revLen r) *
        x.coeff (shift (shift i r.val) (revLen r).val) (revLen (revLen r))
    have hshift : shift (shift i r.val) (revLen r).val = i := by
      rw [revLen_val, shift_add]
      have hsum : r.val + (q - r.val) = q :=
        Nat.add_sub_cancel' (Nat.le_of_lt_succ r.isLt)
      rw [hsum, shift_q]
    rw [hshift, revLen_revLen, mul_comm]


/-- The commutator subspace of `B_q`. -/
def commSub : Submodule F (Bq F q) :=
  Submodule.span F (Set.range fun p : Bq F q × Bq F q => p.1 * p.2 - p.2 * p.1)

/-- The degree-zero part of the quotient map `B_q → B_q / [B_q, B_q]`. -/
noncomputable def abVec : Bq F q →ₗ[F] (Fin q → F) where
  toFun x := fun i => x.coeff i zeroDeg
  map_add' x y := by
    ext i
    exact coeff_add x y i zeroDeg
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, coeff_smul, smul_eq_mul]
    rfl

/-- The sum of the length-`q` coefficients. -/
noncomputable def abTop : Bq F q →ₗ[F] F where
  toFun x := ∑ i : Fin q, x.coeff i topDeg
  map_add' x y := by
    simp only [coeff_add]
    exact Finset.sum_add_distrib
  map_smul' c x := by
    simp only [coeff_smul]
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl

/-- The map `x ↦ (x_{i,0})_i × (Σ_i x_{i,q})` with codomain of dimension `q+1`. -/
noncomputable def abMap : Bq F q →ₗ[F] ((Fin q → F) × F) :=
  abVec.prod abTop

@[simp] lemma abVec_apply (x : Bq F q) (i : Fin q) :
    abVec (F := F) (q := q) x i = x.coeff i zeroDeg := rfl

@[simp] lemma abTop_apply (x : Bq F q) :
    abTop (F := F) (q := q) x = ∑ i : Fin q, x.coeff i topDeg := rfl

@[simp] lemma abMap_apply (x : Bq F q) :
    abMap (F := F) (q := q) x = (abVec x, abTop x) := rfl

lemma abMap_surjective : Function.Surjective (abMap (F := F) (q := q)) := by
  classical
  intro p
  rcases p with ⟨v, c⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let z0 : Fin q := ⟨0, hqpos⟩
  let x : Bq F q := (∑ i : Fin q, v i • e i) + c • p z0 q
  refine ⟨x, ?_⟩
  apply Prod.ext
  · ext j
    change x.coeff j zeroDeg = v j
    have h1 : x.coeff j zeroDeg =
        (∑ i : Fin q, (v i • e i).coeff j zeroDeg) +
          (c • p z0 q : Bq F q).coeff j zeroDeg := by
      simp only [x, coeff_add, coeff_sum]
    rw [h1]
    have hpq0 : (p z0 q : Bq F q).coeff j zeroDeg = 0 := by
      rw [coeff_p, if_neg]
      rintro ⟨-, hq⟩
      simp only [zeroDeg] at hq
      exact (Nat.ne_of_gt hqpos) hq.symm
    have hsmul0 : (c • p z0 q : Bq F q).coeff j zeroDeg = 0 := by
      rw [coeff_smul, hpq0, mul_zero]
    rw [hsmul0, add_zero]
    have hsum : (∑ i : Fin q, (v i • e i).coeff j zeroDeg) = v j := by
      rw [Finset.sum_eq_single j]
      · rw [coeff_smul, coeff_e]
        have hcond : j = j ∧ (zeroDeg : Fin (q+1)).val = 0 := by
          refine ⟨rfl, rfl⟩
        rw [if_pos hcond, _root_.mul_one]
      · intro i _ hij
        rw [coeff_smul, coeff_e]
        have hcond : ¬ (j = i ∧ (zeroDeg : Fin (q+1)).val = 0) := by
          intro h; exact hij h.1.symm
        rw [if_neg hcond, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hsum]
  · change abTop x = c
    have h1 : abTop x =
        (∑ i : Fin q, ((∑ k : Fin q, v k • e k) : Bq F q).coeff i topDeg) +
          ∑ i : Fin q, (c • p z0 q : Bq F q).coeff i topDeg := by
      simp only [x, abTop_apply, coeff_add, Finset.sum_add_distrib]
    rw [h1]
    have hEtop : ∀ i : Fin q, ((∑ k : Fin q, v k • e k) : Bq F q).coeff i topDeg = 0 := by
      intro i
      simp only [coeff_sum, coeff_smul, coeff_e]
      apply Finset.sum_eq_zero
      intro k _
      have hcond : ¬ (i = k ∧ (topDeg : Fin (q+1)).val = 0) := by
        intro h
        have hq0 : q = 0 := h.2
        exact (Nat.ne_of_gt hqpos) hq0
      rw [if_neg hcond, mul_zero]
    have hsumE : (∑ i : Fin q, ((∑ k : Fin q, v k • e k) : Bq F q).coeff i topDeg) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact hEtop i
    rw [hsumE, zero_add]
    have hsumP : (∑ i : Fin q, (c • p z0 q : Bq F q).coeff i topDeg) = c := by
      have hterm : ∀ i : Fin q, (c • p z0 q : Bq F q).coeff i topDeg =
          if i = z0 then c else 0 := by
        intro i
        rw [coeff_smul, coeff_p]
        by_cases hcond : i = z0 ∧ (topDeg : Fin (q+1)).val = q
        · rw [if_pos hcond, _root_.mul_one, if_pos hcond.1]
        · have hi : i ≠ z0 := fun h => hcond ⟨h, rfl⟩
          rw [if_neg hcond, mul_zero, if_neg hi]
      simp only [hterm]
      rw [Finset.sum_eq_single z0]
      · rw [if_pos rfl]
      · intro i _ hiz
        rw [if_neg hiz]
      · intro hnot; exact absurd (Finset.mem_univ z0) hnot
    rw [hsumP]


lemma abMap_comm_zero (a b : Bq F q) :
    abMap (F := F) (q := q) (a * b - b * a) = 0 := by
  apply Prod.ext
  · ext i
    change (a * b - b * a).coeff i zeroDeg = 0
    rw [coeff_sub, coeff_mul_zero, coeff_mul_zero]
    rw [mul_comm (b.coeff i zeroDeg) (a.coeff i zeroDeg), sub_self]
  · change abTop (a * b - b * a) = 0
    rw [abTop_apply]
    have hcoeff : ∀ i : Fin q,
        (a * b - b * a).coeff i topDeg =
          (a * b).coeff i topDeg - (b * a).coeff i topDeg := by
      intro i; exact coeff_sub (a * b) (b * a) i topDeg
    simp only [hcoeff]
    rw [Finset.sum_sub_distrib, sum_top_mul_comm a b, sub_self]

lemma commSub_le_ker_abMap :
    commSub (F := F) (q := q) ≤ LinearMap.ker (abMap (F := F) (q := q)) := by
  rw [commSub, Submodule.span_le]
  rintro z ⟨⟨a, b⟩, rfl⟩
  exact LinearMap.mem_ker.mpr (abMap_comm_zero a b)

lemma p_mem_commSub_of_lt (i : Fin q) {r : ℕ} (hr0 : 0 < r) (hrq : r < q) :
    p i r ∈ commSub (F := F) (q := q) := by
  have hcomm : p i 0 * p i r - p i r * p i 0 ∈ commSub (F := F) (q := q) :=
    Submodule.subset_span ⟨(p i 0, p i r), rfl⟩
  have hfirst : (p i 0 : Bq F q) * p i r = p i r := by
    rw [p_mul_p_of (by rw [shift_zero]) (by rw [Nat.zero_add]; exact le_of_lt hrq)]
    rw [Nat.zero_add]
  have hsecond : (p i r : Bq F q) * p i 0 = 0 := by
    exact TruncatedCycle.Bq.p_mul_zero_of_shift_ne i r 0
      (TruncatedCycle.Bq.shift_ne_self_of_pos_lt i hr0 hrq)
  rw [hfirst, hsecond, sub_zero] at hcomm
  exact hcomm

lemma p_q_sub_shift_mem_commSub (hq1 : 1 ≤ q) (i : Fin q) :
    (p i q : Bq F q) - p (shift i 1) q ∈ commSub (F := F) (q := q) := by
  have hcomm : (p i 1 : Bq F q) * p (shift i 1) (q - 1) -
      p (shift i 1) (q - 1) * p i 1 ∈ commSub (F := F) (q := q) :=
    Submodule.subset_span ⟨(p i 1, p (shift i 1) (q - 1)), rfl⟩
  rw [p_mul_p_one hq1, p_qminus_one_mul_p_one hq1] at hcomm
  exact hcomm

lemma p_q_sub_zero_mem_commSub (hq1 : 1 ≤ q) (i : Fin q) :
    (p i q : Bq F q) - p ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ q ∈
      commSub (F := F) (q := q) := by
  have hstep : ∀ j : Fin q, (p (shift j 1) q : Bq F q) - p j q ∈
      commSub (F := F) (q := q) := by
    intro j
    have := Submodule.neg_mem (commSub (F := F) (q := q))
      (p_q_sub_shift_mem_commSub (F := F) (q := q) hq1 j)
    simpa only [neg_sub] using this
  have hdiff : ∀ n (hn : n < q),
      (p (⟨n, hn⟩ : Fin q) q : Bq F q) - p (⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ : Fin q) q ∈
        commSub (F := F) (q := q) := by
    intro n
    induction n with
    | zero =>
        intro hn
        rw [sub_self]
        exact Submodule.zero_mem _
    | succ n ih =>
        intro hn
        have hn' : n < q := Nat.lt_trans (Nat.lt_succ_self n) hn
        let j : Fin q := ⟨n, hn'⟩
        have hshift : shift j 1 = (⟨n + 1, hn⟩ : Fin q) := by
          apply Fin.ext
          rw [shift_val]
          simp only [j]
          exact Nat.mod_eq_of_lt hn
        have hstepj := hstep j
        rw [hshift] at hstepj
        have hadd := Submodule.add_mem (commSub (F := F) (q := q)) hstepj (ih hn')
        simpa only [j, sub_add_sub_cancel] using hadd
  exact hdiff i.val i.isLt


lemma ker_abMap_le_commSub (hq1 : 1 ≤ q) :
    LinearMap.ker (abMap (F := F) (q := q)) ≤ commSub (F := F) (q := q) := by
  classical
  intro x hx
  rw [LinearMap.mem_ker, abMap_apply] at hx
  have hvec : abVec (F := F) (q := q) x = 0 := by
    have := congrArg Prod.fst hx
    simpa only [Prod.fst_zero] using this
  have htop : abTop (F := F) (q := q) x = 0 := by
    have := congrArg Prod.snd hx
    simpa only [Prod.snd_zero] using this
  have hcoeff0 : ∀ i : Fin q, x.coeff i zeroDeg = 0 := by
    intro i
    have := congrFun hvec i
    simpa only [abVec_apply, Pi.zero_apply] using this
  have hcoefftop : (∑ i : Fin q, x.coeff i topDeg) = 0 := by
    simpa only [abTop_apply] using htop
  let z0 : Fin q := ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩
  have hnon : ∀ i : Fin q,
      (∑ r ∈ Finset.univ.erase topDeg,
          x.coeff i r • (p i r.val : Bq F q)) ∈ commSub (F := F) (q := q) := by
    intro i
    apply Submodule.sum_mem
    intro r hr
    have hrne : r ≠ topDeg := (Finset.mem_erase.mp hr).1
    by_cases hval0 : r.val = 0
    · have hr0 : r = zeroDeg := by
        apply Fin.ext
        simpa only [zeroDeg] using hval0
      have hc : x.coeff i r = 0 := by
        rw [hr0]
        exact hcoeff0 i
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · have hpos : 0 < r.val := Nat.pos_of_ne_zero hval0
      have hlt : r.val < q := by
        have hle : r.val ≤ q := Nat.le_of_lt_succ r.isLt
        have hne : r.val ≠ q := by
          intro hv
          apply hrne
          apply Fin.ext
          simpa only [topDeg] using hv
        exact lt_of_le_of_ne hle hne
      exact Submodule.smul_mem _ _ (p_mem_commSub_of_lt i hpos hlt)
  have htop_mem :
      (∑ i : Fin q, x.coeff i topDeg • (p i ((topDeg : Fin (q+1)).val) : Bq F q)) ∈
        commSub (F := F) (q := q) := by
    have hdecomp : ∀ i : Fin q,
        x.coeff i topDeg • (p i ((topDeg : Fin (q+1)).val) : Bq F q) =
          x.coeff i topDeg • ((p i q : Bq F q) - p z0 q) +
            x.coeff i topDeg • (p z0 q : Bq F q) := by
      intro i
      have hsplit : (p i ((topDeg : Fin (q+1)).val) : Bq F q) = (p i q - p z0 q) + p z0 q := by
        simp only [topDeg]
        rw [sub_add_cancel]
      rw [hsplit, smul_add]
    rw [Finset.sum_congr rfl (fun i _ => hdecomp i), Finset.sum_add_distrib]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (p_q_sub_zero_mem_commSub hq1 i)
    · have hsum0 : (∑ i : Fin q, x.coeff i topDeg • (p z0 q : Bq F q)) =
          (∑ i : Fin q, x.coeff i topDeg) • (p z0 q : Bq F q) := by
        rw [Finset.sum_smul]
      rw [hsum0, hcoefftop, zero_smul]
      exact Submodule.zero_mem _
  rw [sum_basis x]
  have hsplit_i : ∀ i : Fin q,
      (∑ r : Fin (q+1), x.coeff i r • (p i r.val : Bq F q)) =
        (∑ r ∈ Finset.univ.erase topDeg,
            x.coeff i r • (p i r.val : Bq F q)) +
          x.coeff i topDeg • (p i ((topDeg : Fin (q+1)).val) : Bq F q) := by
    intro i
    have h := Finset.add_sum_erase Finset.univ
      (fun r : Fin (q+1) => x.coeff i r • (p i r.val : Bq F q))
      (Finset.mem_univ topDeg)
    rw [← h, add_comm]
  have hxsplit : (∑ i : Fin q, ∑ r : Fin (q+1), x.coeff i r • (p i r.val : Bq F q)) =
      (∑ i : Fin q, ∑ r ∈ Finset.univ.erase topDeg,
          x.coeff i r • (p i r.val : Bq F q)) +
        ∑ i : Fin q, x.coeff i topDeg • (p i ((topDeg : Fin (q+1)).val) : Bq F q) := by
    rw [Finset.sum_congr rfl (fun i _ => hsplit_i i), Finset.sum_add_distrib]
  rw [hxsplit]
  exact Submodule.add_mem _ (Submodule.sum_mem _ (fun i _ => hnon i)) htop_mem

lemma commSub_eq_ker_abMap (hq1 : 1 ≤ q) :
    commSub (F := F) (q := q) = LinearMap.ker (abMap (F := F) (q := q)) :=
  le_antisymm (commSub_le_ker_abMap (F := F) (q := q))
    (ker_abMap_le_commSub (F := F) (q := q) hq1)

lemma finrank_commSub (hq1 : 1 ≤ q) :
    Module.finrank F (commSub (F := F) (q := q)) = q * (q + 1) - (q + 1) := by
  rw [commSub_eq_ker_abMap (F := F) (q := q) hq1]
  have hsurj := abMap_surjective (F := F) (q := q)
  have hrange : LinearMap.range (abMap (F := F) (q := q)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hradd := LinearMap.finrank_range_add_finrank_ker (abMap (F := F) (q := q))
  rw [hrange, finrank_top, Module.finrank_prod, Bq.finrank_eq] at hradd
  have hpi : Module.finrank F (Fin q → F) = q := by
    rw [Module.finrank_pi]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, _root_.mul_one]
  rw [hpi, Module.finrank_self] at hradd
  rw [← hradd, Nat.add_sub_cancel_left]


/-! ## Dual of `T_{B_q}` and `finrank ker T^* = q + 1` -/

/-- The map `(α, β) ↦ ((x,y) ↦ α(xy) + β(yx))`, i.e. `T_{B_q}^*` composed
with the identification `(Dual A × Dual A) ≃ Dual (A × A)`. -/
noncomputable def Psi :
    (Module.Dual F (Bq F q) × Module.Dual F (Bq F q)) →ₗ[F]
      Module.Dual F (Bq F q ⊗[F] Bq F q) :=
  (Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap.comp
    (Module.dualProdDualEquivDual F (Bq F q) (Bq F q)).toLinearMap

lemma Psi_apply (α β : Module.Dual F (Bq F q)) (z : Bq F q ⊗[F] Bq F q) :
    Psi (F := F) (q := q) (α, β) z =
      (α.coprod β) (Zpd.twoSidedMulMap (K := F) (A := Bq F q) z) := by
  simp only [Psi, LinearMap.comp_apply, LinearMap.dualMap_apply]
  change (Module.dualProdDualEquivDual F (Bq F q) (Bq F q) (α, β))
    (Zpd.twoSidedMulMap (K := F) (A := Bq F q) z) = (α.coprod β)
      (Zpd.twoSidedMulMap (K := F) (A := Bq F q) z)
  rw [Module.dualProdDualEquivDual_apply]

lemma Psi_tmul (α β : Module.Dual F (Bq F q)) (x y : Bq F q) :
    Psi (F := F) (q := q) (α, β) (x ⊗ₜ[F] y) = α (x * y) + β (y * x) := by
  rw [Psi_apply, Zpd.twoSidedMulMap_tmul]
  simp only [LinearMap.coprod_apply]

lemma mem_ker_Psi_iff (α β : Module.Dual F (Bq F q)) :
    Psi (F := F) (q := q) (α, β) = 0 ↔ ∀ x y : Bq F q, α (x * y) + β (y * x) = 0 := by
  constructor
  · intro h x y
    have hz := congrArg (fun f : Module.Dual F (Bq F q ⊗[F] Bq F q) => f (x ⊗ₜ[F] y)) h
    simpa only [Psi_tmul, LinearMap.zero_apply] using hz
  · intro h
    apply TensorProduct.ext'
    intro x y
    rw [Psi_tmul, h x y]
    rfl

lemma Psi_snd_eq_neg {α β : Module.Dual F (Bq F q)}
    (h : Psi (F := F) (q := q) (α, β) = 0) : β = -α := by
  have hzero := (mem_ker_Psi_iff α β).mp h
  ext z
  rw [LinearMap.neg_apply]
  have hz : α z + β z = 0 := by
    have h1 : z * (1 : Bq F q) = z := by
      simpa only [mul_eq, one_eq] using Bq.mul_one z
    have h2 : (1 : Bq F q) * z = z := by
      simpa only [mul_eq, one_eq] using Bq.one_mul z
    have := hzero z 1
    rw [h1, h2] at this
    exact this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hz

lemma mem_dualAnnihilator_commSub_iff (α : Module.Dual F (Bq F q)) :
    α ∈ (commSub (F := F) (q := q)).dualAnnihilator ↔
      ∀ x y : Bq F q, α (x * y - y * x) = 0 := by
  constructor
  · intro hα x y
    have h' := hα
    rw [Submodule.mem_dualAnnihilator] at h'
    exact h' (x * y - y * x) (Submodule.subset_span ⟨(x, y), rfl⟩)
  · intro h
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    rw [commSub] at hz
    refine Submodule.span_induction ?mem ?zero ?add ?smul hz
    · rintro w ⟨⟨x, y⟩, rfl⟩
      exact h x y
    · exact map_zero α
    · intro u v hu hv ihu ihv
      rw [map_add, ihu, ihv, add_zero]
    · intro c u hu ihu
      rw [map_smul, ihu, smul_zero]

/-- The projection onto the first component gives an injective linear map
from `ker Psi` to the dual annihilator of the commutator subspace. -/
noncomputable def kerPsiToAnn :
    LinearMap.ker (Psi (F := F) (q := q)) →ₗ[F]
      (commSub (F := F) (q := q)).dualAnnihilator :=
  LinearMap.codRestrict _
    ((LinearMap.fst F (Module.Dual F (Bq F q)) (Module.Dual F (Bq F q))).comp
      (LinearMap.ker (Psi (F := F) (q := q))).subtype)
    (by
      intro p
      have hp : Psi (F := F) (q := q) p.val = 0 := LinearMap.mem_ker.mp p.property
      have hzero := (mem_ker_Psi_iff p.val.1 p.val.2).mp hp
      have hbeta := Psi_snd_eq_neg hp
      rw [mem_dualAnnihilator_commSub_iff]
      intro x y
      have hxy := hzero x y
      rw [hbeta] at hxy
      simp only [LinearMap.neg_apply] at hxy
      rw [map_sub]
      change p.val.1 (x * y) - p.val.1 (y * x) = 0
      simpa only [sub_eq_add_neg] using hxy)

lemma kerPsiToAnn_injective :
    Function.Injective (kerPsiToAnn (F := F) (q := q)) := by
  intro p1 p2 h12
  have hα : p1.val.1 = p2.val.1 := by
    have := congrArg (fun z : (commSub (F := F) (q := q)).dualAnnihilator => z.val) h12
    exact this
  have hp1 : Psi (F := F) (q := q) p1.val = 0 := LinearMap.mem_ker.mp p1.property
  have hp2 : Psi (F := F) (q := q) p2.val = 0 := LinearMap.mem_ker.mp p2.property
  have hβ1 := Psi_snd_eq_neg hp1
  have hβ2 := Psi_snd_eq_neg hp2
  apply Subtype.ext
  apply Prod.ext
  · exact hα
  · rw [hβ1, hβ2, hα]

lemma kerPsiToAnn_surjective :
    Function.Surjective (kerPsiToAnn (F := F) (q := q)) := by
  intro α
  have hmemC : ∀ x y : Bq F q, x * y - y * x ∈ commSub (F := F) (q := q) := by
    intro x y
    exact Submodule.subset_span ⟨(x, y), rfl⟩
  have hzero : ∀ x y : Bq F q, α.val (x * y) + (-α.val) (y * x) = 0 := by
    intro x y
    rw [LinearMap.neg_apply]
    have hα := α.property
    rw [Submodule.mem_dualAnnihilator] at hα
    have hmem := hα (x * y - y * x) (hmemC x y)
    rw [map_sub] at hmem
    simpa only [sub_eq_add_neg] using hmem
  let p : LinearMap.ker (Psi (F := F) (q := q)) :=
    ⟨(α.val, -α.val), by
      rw [LinearMap.mem_ker]
      exact (mem_ker_Psi_iff α.val (-α.val)).mpr hzero⟩
  refine ⟨p, ?_⟩
  apply Subtype.ext
  rfl

noncomputable def kerPsiAnnEquiv :
    LinearMap.ker (Psi (F := F) (q := q)) ≃ₗ[F]
      (commSub (F := F) (q := q)).dualAnnihilator :=
  LinearEquiv.ofBijective (kerPsiToAnn (F := F) (q := q))
    ⟨kerPsiToAnn_injective, kerPsiToAnn_surjective⟩

noncomputable def kerPsiEquivKerDual :
    LinearMap.ker (Psi (F := F) (q := q)) ≃ₗ[F]
      LinearMap.ker ((Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap) :=
  let e := Module.dualProdDualEquivDual F (Bq F q) (Bq F q)
  { toFun := fun p =>
      ⟨e p.val, by
        rw [LinearMap.mem_ker]
        have hp : Psi (F := F) (q := q) p.val = 0 := LinearMap.mem_ker.mp p.property
        change (Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap
          ((Module.dualProdDualEquivDual F (Bq F q) (Bq F q)) p.val) = 0
        simp only [Psi, LinearMap.comp_apply] at hp
        exact hp⟩
    invFun := fun y =>
      ⟨e.symm y.val, by
        rw [LinearMap.mem_ker]
        have hy : (Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap y.val = 0 :=
          LinearMap.mem_ker.mp y.property
        change (Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap
          (e (e.symm y.val)) = 0
        rw [e.apply_symm_apply]
        exact hy⟩
    map_add' := by
      intro p1 p2
      apply Subtype.ext
      change e ((p1 + p2).val) = e p1.val + e p2.val
      rw [Submodule.coe_add]
      exact map_add e p1.val p2.val
    map_smul' := by
      intro c p
      apply Subtype.ext
      change e ((c • p).val) = c • e p.val
      rw [Submodule.coe_smul]
      exact map_smul e c p.val
    left_inv := by
      intro p
      apply Subtype.ext
      change e.symm (e p.val) = p.val
      exact e.symm_apply_apply p.val
    right_inv := by
      intro y
      apply Subtype.ext
      change e (e.symm y.val) = y.val
      exact e.apply_symm_apply y.val }

lemma finrank_ker_Psi (hq1 : 1 ≤ q) :
    Module.finrank F (LinearMap.ker (Psi (F := F) (q := q))) = q + 1 := by
  have h1 : Module.finrank F (LinearMap.ker (Psi (F := F) (q := q))) =
      Module.finrank F ((commSub (F := F) (q := q)).dualAnnihilator) :=
    (kerPsiAnnEquiv (F := F) (q := q)).finrank_eq
  rw [h1]
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (K := F) (V := Bq F q) (commSub (F := F) (q := q))
  rw [finrank_commSub hq1, Bq.finrank_eq] at hann
  have hc_le : q + 1 ≤ q * (q + 1) := by
    have hqq : q ≤ q * q := by
      have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by linarith : 1 ≤ q)
      simpa only [Nat.mul_one] using this
    rw [Nat.mul_add, Nat.mul_one]
    linarith
  have hres : (q * (q + 1) - (q + 1)) +
      Module.finrank F ((commSub (F := F) (q := q)).dualAnnihilator) =
      (q * (q + 1) - (q + 1)) + (q + 1) := by
    rw [hann, Nat.sub_add_cancel hc_le]
  exact Nat.add_left_cancel hres

lemma finrank_ker_dualMap_twoSidedMulMap (hq1 : 1 ≤ q) :
    Module.finrank F (LinearMap.ker
      ((Zpd.twoSidedMulMap (K := F) (A := Bq F q)).dualMap)) = q + 1 := by
  rw [← finrank_ker_Psi (F := F) (q := q) hq1]
  exact ((kerPsiEquivKerDual (F := F) (q := q)).symm).finrank_eq


/-! ## Proposition `prop:rank-t` -/

lemma rank_mul_formula (hq1 : 1 ≤ q) :
    (q + 1) * (2 * q - 1) = 2 * (q * (q + 1)) - (q + 1) := by
  have h : (q + 1) * (2 * q - 1) = (q + 1) * (2 * q) - (q + 1) * 1 := by
    rw [Nat.mul_sub_left_distrib]
  rw [h, Nat.mul_one]
  congr 1
  ring

/-- Proposition `prop:rank-t`: `rank T_{B_q} = (q+1)(2q-1)` and
`dim ker T_{B_q} = n^2 - (q+1)(2q-1)`. -/
theorem prop_rank_t (hq : 2 ≤ q) :
    Module.finrank F (LinearMap.range
        (Zpd.twoSidedMulMap (K := F) (A := Bq F q))) =
      (q + 1) * (2 * q - 1) ∧
    Module.finrank F (LinearMap.ker
        (Zpd.twoSidedMulMap (K := F) (A := Bq F q))) =
      (q * (q + 1)) ^ 2 - (q + 1) * (2 * q - 1) := by
  have hq1 : 1 ≤ q := by linarith
  let T := Zpd.twoSidedMulMap (K := F) (A := Bq F q)
  have hkerdual : Module.finrank F (LinearMap.ker T.dualMap) = q + 1 :=
    finrank_ker_dualMap_twoSidedMulMap (F := F) (q := q) hq1
  have hrankdual : Module.finrank F (LinearMap.range T.dualMap) =
      2 * (q * (q + 1)) - (q + 1) := by
    have hradd := LinearMap.finrank_range_add_finrank_ker T.dualMap
    have hdom : Module.finrank F (Module.Dual F (Bq F q × Bq F q)) =
        2 * (q * (q + 1)) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_prod, Bq.finrank_eq]
      ring
    rw [hkerdual, hdom] at hradd
    have hle : q + 1 ≤ 2 * (q * (q + 1)) := by
      have hqq : q ≤ q * q := by
        have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by linarith : 1 ≤ q)
        simpa only [Nat.mul_one] using this
      nlinarith
    have hres : Module.finrank F (LinearMap.range T.dualMap) + (q + 1) =
        (2 * (q * (q + 1)) - (q + 1)) + (q + 1) := by
      rw [hradd, Nat.sub_add_cancel hle]
    exact Nat.add_right_cancel hres
  have hrankT : Module.finrank F (LinearMap.range T) = 2 * (q * (q + 1)) - (q + 1) := by
    rw [← LinearMap.finrank_range_dualMap_eq_finrank_range T, hrankdual]
  have hranktop : Module.finrank F (LinearMap.range T) = (q + 1) * (2 * q - 1) := by
    rw [hrankT, ← rank_mul_formula hq1]
  have hker : Module.finrank F (LinearMap.ker T) =
      (q * (q + 1)) ^ 2 - (q + 1) * (2 * q - 1) := by
    have hradd := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank F (Bq F q ⊗[F] Bq F q) = (q * (q + 1)) ^ 2 := by
      rw [Module.finrank_tensorProduct, Bq.finrank_eq, sq]
    rw [hranktop, hdom] at hradd
    have hle : (q + 1) * (2 * q - 1) ≤ (q * (q + 1)) ^ 2 := by
      rw [← hradd]
      exact Nat.le_add_right _ _
    have hres : Module.finrank F (LinearMap.ker T) + (q + 1) * (2 * q - 1) =
        ((q * (q + 1)) ^ 2 - (q + 1) * (2 * q - 1)) + (q + 1) * (2 * q - 1) := by
      rw [add_comm]
      rw [hradd, Nat.sub_add_cancel hle]
    exact Nat.add_right_cancel hres
  exact ⟨hranktop, hker⟩

end Bq

end TruncatedCycle
