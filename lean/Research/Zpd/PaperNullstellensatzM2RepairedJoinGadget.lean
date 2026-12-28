import Research.Zpd.PaperNullstellensatzM2SourceGadgetAudit

/-!
# A repaired joining gadget for disjoint adjacent transpositions

The four-variable base gadget has exactly three potentially nonzero word
evaluations: the identity, the second adjacent transposition, and their
product with the first adjacent transposition.  The two extra words are in
the strict lens used by the minimal-distance argument.  Unlike the printed
construction, the two endpoint scalars contain the independent monomials
`γ` and `1`.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.RepairedJoinGadget

noncomputable section

set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F]

/-- A decoder for the canonical lexicographic list `M2Deg4.w4`. -/
def decode4 (f : Fin 4 → Fin 4) : Fin 24 :=
  if f 0 = 0 then
    if f 1 = 1 then (if f 2 = 2 then 0 else 1)
    else if f 1 = 2 then (if f 2 = 1 then 2 else 3)
    else (if f 2 = 1 then 4 else 5)
  else if f 0 = 1 then
    if f 1 = 0 then (if f 2 = 2 then 6 else 7)
    else if f 1 = 2 then (if f 2 = 0 then 8 else 9)
    else (if f 2 = 0 then 10 else 11)
  else if f 0 = 2 then
    if f 1 = 0 then (if f 2 = 1 then 12 else 13)
    else if f 1 = 1 then (if f 2 = 0 then 14 else 15)
    else (if f 2 = 0 then 16 else 17)
  else
    if f 1 = 0 then (if f 2 = 1 then 18 else 19)
    else if f 1 = 1 then (if f 2 = 0 then 20 else 21)
    else (if f 2 = 0 then 22 else 23)

/-- The permutation represented by the `j`th canonical word. -/
def perm4 (j : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (Zpd.M2Deg4.w4 j) (by
    fin_cases j <;> exact of_decide_eq_true rfl)

@[simp] lemma perm4_apply (j : Fin 24) (i : Fin 4) :
    perm4 j i = Zpd.M2Deg4.w4 j i := rfl

lemma decode4_w4 (j : Fin 24) : decode4 (Zpd.M2Deg4.w4 j) = j := by
  fin_cases j <;> rfl

lemma perm4_injective : Function.Injective perm4 := by
  intro j k h
  have hw : Zpd.M2Deg4.w4 j = Zpd.M2Deg4.w4 k :=
    congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4)) h
  have hd := congrArg decode4 hw
  rw [decode4_w4, decode4_w4] at hd
  exact hd

lemma perm4_bijective : Function.Bijective perm4 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨perm4_injective, ?_⟩
  simp only [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- First matrix of the base gadget. -/
def A : Matrix (Fin 3) (Fin 3) F := mu F 3 0 0

/-- Parametric second matrix; the two endpoint monomials are separated by `γ`. -/
def B (γ : F) : Matrix (Fin 3) (Fin 3) F := mu F 3 0 0 + γ • mu F 3 0 1

/-- Third matrix of the base gadget. -/
def C : Matrix (Fin 3) (Fin 3) F := mu F 3 1 1

/-- Fourth matrix of the base gadget. -/
def D : Matrix (Fin 3) (Fin 3) F := mu F 3 0 1 + mu F 3 1 1

/-- The ordered four-variable base tuple. -/
def tuple (γ : F) : Fin 4 → Matrix (Fin 3) (Fin 3) F := ![A, B γ, C, D]

/-- The two disjoint adjacent transpositions. -/
def rho : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The unique additional nonzero word. -/
def lens : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma rho_apply_zero : rho (0 : Fin 4) = 1 := by
  exact of_decide_eq_true rfl

lemma rho_apply_one : rho (1 : Fin 4) = 0 := by
  exact of_decide_eq_true rfl

lemma rho_apply_two : rho (2 : Fin 4) = 3 := by
  exact of_decide_eq_true rfl

lemma rho_apply_three : rho (3 : Fin 4) = 2 := by
  exact of_decide_eq_true rfl

lemma lens_apply_zero : lens (0 : Fin 4) = 0 := by
  exact of_decide_eq_true rfl

lemma lens_apply_one : lens (1 : Fin 4) = 1 := by
  exact of_decide_eq_true rfl

lemma lens_apply_two : lens (2 : Fin 4) = 3 := by
  exact of_decide_eq_true rfl

lemma lens_apply_three : lens (3 : Fin 4) = 2 := by
  exact of_decide_eq_true rfl

lemma perm4_zero : perm4 0 = 1 := by
  ext i
  fin_cases i <;> rfl

lemma perm4_one : perm4 1 = lens := by
  ext i
  fin_cases i <;> exact of_decide_eq_true rfl

lemma perm4_seven : perm4 7 = rho := by
  ext i
  fin_cases i <;> exact of_decide_eq_true rfl

/-- Identity evaluation, with independent scalar `γ`. -/
theorem eval_id (γ : F) :
    wordEvalPm F 4 3 1 (tuple γ) = γ • mu F 3 0 1 := by
  rw [← perm4_zero]
  simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
    smul_add, smul_smul, mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Evaluation at the product of the two disjoint swaps, with scalar `1`. -/
theorem eval_rho (γ : F) :
    wordEvalPm F 4 3 rho (tuple γ) = mu F 3 0 1 := by
  rw [← perm4_seven]
  simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
    smul_add, smul_smul, mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- The only extra nonzero evaluation is their sum. -/
theorem eval_lens (γ : F) :
    wordEvalPm F 4 3 lens (tuple γ) = (γ + 1) • mu F 3 0 1 := by
  rw [← perm4_one]
  simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
    smul_add, smul_smul, mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, add_smul, add_comm]

/-- Every word other than the identity, `rho`, and `lens` evaluates to zero. -/
theorem eval_eq_zero_of_ne (γ : F) (σ : Equiv.Perm (Fin 4))
    (hσ : σ ≠ 1) (hρ : σ ≠ rho) (hη : σ ≠ lens) :
    wordEvalPm F 4 3 σ (tuple γ) = 0 := by
  obtain ⟨j, rfl⟩ := perm4_bijective.2 σ
  fin_cases j <;>
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
      smul_add, smul_smul, mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      perm4_zero, perm4_one, perm4_seven] at hσ hρ hη ⊢

/-- The whole multilinear evaluation reduces to the two endpoint words when
only the strict-lens coefficient is zero.  Coefficients on all other words are
arbitrary because their word evaluations vanish. -/
theorem evalPm_eq_endpoints (γ : F) (δ : Equiv.Perm (Fin 4) → F)
    (hη : δ lens = 0) :
    evalPm F 4 3 δ (tuple γ) = (δ 1 * γ + δ rho) • mu F 3 0 1 := by
  have hidρ : (1 : Equiv.Perm (Fin 4)) ≠ rho := by
    intro h
    have hi := congrArg (fun e : Equiv.Perm (Fin 4) => e 0) h
    rw [rho_apply_zero] at hi
    exact Fin.zero_ne_one hi
  have hsub : ({1, rho} : Finset (Equiv.Perm (Fin 4))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, rho} : Finset (Equiv.Perm (Fin 4))),
          δ σ • wordEvalPm F 4 3 σ (tuple γ)) =
        ∑ σ : Equiv.Perm (Fin 4), δ σ • wordEvalPm F 4 3 σ (tuple γ) :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
    have hσid : σ ≠ 1 := by
      intro h
      subst σ
      exact hσpair (Finset.mem_insert_self 1 {rho})
    have hσrho : σ ≠ rho := by
      intro h
      subst σ
      exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self rho))
    by_cases hσlens : σ = lens
    · subst σ
      rw [hη, zero_smul]
    · rw [eval_eq_zero_of_ne γ σ hσid hσrho hσlens, smul_zero])
  rw [evalPm, ← hsum, Finset.sum_pair hidρ, eval_id, eval_rho,
    smul_smul, ← add_smul]

/-- Repaired scalar synchronization for the two disjoint adjacent
transpositions.  No global scalar is assumed: `lam` is the pointwise scalar
function supplied by the local proportionality stage. -/
theorem lam_eq_id_rho_of_zeroLocus
    (α β lam : Equiv.Perm (Fin 4) → F)
    (hαid : α 1 ≠ 0) (hαρ : α rho ≠ 0)
    (hαlens : α lens = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 3 α ⊆ ZPm F 4 3 β) :
    lam 1 = lam rho := by
  let γ : F := -(α rho / α 1)
  have hscalarα : α 1 * γ + α rho = 0 := by
    dsimp only [γ]
    field_simp [hαid]
    ring
  have hαzero : evalPm F 4 3 α (tuple γ) = 0 := by
    rw [evalPm_eq_endpoints γ α hαlens, hscalarα, zero_smul]
  have hβzero : evalPm F 4 3 β (tuple γ) = 0 := hZ hαzero
  have hβlens : β lens = 0 := by
    rw [hβ lens, hαlens, mul_zero]
  rw [evalPm_eq_endpoints γ β hβlens] at hβzero
  have hscalarβ : β 1 * γ + β rho = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ rho] at hscalarβ
  have hfactor : (lam 1 - lam rho) * (α 1 * γ) = 0 := by
    linear_combination hscalarβ - lam rho * hscalarα
  have hαγ : α 1 * γ ≠ 0 := by
    intro hzero
    have hsum : α rho = 0 := by
      rw [hzero, zero_add] at hscalarα
      exact hscalarα
    exact hαρ hsum
  have hdiff : lam 1 - lam rho = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-! ## The general joining connector -/

/-- Matrices having neither a row nor a column at the new vertex `b`. -/
def Avoid {d : ℕ} (b : Fin d) (X : Matrix (Fin d) (Fin d) F) : Prop :=
  (∀ j, X b j = 0) ∧ (∀ i, X i b = 0)

/-- The two-edge matrix used for each new pair of variables. -/
def step {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) F :=
  mu F d a b + mu F d b b

lemma avoid_add {d : ℕ} {b : Fin d} {X Y : Matrix (Fin d) (Fin d) F}
    (hX : Avoid b X) (hY : Avoid b Y) : Avoid b (X + Y) := by
  constructor
  · intro j
    rw [Matrix.add_apply, hX.1, hY.1, add_zero]
  · intro i
    rw [Matrix.add_apply, hX.2, hY.2, add_zero]

lemma avoid_smul {d : ℕ} {b : Fin d} {X : Matrix (Fin d) (Fin d) F}
    (c : F) (hX : Avoid b X) : Avoid b (c • X) := by
  constructor
  · intro j
    rw [Matrix.smul_apply, hX.1, smul_zero]
  · intro i
    rw [Matrix.smul_apply, hX.2, smul_zero]

lemma avoid_mul {d : ℕ} {b : Fin d} {X Y : Matrix (Fin d) (Fin d) F}
    (hX : Avoid b X) (hY : Avoid b Y) : Avoid b (X * Y) := by
  constructor
  · intro j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [hX.1, zero_mul]
  · intro i
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [hY.2, mul_zero]

lemma mu_mul_eq_zero_of_row {d : ℕ} {a b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : ∀ j, X b j = 0) :
    mu F d a b * X = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : b = k
  · subst k
    simp [mu_apply, hX]
  · simp [mu_apply, hk]

lemma mul_mu_eq_zero_of_col {d : ℕ} {a b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : ∀ i, X i a = 0) :
    X * mu F d a b = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a = k
  · subst k
    simp [mu_apply, hX]
  · simp [mu_apply, hk]

/-- No old matrix can follow the new-pair matrix in a nonzero product. -/
theorem step_mul_of_avoid {d : ℕ} {a b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    step a b * X = 0 := by
  rw [step, add_mul, mu_mul_eq_zero_of_row hX.1, mu_mul_eq_zero_of_row hX.1,
    add_zero]

/-- Right multiplication by the new loop vanishes on every old matrix. -/
theorem mul_loop_of_avoid {d : ℕ} {b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    X * mu F d b b = 0 := by
  exact mul_mu_eq_zero_of_col hX.2

/-- The square of the joining matrix has exactly the forward edge and new loop. -/
theorem step_sq {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    step a b * step a b = mu F d a b + mu F d b b := by
  simp [step, mul_add, add_mul, mu_mul, hab, hab.symm]

/-- Two joining matrices at the end of an old product collapse to one forward
edge.  This is the identity that makes the added-pair induction exact. -/
theorem pair_step_of_avoid {d : ℕ} {a b : Fin d}
    {P : Matrix (Fin d) (Fin d) F} (hP : Avoid b P) (hab : a ≠ b) :
    P * step a b * step a b = P * mu F d a b := by
  calc
    P * step a b * step a b = P * (step a b * step a b) := mul_assoc _ _ _
    _ = P * (mu F d a b + mu F d b b) := by rw [step_sq hab]
    _ = P * mu F d a b + P * mu F d b b := mul_add _ _ _
    _ = P * mu F d a b := by rw [mul_loop_of_avoid hP, add_zero]

/-- Every matrix in the four-variable base tuple avoids the next vertex. -/
lemma avoid_base (γ : F) (i : Fin 4) :
    Avoid (2 : Fin 3) (tuple γ i) := by
  fin_cases i <;>
    simp [Avoid, tuple, A, B, C, D, mu_apply]

/-- The base tuple and the first new pair satisfy the joining recurrence. -/
theorem pair_step_base {P : Matrix (Fin 3) (Fin 3) F}
    (hP : Avoid 2 P) :
    P * step 1 2 * step 1 2 = P * mu F 3 1 2 := by
  exact pair_step_of_avoid hP (by exact of_decide_eq_true rfl)

/-- If an old matrix occurs between two joining matrices, the whole product
vanishes.  Thus the two occurrences in a nonzero word must be consecutive. -/
theorem step_middle_of_avoid {d : ℕ} {a b : Fin d}
    {P X Q : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    P * step a b * X * Q = 0 := by
  calc
    P * step a b * X * Q = P * (step a b * X) * Q := by
      rw [mul_assoc P (step a b) X]
    _ = 0 := by rw [step_mul_of_avoid hX, mul_zero, zero_mul]

end

end Zpd.PaperM2.RepairedJoinGadget
