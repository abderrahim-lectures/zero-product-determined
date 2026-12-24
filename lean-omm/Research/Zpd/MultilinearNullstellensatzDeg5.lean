import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false


/-!
# Degree-5 multilinear Nullstellensatz on `M_3(F)` — isolating tuple and support inclusion

This module formalizes, over an arbitrary field `F` (all characteristics), the
first two proved degree-5 results of the P20 report (ZPD-A13):

* `P5 F = Equiv.Perm (Fin 5) → F`, `wordEval5`, `evalP5`, `ZP5`, `PI35`;
* the isolating tuple `T5 = (E_00, E_01, E_11, E_12, E_22)` is constructed from
  `T5a = (0,0,1,1,2)` and `T5b = (0,1,1,2,2)`;
* `wordEval5_T5` and `T5_chain_iff` show that only the identity word survives at
  `T5`; relabelling gives `evalP5_relabel_T5`;
* `support_inclusion_P5` / `support_inclusion_ZP5`: `Z(f) ⊆ Z(g)` implies
  `supp(g) ⊆ supp(f)`;
* `PI35_eq_bot : PI35 F = ⊥`, i.e. `PI_{3,5} = 0`.

Only elementary Mathlib matrix/permutation modules are imported so this file
compiles independently of the full `Mathlib` import.  The support-≤5 rigidity
theorem (P20 Theorem 3.1) requires the degree-4 rigidity theorem of P15 plus the
finite pair-template/support certificate and is developed separately.
-/

namespace Zpd

abbrev M3D5 (F : Type*) [Field F] := Matrix (Fin 3) (Fin 3) F

/-- Coordinate matrix unit `E_{i,j}` in `M_3(F)`. -/
def MU {F : Type*} [Field F] (i j : Fin 3) : M3D5 F :=
  fun k l => if k = i ∧ l = j then 1 else 0

lemma MU_mul {F : Type*} [Field F] (i j k l : Fin 3) :
    MU (F := F) i j * MU k l = if j = k then MU i l else 0 := by
  ext a b
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    simp only [Matrix.mul_apply, MU]
    rw [Finset.sum_eq_single j]
    · by_cases hai : a = i <;> by_cases hbl : b = l <;>
        simp only [hai, hbl, eq_self_iff_true, true_and, false_and, and_false, ite_true,
          ite_false, mul_one, mul_zero, one_mul, zero_mul]
    · intro x _ hxj
      by_cases hxi : a = i
      · have hnot : ¬ (a = i ∧ x = j) := by
          intro hc
          exact hxj hc.2
        simp only [hnot, ite_false, zero_mul]
      · have hnot : ¬ (a = i ∧ x = j) := by
          intro hc
          exact hxi hc.1
        simp only [hnot, ite_false, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · simp only [hjk, ite_false]
    simp only [Matrix.zero_apply, Matrix.mul_apply, MU]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxi : a = i
    · by_cases hxj : x = j
      · subst hxj
        have hnot : ¬ (x = k) := hjk
        have hcontra : ¬ (x = k ∧ b = l) := by
          intro hc
          exact hnot hc.1
        simp only [hxi, eq_self_iff_true, true_and, hcontra, ite_false, mul_zero]
      · have hnot : ¬ (a = i ∧ x = j) := by
          intro hc
          exact hxj hc.2
        simp only [hnot, ite_false, zero_mul]
    · have hnot : ¬ (a = i ∧ x = j) := by
        intro hc
        exact hxi hc.1
      simp only [hnot, ite_false, zero_mul]
lemma MU_four_mul {F : Type*} [Field F] (p0 q0 p1 q1 p2 q2 p3 q3 : Fin 3) :
    MU (F := F) p0 q0 * MU p1 q1 * MU p2 q2 * MU p3 q3 =
      if q0 = p1 ∧ q1 = p2 ∧ q2 = p3 then MU p0 q3 else 0 := by
  by_cases h01 : q0 = p1 <;> by_cases h12 : q1 = p2 <;> by_cases h23 : q2 = p3 <;>
    simp only [MU_mul, h01, h12, h23, ite_true, ite_false, mul_zero, zero_mul,
      and_self, and_true, true_and, and_false, false_and]

lemma MU_five_mul {F : Type*} [Field F]
    (p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 : Fin 3) :
    MU (F := F) p0 q0 * MU p1 q1 * MU p2 q2 * MU p3 q3 * MU p4 q4 =
      if q0 = p1 ∧ q1 = p2 ∧ q2 = p3 ∧ q3 = p4 then MU p0 q4 else 0 := by
  rw [MU_four_mul]
  by_cases h : q0 = p1 ∧ q1 = p2 ∧ q2 = p3
  · rw [ite_eq_left h]
    rw [MU_mul]
    by_cases h34 : q3 = p4
    · rw [ite_eq_left h34, ite_eq_left ⟨h.1, h.2.1, h.2.2, h34⟩]
    · rw [ite_eq_right h34, ite_eq_right (fun hc => h34 hc.2.2.2)]
  · rw [ite_eq_right h, zero_mul]
    rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩)]

lemma MU_smul_eq_zero {F : Type*} [Field F] {i j : Fin 3} {a : F}
    (h : a • MU (F := F) i j = 0) : a = 0 := by
  have h' := congr_fun (congr_fun h i) j
  have hval : (a • MU (F := F) i j) i j = a := by
    rw [Matrix.smul_apply]
    simp only [MU, eq_self_iff_true, true_and, ite_true, smul_eq_mul, mul_one]
  rw [hval] at h'
  simpa only [Matrix.zero_apply] using h'

/-! ## Degree-5 multilinear polynomials on `M_3(F)` -/

/-- `P_5 = F[S_5]`, represented as functions on `Equiv.Perm (Fin 5)`. -/
abbrev P5 (F : Type*) [Field F] := Equiv.Perm (Fin 5) → F

/-- The word monomial `x_{σ 0} x_{σ 1} x_{σ 2} x_{σ 3} x_{σ 4}`. -/
def wordEval5 {F : Type*} [Field F] (σ : Equiv.Perm (Fin 5))
    (x : Fin 5 → M3D5 F) : M3D5 F :=
  x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) * x (σ 4)

/-- Evaluation of `f ∈ P_5` on a 5-tuple of `3 × 3` matrices. -/
def evalP5 {F : Type*} [Field F] (f : P5 F) (x : Fin 5 → M3D5 F) : M3D5 F :=
  ∑ σ : Equiv.Perm (Fin 5), f σ • wordEval5 σ x

lemma evalP5_add {F : Type*} [Field F] (f g : P5 F) (x : Fin 5 → M3D5 F) :
    evalP5 (f + g) x = evalP5 f x + evalP5 g x := by
  simp only [evalP5, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma evalP5_smul {F : Type*} [Field F] (c : F) (f : P5 F) (x : Fin 5 → M3D5 F) :
    evalP5 (c • f) x = c • evalP5 f x := by
  simp only [evalP5, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Zero set of `f ∈ P_5` on `M_3(F)^5`. -/
def ZP5 {F : Type*} [Field F] (f : P5 F) : Set (Fin 5 → M3D5 F) :=
  {x | evalP5 f x = 0}

/-- Polynomial identities `PI_{3,5}` as a subspace of `P_5`. -/
def PI35 (F : Type*) [Field F] : Submodule F (P5 F) where
  carrier := {f | ∀ x : Fin 5 → M3D5 F, evalP5 f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP5_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    simp only [evalP5, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  smul_mem' := by
    intro c f hf x
    rw [evalP5_smul, hf x, smul_zero]

/-! ## Variable relabelling -/

/-- Relabel variables by `π`: `(relabel5 π x) i = x (π⁻¹ i)`. -/
def relabel5 {F : Type*} [Field F] (π : Equiv.Perm (Fin 5))
    (x : Fin 5 → M3D5 F) : Fin 5 → M3D5 F :=
  fun i => x (π⁻¹ i)

/-- Coefficient relabelling `f ↦ (τ ↦ f (π * τ))`. -/
def permCoeff5 {F : Type*} [Field F] (π : Equiv.Perm (Fin 5)) (f : P5 F) : P5 F :=
  fun τ => f (π * τ)

lemma wordEval5_relabel {F : Type*} [Field F] (π σ : Equiv.Perm (Fin 5))
    (x : Fin 5 → M3D5 F) :
    wordEval5 σ (relabel5 π x) = wordEval5 (π⁻¹ * σ) x := by
  simp only [wordEval5, relabel5, Equiv.Perm.mul_apply]

lemma evalP5_relabel {F : Type*} [Field F] (π : Equiv.Perm (Fin 5)) (f : P5 F)
    (x : Fin 5 → M3D5 F) :
    evalP5 f (relabel5 π x) = evalP5 (permCoeff5 π f) x := by
  simp only [evalP5, permCoeff5, wordEval5_relabel]
  rw [← Equiv.sum_comp (Equiv.mulLeft π)
    (fun σ => f σ • wordEval5 (π⁻¹ * σ) x)]
  apply Finset.sum_congr rfl
  intro τ _
  have harg : (Equiv.mulLeft π) τ = π * τ := rfl
  rw [harg, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ## Matrix units and the isolating tuple -/

/-- First-coordinate sequence of the isolating tuple. -/
def T5a : Fin 5 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2

/-- Second-coordinate sequence of the isolating tuple. -/
def T5b : Fin 5 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2

/-- The isolating tuple `T = (E_{00}, E_{01}, E_{11}, E_{12}, E_{22})`. -/
def T5 (F : Type*) [Field F] : Fin 5 → M3D5 F :=
  fun k => MU (F := F) (T5a k) (T5b k)

@[simp] lemma T5_zero (F : Type*) [Field F] : T5 F 0 = MU (F := F) 0 0 := rfl
@[simp] lemma T5_one (F : Type*) [Field F] : T5 F 1 = MU (F := F) 0 1 := rfl
@[simp] lemma T5_two (F : Type*) [Field F] : T5 F 2 = MU (F := F) 1 1 := rfl
@[simp] lemma T5_three (F : Type*) [Field F] : T5 F 3 = MU (F := F) 1 2 := rfl
@[simp] lemma T5_four (F : Type*) [Field F] : T5 F 4 = MU (F := F) 2 2 := rfl

lemma wordEval5_T5 (F : Type*) [Field F] (σ : Equiv.Perm (Fin 5)) :
    wordEval5 σ (T5 F) =
      if T5b (σ 0) = T5a (σ 1) ∧ T5b (σ 1) = T5a (σ 2) ∧
          T5b (σ 2) = T5a (σ 3) ∧ T5b (σ 3) = T5a (σ 4)
        then MU (F := F) (T5a (σ 0)) (T5b (σ 4)) else 0 := by
  change MU (F := F) (T5a (σ 0)) (T5b (σ 0)) *
      MU (T5a (σ 1)) (T5b (σ 1)) *
      MU (T5a (σ 2)) (T5b (σ 2)) *
      MU (T5a (σ 3)) (T5b (σ 3)) *
      MU (T5a (σ 4)) (T5b (σ 4)) = _
  rw [MU_five_mul]

/-! ## Finite one-variable characterisations for `T5a`, `T5b` -/

lemma T5a_eq_zero_iff (x : Fin 5) : T5a x = 0 ↔ x = 0 ∨ x = 1 := by
  fin_cases x <;> simp only [T5a, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5a_eq_one_iff (x : Fin 5) : T5a x = 1 ↔ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp only [T5a, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5a_eq_two_iff (x : Fin 5) : T5a x = 2 ↔ x = 4 := by
  fin_cases x <;> simp only [T5a, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5b_eq_zero_iff (x : Fin 5) : T5b x = 0 ↔ x = 0 := by
  fin_cases x <;> simp only [T5b, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5b_eq_one_iff (x : Fin 5) : T5b x = 1 ↔ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp only [T5b, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5b_eq_two_iff (x : Fin 5) : T5b x = 2 ↔ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp only [T5b, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num

lemma T5b_eq_of_eq_two {a b : Fin 5} (h : T5b a = T5a b) (ha : a = 4) : b = 4 := by
  rw [ha] at h
  have hb : T5a b = 2 := by
    rw [← h]
    rfl
  exact (T5a_eq_two_iff b).mp hb

lemma fin5_ne_of_val_lt {a b : Fin 5} (h : a.val < b.val) : a ≠ b := by
  intro hab
  have hv : a.val = b.val := congrArg Fin.val hab
  exact Nat.lt_irrefl _ (hv ▸ h)

/-- The chain condition for `T` holds only at the identity permutation. -/
lemma T5_chain_iff (σ : Equiv.Perm (Fin 5)) :
    (T5b (σ 0) = T5a (σ 1) ∧ T5b (σ 1) = T5a (σ 2) ∧
        T5b (σ 2) = T5a (σ 3) ∧ T5b (σ 3) = T5a (σ 4)) ↔
      σ = 1 := by
  constructor
  · intro h
    have h4 : σ 4 = 4 := by
      obtain ⟨i, hi⟩ := σ.surjective 4
      fin_cases i
      · have h1 := T5b_eq_of_eq_two h.1 hi
        exact absurd (σ.injective (hi.trans h1.symm)) (fin5_ne_of_val_lt (by norm_num))
      · have h2 := T5b_eq_of_eq_two h.2.1 hi
        exact absurd (σ.injective (hi.trans h2.symm)) (fin5_ne_of_val_lt (by norm_num))
      · have h3 := T5b_eq_of_eq_two h.2.2.1 hi
        exact absurd (σ.injective (hi.trans h3.symm)) (fin5_ne_of_val_lt (by norm_num))
      · have h4' := T5b_eq_of_eq_two h.2.2.2 hi
        exact absurd (σ.injective (hi.trans h4'.symm)) (fin5_ne_of_val_lt (by norm_num))
      · exact hi
    have h3 : σ 3 = 3 := by
      have hstep := h.2.2.2
      rw [h4] at hstep
      have hb : T5b (σ 3) = 2 := hstep.trans (by rfl)
      rcases (T5b_eq_two_iff (σ 3)).mp hb with h34 | h34
      · exact h34
      · exact absurd (σ.injective (h34.trans h4.symm)) (fin5_ne_of_val_lt (by norm_num))
    have h2 : σ 2 = 2 := by
      have hstep := h.2.2.1
      rw [h3] at hstep
      have hb : T5b (σ 2) = 1 := hstep.trans (by rfl)
      rcases (T5b_eq_one_iff (σ 2)).mp hb with h12 | h12
      · exfalso
        have h1 : σ 1 = 0 := by
          have hs := h.2.1
          rw [h12] at hs
          have hb1 : T5b (σ 1) = 0 := hs.trans (by rfl)
          exact (T5b_eq_zero_iff (σ 1)).mp hb1
        have h0 : σ 0 = 2 := by
          generalize hσ0 : σ 0 = v
          fin_cases v
          · exact absurd (σ.injective (hσ0.trans h1.symm)) (fin5_ne_of_val_lt (by norm_num))
          · exact absurd (σ.injective (hσ0.trans h12.symm)) (fin5_ne_of_val_lt (by norm_num))
          · rfl
          · exact absurd (σ.injective (hσ0.trans h3.symm)) (fin5_ne_of_val_lt (by norm_num))
          · exact absurd (σ.injective (hσ0.trans h4.symm)) (fin5_ne_of_val_lt (by norm_num))
        have hs0 := h.1
        rw [h0, h1] at hs0
        have : (1 : Fin 3) = 0 := hs0
        exact absurd this (by norm_num)
      · exact h12
    have h1 : σ 1 = 1 := by
      have hstep := h.2.1
      rw [h2] at hstep
      have hb : T5b (σ 1) = 1 := hstep.trans (by rfl)
      rcases (T5b_eq_one_iff (σ 1)).mp hb with h12 | h12
      · exact h12
      · exact absurd (σ.injective (h12.trans h2.symm)) (fin5_ne_of_val_lt (by norm_num))
    have h0 : σ 0 = 0 := by
      generalize hσ0 : σ 0 = v
      fin_cases v
      · rfl
      · exact absurd (σ.injective (hσ0.trans h1.symm)) (fin5_ne_of_val_lt (by norm_num))
      · exact absurd (σ.injective (hσ0.trans h2.symm)) (fin5_ne_of_val_lt (by norm_num))
      · exact absurd (σ.injective (hσ0.trans h3.symm)) (fin5_ne_of_val_lt (by norm_num))
      · exact absurd (σ.injective (hσ0.trans h4.symm)) (fin5_ne_of_val_lt (by norm_num))
    apply Equiv.Perm.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro hσ
    subst hσ
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Evaluation at the isolating tuple isolates the coefficient of the identity word. -/
lemma evalP5_T5 (F : Type*) [Field F] (f : P5 F) :
    evalP5 f (T5 F) = f (1 : Equiv.Perm (Fin 5)) • MU (F := F) 0 2 := by
  unfold evalP5
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 5))]
  · rw [wordEval5_T5]
    have hc : T5b ((1 : Equiv.Perm (Fin 5)) 0) = T5a ((1 : Equiv.Perm (Fin 5)) 1) ∧
        T5b ((1 : Equiv.Perm (Fin 5)) 1) = T5a ((1 : Equiv.Perm (Fin 5)) 2) ∧
        T5b ((1 : Equiv.Perm (Fin 5)) 2) = T5a ((1 : Equiv.Perm (Fin 5)) 3) ∧
        T5b ((1 : Equiv.Perm (Fin 5)) 3) = T5a ((1 : Equiv.Perm (Fin 5)) 4) :=
      (T5_chain_iff 1).mpr rfl
    simp only [hc, ite_true]
    rfl
  · intro σ _ hσ
    rw [wordEval5_T5]
    have hfalse : ¬ (T5b (σ 0) = T5a (σ 1) ∧ T5b (σ 1) = T5a (σ 2) ∧
        T5b (σ 2) = T5a (σ 3) ∧ T5b (σ 3) = T5a (σ 4)) :=
      fun h => hσ ((T5_chain_iff σ).mp h)
    simp only [hfalse, ite_false, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

lemma evalP5_relabel_T5 (F : Type*) [Field F] (f : P5 F) (π : Equiv.Perm (Fin 5)) :
    evalP5 f (relabel5 π (T5 F)) = f π • MU (F := F) 0 2 := by
  rw [evalP5_relabel, evalP5_T5, permCoeff5, mul_one]

/-- Support inclusion in degree 5 (P20 Theorem (1)). -/
theorem support_inclusion_P5 (F : Type*) [Field F] (f g : P5 F)
    (hZ : ∀ x : Fin 5 → M3D5 F, evalP5 f x = 0 → evalP5 g x = 0)
    {σ : Equiv.Perm (Fin 5)} (hf : f σ = 0) : g σ = 0 := by
  have hf0 : evalP5 f (relabel5 σ (T5 F)) = 0 := by
    rw [evalP5_relabel_T5, hf, zero_smul]
  have hg0 := hZ _ hf0
  rw [evalP5_relabel_T5] at hg0
  exact MU_smul_eq_zero hg0

/-- Support inclusion for zero-set containment `Z(f) ⊆ Z(g)`. -/
theorem support_inclusion_ZP5 (F : Type*) [Field F] (f g : P5 F)
    (hZ : ZP5 f ⊆ ZP5 g) {σ : Equiv.Perm (Fin 5)} (hf : f σ = 0) : g σ = 0 :=
  support_inclusion_P5 F f g (fun _ hx => hZ hx) hf

/-- `PI_{3,5} = 0` over every field (P20). -/
theorem PI35_eq_bot (F : Type*) [Field F] : PI35 F = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  funext σ
  have h := hf (relabel5 σ (T5 F))
  rw [evalP5_relabel_T5] at h
  exact MU_smul_eq_zero h

/-- Support-size zero rigidity: `f = 0` forces `g = 0`. -/
theorem support_zero_rigidity (F : Type*) [Field F] (g : P5 F)
    (hZ : ZP5 (0 : P5 F) ⊆ ZP5 g) : g = 0 := by
  funext σ
  exact support_inclusion_ZP5 F 0 g hZ (by rfl)

/-- Support-size one rigidity: if `f` is supported in a single word `σ₀`, then
`Z(f) ⊆ Z(g)` forces `g = λ f`. -/
theorem support_one_rigidity (F : Type*) [Field F] (f g : P5 F)
    (hZ : ZP5 f ⊆ ZP5 g) (σ0 : Equiv.Perm (Fin 5))
    (hsupp : ∀ σ : Equiv.Perm (Fin 5), σ ≠ σ0 → f σ = 0) :
    ∃ lam : F, g = lam • f := by
  by_cases h0 : f σ0 = 0
  · have hf0 : f = 0 := by
      funext σ
      by_cases h : σ = σ0
      · rw [h]; exact h0
      · exact hsupp σ h
    have hg0 : g = 0 := by
      funext σ
      exact support_inclusion_ZP5 F f g hZ (by rw [hf0]; rfl)
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact hg0
  · refine ⟨g σ0 / f σ0, ?_⟩
    funext σ
    by_cases h : σ = σ0
    · rw [h]
      rw [Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ (g σ0) h0).symm
    · have hfσ : f σ = 0 := hsupp σ h
      have hgσ : g σ = 0 := support_inclusion_ZP5 F f g hZ hfσ
      rw [hgσ, Pi.smul_apply, smul_eq_mul, hfσ, mul_zero]

end Zpd
