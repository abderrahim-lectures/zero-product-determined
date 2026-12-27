import Research.Zpd.PaperNullstellensatzM2

/-!
# Matrix-unit trail and update core

Extracted from P102 member m7 `smy3chcur/m7/TranspositionFull.lean`.
Only the declarations needed by the staircase pencil development are retained.
-/

open scoped BigOperators
open Matrix
open Classical

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

namespace Zpd
namespace PaperM2

noncomputable section

/-! ## Matrix units -/

/-- The matrix unit `e_{a,b}` in `M_d(F)`. -/
def mu (F : Type*) [Field F] (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) F :=
  Matrix.single a b 1

lemma mu_apply (F : Type*) [Field F] {d : ℕ} (a b i j : Fin d) :
    mu F d a b i j = if a = i ∧ b = j then 1 else 0 := rfl

@[simp] lemma mu_apply_same (F : Type*) [Field F] {d : ℕ} (a b : Fin d) :
    mu F d a b a b = 1 := by
  simp [mu]

lemma mu_mul (F : Type*) [Field F] {d : ℕ} (a b c e : Fin d) :
    mu F d a b * mu F d c e = if b = c then mu F d a e else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mu_apply, Matrix.zero_apply]
  by_cases h : b = c
  · rw [if_pos h]
    subst h
    rw [Finset.sum_eq_single b]
    · by_cases h1 : a = i <;> by_cases h2 : e = j <;> simp [h1, h2, mu]
    · intro k _ hk
      have hkb : ¬ (b = k) := fun hh => hk hh.symm
      simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkb : b = k
    · subst hkb
      have hcb : ¬ (c = b) := fun hh => h hh.symm
      simp [hcb]
    · simp [hkb]

lemma mu_ne_zero (F : Type*) [Field F] {d : ℕ} (a b : Fin d) :
    mu F d a b ≠ 0 := by
  intro h
  have := congrFun (congrFun h a) b
  simpa using this

lemma smul_mu_eq_zero (F : Type*) [Field F] {d : ℕ} {a b : Fin d} {c : F}
    (h : c • mu F d a b = 0) : c = 0 := by
  have := congrFun (congrFun h a) b
  simpa [mu] using this

/-! ## Iterated products of matrix units -/

/-- Ordered product of `m` matrix units `e_{a k, b k}` (`k < m`).  It is nonzero
exactly when the sequence is a contiguous trail (`b k = a (k+1)`), and then it
equals `e_{a 0, b (m-1)}`. -/
lemma wordProd_mu (F : Type*) [Field F] {d : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → ∀ (a b : ℕ → Fin d),
      wordProd m (fun i : Fin m => mu F d (a i.val) (b i.val)) =
        if (∀ i, i + 1 < m → b i = a (i + 1)) then
          mu F d (a 0) (b (m - 1))
        else 0 := by
  intro m
  induction m with
  | zero => intro hm; exact absurd hm (Nat.not_succ_le_zero 0)
  | succ n ih =>
    intro hn a b
    rcases n with _ | k
    · -- m = 1
      have hy : wordProd 1 (fun i : Fin 1 => mu F d (a i.val) (b i.val)) =
          mu F d (a 0) (b 0) := by
        rw [wordProd_succ 0]
        exact mul_one _
      rw [hy]
      have hcond : (∀ i, i + 1 < 1 → b i = a (i + 1)) := by
        intro i hi
        exact absurd (Nat.lt_one_iff.mp hi) (Nat.succ_ne_zero i)
      rw [if_pos hcond]
    · -- m = k + 2
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le k))
        (fun i => a (i + 1)) (fun i => b (i + 1))
      have hstep : wordProd (k + 2) (fun i : Fin (k + 2) => mu F d (a i.val) (b i.val))
          = mu F d (a 0) (b 0) *
            wordProd (k + 1) (fun i : Fin (k + 1) =>
              mu F d (a (i.val + 1)) (b (i.val + 1))) := by
        rw [wordProd_succ (k + 1) (fun i : Fin (k + 1 + 1) =>
          mu F d (a i.val) (b i.val))]
        have hfun : (fun i : Fin (k + 1) =>
              mu F d (a i.succ.val) (b i.succ.val))
            = (fun i : Fin (k + 1) => mu F d (a (i.val + 1)) (b (i.val + 1))) := by
          funext i
          simp only [Fin.succ]
        rw [hfun]
        rfl
      rw [hstep]
      have hshift : wordProd (k + 1) (fun i : Fin (k + 1) =>
            mu F d (a (i.val + 1)) (b (i.val + 1)))
          = if (∀ i, i + 1 < k + 1 → b (i + 1) = a (i + 1 + 1)) then
              mu F d (a (0 + 1)) (b ((k + 1) - 1 + 1)) else 0 := by
        simpa using ih'
      rw [hshift]
      by_cases hC' : (∀ i, i + 1 < k + 1 → b (i + 1) = a (i + 1 + 1))
      · rw [if_pos hC']
        have hmul := mu_mul F (a 0) (b 0) (a (0 + 1)) (b ((k + 1) - 1 + 1))
        rw [hmul]
        by_cases h0 : b 0 = a (0 + 1)
        · rw [if_pos h0]
          have hC : (∀ i, i + 1 < k + 2 → b i = a (i + 1)) := by
            intro i hi
            cases i with
            | zero => simpa using h0
            | succ j =>
              have hj : j + 1 < k + 1 := Nat.lt_of_succ_lt_succ
                (show j + 1 + 1 < k + 1 + 1 from hi)
              have := hC' j hj
              simpa [Nat.add_assoc] using this
          rw [if_pos hC]
          apply congrArg (fun j : ℕ => mu F d (a 0) (b j))
          rw [Nat.succ_sub_one, Nat.add_sub_cancel]
        · rw [if_neg h0]
          have hC : ¬ (∀ i, i + 1 < k + 2 → b i = a (i + 1)) := by
            intro hC
            exact h0 (by simpa using hC 0 (Nat.succ_lt_succ (Nat.zero_lt_succ k)))
          rw [if_neg hC]
      · rw [if_neg hC']
        rw [mul_zero]
        have hC : ¬ (∀ i, i + 1 < k + 2 → b i = a (i + 1)) := by
          intro hC
          apply hC'
          intro i hi
          have := hC (i + 1) (Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc] using this
        rw [if_neg hC]


/-! ## Trail criterion for permutations of matrix units -/

/-- Trail criterion, permutation form: evaluating a permutation-reindexed sequence
of matrix units. -/
lemma wordEvalPm_mu_trail (F : Type*) [Field F] {d : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (p q : Fin m → Fin d) (σ : Equiv.Perm (Fin m)) :
    wordEvalPm F m d σ (fun i => mu F d (p i) (q i)) =
      if (∀ j : Fin m, ∀ hj : j.val + 1 < m, q (σ j) = p (σ ⟨j.val + 1, hj⟩)) then
        mu F d (p (σ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩))
          (q (σ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) else 0 := by
  set a : ℕ → Fin d := fun k => if hk : k < m then p (σ ⟨k, hk⟩) else p (σ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩) with ha
  set b : ℕ → Fin d := fun k => if hk : k < m then q (σ ⟨k, hk⟩) else q (σ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩) with hb
  have hfun : (fun i : Fin m => mu F d (p (σ i)) (q (σ i)))
      = (fun i : Fin m => mu F d (a i.val) (b i.val)) := by
    funext i
    have hi : i.val < m := i.isLt
    simp only [ha, hb, dif_pos hi]
  rw [show wordEvalPm F m d σ (fun i => mu F d (p i) (q i))
      = wordProd m (fun i : Fin m => mu F d (p (σ i)) (q (σ i))) from rfl]
  rw [hfun]
  rw [wordProd_mu F m hm a b]
  have hcond : (∀ i, i + 1 < m → b i = a (i + 1))
      ↔ (∀ j : Fin m, ∀ hj : j.val + 1 < m, q (σ j) = p (σ ⟨j.val + 1, hj⟩)) := by
    constructor
    · intro H j hj
      have h1 := H j.val hj
      have hj' : j.val < m := Nat.lt_trans (Nat.lt_succ_self j.val) hj
      have hj2 : j.val + 1 < m := hj
      simp only [ha, hb, dif_pos hj', dif_pos hj2] at h1
      exact h1
    · intro H i hi
      have him : i < m := Nat.lt_trans (Nat.lt_succ_self i) hi
      simp only [ha, hb, dif_pos him, dif_pos hi]
      exact H ⟨i, him⟩ hi
  by_cases hC : (∀ j : Fin m, ∀ hj : j.val + 1 < m, q (σ j) = p (σ ⟨j.val + 1, hj⟩))
  · rw [if_pos (hcond.mpr hC), if_pos hC]
    have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have h0 : a 0 = p (σ ⟨0, hm0⟩) := by
      rw [ha]
      simp only [dif_pos hm0]
    have hlastlt : m - 1 < m := Nat.sub_lt hm Nat.zero_lt_one
    have hlast : b (m - 1) = q (σ ⟨m - 1, hlastlt⟩) := by
      rw [hb]
      simp only [dif_pos hlastlt]
    rw [h0, hlast]
  · rw [if_neg (fun h => hC (hcond.mp h)), if_neg hC]

variable {F : Type*} [Field F]

/-! ## Elementary update lemmas for `wordProd` -/

section Updates

variable {d : ℕ}

/-- Updating a function at `0` after a `Fin.succ` does nothing. -/
lemma update_zero_comp (m : ℕ)
    (f : Fin (m + 1) → Matrix (Fin d) (Fin d) F) (X : Matrix (Fin d) (Fin d) F) :
    (fun i : Fin m => Function.update f 0 X i.succ) = fun i : Fin m => f i.succ := by
  funext i
  rw [Function.update_apply, if_neg (Fin.succ_ne_zero i)]

/-- Updating at `u.succ` commutes with `Fin.succ` on the domain. -/
lemma update_succ_comp (m : ℕ)
    (f : Fin (m + 1) → Matrix (Fin d) (Fin d) F) (u : Fin m)
    (X : Matrix (Fin d) (Fin d) F) :
    (fun i : Fin m => Function.update f u.succ X i.succ) =
      Function.update (fun i : Fin m => f i.succ) u X := by
  funext i
  rw [Function.update_apply, Function.update_apply]
  by_cases hi : i = u
  · subst hi; rw [if_pos rfl, if_pos rfl]
  · have hs : i.succ ≠ u.succ := by
      intro h
      have hv : i.val + 1 = u.val + 1 := congrArg Fin.val h
      exact hi (Fin.ext (Nat.succ.inj hv))
    rw [if_neg hi, if_neg hs]

/-- `wordProd` is additive in one coordinate. -/
lemma wordProd_update_add (m : ℕ) :
    ∀ (f : Fin m → Matrix (Fin d) (Fin d) F) (u : Fin m)
      (A B : Matrix (Fin d) (Fin d) F),
      wordProd m (Function.update f u (A + B)) =
        wordProd m (Function.update f u A) +
          wordProd m (Function.update f u B) := by
  induction m with
  | zero =>
      intro f u
      exact Fin.elim0 u
  | succ m ih =>
      intro f u A B
      induction u using Fin.cases with
      | zero =>
          rw [wordProd_succ, wordProd_succ, wordProd_succ]
          rw [Function.update_self, Function.update_self, Function.update_self]
          rw [update_zero_comp m, update_zero_comp m, update_zero_comp m]
          rw [add_mul]
      | succ u =>
          rw [wordProd_succ, wordProd_succ, wordProd_succ]
          have h0 : (Function.update f u.succ (A + B)) 0 = f 0 := by
            rw [Function.update_apply, if_neg (Ne.symm (Fin.succ_ne_zero u))]
          have h0A : (Function.update f u.succ A) 0 = f 0 := by
            rw [Function.update_apply, if_neg (Ne.symm (Fin.succ_ne_zero u))]
          have h0B : (Function.update f u.succ B) 0 = f 0 := by
            rw [Function.update_apply, if_neg (Ne.symm (Fin.succ_ne_zero u))]
          rw [h0, h0A, h0B]
          rw [update_succ_comp m, update_succ_comp m, update_succ_comp m]
          rw [ih (fun i => f i.succ) u A B]
          rw [mul_add]

/-- `wordProd` is scalar-linear in one coordinate. -/
lemma wordProd_update_smul (m : ℕ) :
    ∀ (f : Fin m → Matrix (Fin d) (Fin d) F) (u : Fin m)
      (c : F) (X : Matrix (Fin d) (Fin d) F),
      wordProd m (Function.update f u (c • X)) =
        c • wordProd m (Function.update f u X) := by
  induction m with
  | zero =>
      intro f u
      exact Fin.elim0 u
  | succ m ih =>
      intro f u c X
      induction u using Fin.cases with
      | zero =>
          rw [wordProd_succ, wordProd_succ]
          rw [Function.update_self, Function.update_self]
          rw [update_zero_comp m, update_zero_comp m]
          rw [smul_mul_assoc]
      | succ u =>
          rw [wordProd_succ, wordProd_succ]
          have h0 : (Function.update f u.succ (c • X)) 0 = f 0 := by
            rw [Function.update_apply, if_neg (Ne.symm (Fin.succ_ne_zero u))]
          have h0X : (Function.update f u.succ X) 0 = f 0 := by
            rw [Function.update_apply, if_neg (Ne.symm (Fin.succ_ne_zero u))]
          rw [h0, h0X]
          rw [update_succ_comp m, update_succ_comp m]
          rw [ih (fun i => f i.succ) u c X]
          rw [mul_smul_comm]

/-- Updates at two distinct coordinates commute. -/
lemma update_comm (m : ℕ) (f : Fin m → Matrix (Fin d) (Fin d) F) {u v : Fin m}
    (huv : u ≠ v) (X Y : Matrix (Fin d) (Fin d) F) :
    Function.update (Function.update f u X) v Y =
      Function.update (Function.update f v Y) u X := by
  funext t
  simp only [Function.update_apply]
  by_cases htu : t = u
  · rw [htu]
    simp only [if_pos rfl, if_neg huv]
  · by_cases htv : t = v
    · rw [htv]
      simp only [if_pos rfl, if_neg (Ne.symm huv)]
    · rw [if_neg htv, if_neg htu, if_neg htv, if_neg htu]

/-- Composition of an update with a permutation. -/
lemma comp_update {α : Type*} (m : ℕ) (f : Fin m → α) (π : Equiv.Perm (Fin m))
    (p : Fin m) (X : α) :
    (Function.update f p X) ∘ π = Function.update (f ∘ π) (π.symm p) X := by
  funext t
  rw [Function.comp_apply, Function.update_apply, Function.update_apply]
  by_cases ht : t = π.symm p
  · subst ht
    rw [if_pos rfl]
    have hp : π (π.symm p) = p := by simp
    rw [hp, if_pos rfl]
  · have hp : π t ≠ p := by
      intro hpp
      apply ht
      apply π.injective
      rw [hpp, Equiv.apply_symm_apply]
    rw [if_neg ht, if_neg hp]
    rfl

end Updates
end
end PaperM2
end Zpd
