import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2
import Research.Zpd.FzpdM2Deg3

/-!
# Explicit-witness layer for low-degree `f`-zpd forms on `M₂(F)`

This file develops the "negative direction" of the paper
*Low-Degree f-Zero-Product-Determined Forms on M₂(F)* by
explicit algebraic witnesses, independently of any finite enumeration.

Contents
* scalar-multiplication invariance of `IsFZPDGen` / `IsFZPD3`;
* transfer of the characteristic-two family `α(t)` from the `FzpdM2Char2`
  convention to the ledger convention `char2Alpha`, giving
  `not_isFZPD3_char2Alpha : ¬ IsFZPD3 (char2Alpha t)`;
* the negative direction of the Lie plane theorem: `¬ IsFZPD3 (lieAlpha a b)`
  when `a, b, a + b` are all nonzero in characteristic two;
* the negative direction of the trace-zero/enumeration clause for `α(t)`;
* `thm:zero-trace-pair` (i): `(I, I, I)` is a zero with trace pair `(2, 2)`.
-/

open scoped BigOperators
open Matrix
open Zpd
open Zpd.FZPDM2
open Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FZPDM2.Witness

variable {F : Type*} [Field F]

/-! ## 1. Scalar-multiplication invariance of the `f`-zpd property

Multiplying a multilinear form by a nonzero scalar does not change its zero
set, nor the space `U_f = {τ ∘ f}`, hence it does not change the `f`-zpd
property.  The proof is a direct transport of the linear functional `τ`. -/

section Scaling

variable {m : ℕ}

lemma evalMap_smul_fun (c : F) (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap (c • f) x = c • evalMap f x := by
  simp only [evalMap_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma isFZPDGen_smul_iff {c : F} (hc : c ≠ 0) (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen (c • f) ↔ IsFZPDGen f := by
  constructor
  · -- From a `c • f`-zpd structure deduce an `f`-zpd structure.
    intro h φ hφ
    have hz : ∀ x : Fin m → M2 F, evalMap (c • f) x = 0 → φ x = 0 := by
      intro x hx
      apply hφ x
      rw [evalMap_smul_fun] at hx
      exact (smul_eq_zero.mp hx).resolve_left hc
    obtain ⟨τ, hτ⟩ := h φ hz
    refine ⟨c • τ, fun x => ?_⟩
    rw [hτ x, evalMap_smul_fun]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · -- Conversely transport an `f`-zpd structure to `c • f`.
    intro h φ hφ
    have hz : ∀ x : Fin m → M2 F, evalMap f x = 0 → φ x = 0 := by
      intro x hx
      apply hφ x
      rw [evalMap_smul_fun, hx, smul_zero]
    obtain ⟨τ, hτ⟩ := h φ hz
    refine ⟨c⁻¹ • τ, fun x => ?_⟩
    rw [hτ x, evalMap_smul_fun]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma coeffP3_smul (c : F) (α : P3c F) : coeffP3 (c • α) = c • coeffP3 α := by
  funext σ
  rfl

/-- `IsFZPD3` is invariant under multiplication of the coefficient vector by a
nonzero scalar. -/
theorem isFZPD3_smul_iff {c : F} (hc : c ≠ 0) (α : P3c F) :
    IsFZPD3 (c • α) ↔ IsFZPD3 α := by
  rw [IsFZPD3, coeffP3_smul, isFZPDGen_smul_iff hc]

end Scaling

/-! ## 2. The characteristic-two family in the ledger convention

The file `FzpdM2Char2` uses the permutation order
`perm3 = (123, 213, 132, 312, 231, 321)` while the ledger `P3c` uses the
lexicographic paper order `(123, 132, 213, 231, 312, 321)`.  The bridge is
`coeffP3 (char2Alpha t) = alphaT (1 + t)` in characteristic two, because in
that order `1 + (1 + t) = t`. -/

section Char2Family

/-- Indices of `perm3` inside the `Zpd.w` enumeration: `perm3 i = w (perm3w i)`. -/
def perm3w : Fin 6 → Fin 6 := ![0, 5, 1, 2, 4, 3]

lemma w_perm3w (i : Fin 6) : Zpd.w (perm3w i) = Zpd.FZPDM2.perm3 i := by
  fin_cases i <;> apply Equiv.ext <;> intro j <;> fin_cases j <;>
    simp [Zpd.w, Zpd.permOf, perm3w, Zpd.FZPDM2.perm3, Zpd.pv1, Zpd.pv2, Zpd.pv3,
      Zpd.pv4, Zpd.pv5, Zpd.pv6, Equiv.swap_apply_left]

lemma coeffP3_char2Alpha [CharP F 2] (t : F) :
    coeffP3 (char2Alpha t) = alphaT (1 + t) := by
  funext σ
  obtain ⟨i, rfl⟩ := Zpd.FZPDM2.perm3_bijective.2 σ
  have hsymm : Zpd.w.symm (Zpd.FZPDM2.perm3 i) = perm3w i := by
    rw [← w_perm3w i, Equiv.symm_apply_apply]
  have hsymm2 : perm3Equiv.symm (Zpd.FZPDM2.perm3 i) = i := by
    rw [← perm3Equiv_apply i, Equiv.symm_apply_apply]
  simp only [coeffP3, hsymm, char2Alpha, alphaT, mkP3, hsymm2]
  fin_cases i <;>
    simp [perm3w, lexPos3] <;>
    ring_nf <;> reduce_mod_char!

/-- The ledger's `char2Alpha t` is not `f`-zpd in characteristic two for
`t ∉ {0, 1}` (paper `thm:char2-family`). -/
theorem not_isFZPD3_char2Alpha [CharP F 2] (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ IsFZPD3 (char2Alpha t) := by
  have h0 : (1 + t) ≠ 0 := by
    rw [add_comm]
    exact one_add_ne_zero_of_ne_one ht1
  have h1 : (1 + t) ≠ 1 := by
    intro h
    apply ht0
    have h' : t + 1 = (0 : F) + 1 := by
      rw [add_comm]; simpa using h
    exact add_right_cancel h'
  rw [IsFZPD3, coeffP3_char2Alpha]
  exact char2_family_not_fzpd (1 + t) h0 h1

end Char2Family

/-! ## 3. The Lie plane: negative direction of `thm:lie-plane`

In characteristic two, a Lie-plane point `lieAlpha a b = α(a,b)` with `a ≠ 0`
is the scalar multiple `a • α(a⁻¹ b)` of the characteristic-two family, so
`thm:char2-family` plus scaling invariance gives failure whenever
`a, b, a + b` are all nonzero. -/

section LiePlane

lemma lieAlpha_eq_smul_char2Alpha {a b : F} (ha : a ≠ 0) :
    lieAlpha a b = a • char2Alpha (a⁻¹ * b) := by
  funext i
  fin_cases i <;> simp [lieAlpha, char2Alpha, smul_eq_mul] <;> field_simp <;> ring

/-- Negative direction of `thm:lie-plane`: in characteristic two, if
`a, b, a + b` are all nonzero then `α(a, b)` is not `f`-zpd. -/
theorem not_isFZPD3_lieAlpha [CharP F 2] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    ¬ IsFZPD3 (lieAlpha a b) := by
  rw [lieAlpha_eq_smul_char2Alpha ha, isFZPD3_smul_iff ha]
  apply not_isFZPD3_char2Alpha
  · exact mul_ne_zero (inv_ne_zero ha) hb
  · intro h
    -- `a⁻¹ * b = 1` forces `b = a`, hence `a + b = 2a = 0` in characteristic 2.
    have hb_eq : b = a := by
      have h2 := congrArg (fun x : F => a * x) h
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_one] at h2
      exact h2
    apply hab
    rw [hb_eq]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hsum : a + a = (2 : F) * a := by ring
    rw [hsum, h2, zero_mul]

/-- Statement-level form of the negative direction of `thm:lie-plane`. -/
theorem lie_plane_negative_direction :
    ∀ (F : Type*) [Field F] [CharP F 2] (a b : F),
      a ≠ 0 → b ≠ 0 → a + b ≠ 0 → ¬ IsFZPD3 (lieAlpha (F := F) a b) := by
  intro F _ _ a b ha hb hab
  exact not_isFZPD3_lieAlpha ha hb hab

/-- Negative direction of `prop:trace-zero-char2`: a nonzero scalar multiple of
`char2Alpha t`, `t ∉ {0, 1}`, is not `f`-zpd in characteristic two. -/
theorem not_isFZPD3_of_eq_smul_char2Alpha [CharP F 2] {α : P3c F} {t c : F}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hc : c ≠ 0) (hα : α = c • char2Alpha t) :
    ¬ IsFZPD3 α := by
  rw [hα, isFZPD3_smul_iff hc]
  exact not_isFZPD3_char2Alpha t ht0 ht1

end LiePlane

/-! ## 4. `thm:zero-trace-pair` (i): the triple `(I, I, I)` in odd characteristic

When the coefficient sum `S = sum3 α` vanishes and `char F ≠ 2`, the triple
`(1, 1, 1)` is a zero of `f_α` because every word evaluates to `1`, and its
cyclic trace pair is `(2, 2) ≠ (0, 0)`. -/

section ZeroTracePair

/-- Evaluating a ternary form at `(1, 1, 1)` gives the coefficient sum times `1`. -/
lemma eval3_all_one (α : P3c F) :
    eval3 α (fun _ : Fin 3 => (1 : M2 F)) = sum3 α • (1 : M2 F) := by
  rw [eval3_eq_sum]
  have hw : ∀ i : Fin 6,
      Zpd.wordEval F (Zpd.w i) (fun _ : Fin 3 => (1 : M2 F)) = 1 := by
    intro i
    simp [Zpd.wordEval]
  simp only [hw]
  rw [← Finset.sum_smul]
  congr 1
  rw [sum3, Fin.sum_univ_six, Fin.sum_univ_six]
  simp [lexPos3]
  ring

lemma eval3At_one_one_one (α : P3c F) :
    eval3At α 1 1 1 = sum3 α • (1 : M2 F) := by
  rw [eval3At]
  have h : (![1, 1, 1] : Fin 3 → M2 F) = fun _ => 1 := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact eval3_all_one α

lemma tracePair_one_one_one :
    tracePair (1 : M2 F) (1 : M2 F) (1 : M2 F) = (2, 2) := by
  apply Prod.ext
  · simp [tracePair, traceM]
    norm_num
  · simp [tracePair, traceM]
    norm_num

/-- `thm:zero-trace-pair` (i): if `S = 0` and `char F ≠ 2`, then `(1, 1, 1)` is
a zero of `f_α` and its cyclic trace pair is `(2, 2)`. -/
theorem zero_trace_pair_of_sum_zero (α : P3c F) (hsum : sum3 α = 0)
    (_hchar : ¬ CharP F 2) :
    eval3At α (1 : M2 F) (1 : M2 F) (1 : M2 F) = 0 ∧
      tracePair (1 : M2 F) (1 : M2 F) (1 : M2 F) = (2, 2) := by
  refine ⟨?_, tracePair_one_one_one⟩
  rw [eval3At_one_one_one, hsum, zero_smul]

/-- In odd characteristic the cyclic trace pair `(2, 2)` is nonzero. -/
lemma tracePair_one_one_one_ne_zero (hchar : ¬ CharP F 2) :
    tracePair (1 : M2 F) (1 : M2 F) (1 : M2 F) ≠ (0, 0) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    exact hchar ((CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 2)).mpr h)
  rw [tracePair_one_one_one]
  intro h
  exact h2 (Prod.mk.inj h).1

end ZeroTracePair

end Zpd.FZPDM2.Witness
