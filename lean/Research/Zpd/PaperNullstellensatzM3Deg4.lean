import Research.Zpd.MultilinearNullstellensatzM3Deg4
import Research.Zpd.PaperNullstellensatzM2

open Research.Zpd

/-!
# Paper wrapper: `zpd-nullstellensatz-m3-d4.tex`

Paper-facing declarations for "The Degree-Four Multilinear Nullstellensatz
for `M_3(F)`" (P59).  The degree-four rigidity theorem and all its supporting
lemmas live in `Research.Zpd.MultilinearNullstellensatzM3Deg4`; the general
threshold construction `Goodd`, `N_ge_four` lives in
`Research.Zpd.PaperNullstellensatzM2`.

This module adds the remaining paper-facing items:

* `paper_lem_scalar_cancel` — Lemma `lem:scalar-cancel` (scalar cancellation
  for a nonzero matrix);
* `paper_cor_recall_n4` — recalled Corollary `cor:recall-n4` (`N(d) ≥ 4`),
  wrapping the programme-library theorem `PaperM2.paper_cor_all_d_n4`;
* `N_ge_five` — the threshold condition `∀ m < 5, Goodd F d m`, the exact
  analogue of `PaperM2.N_ge_four`;
* `paper_cor_n3_lower_degree_four` — degree `m = 4` input of
  `cor:n3-lower`, derived from `P4d_three_nullstellensatz_ZP4d` with `h = 0`;
* `paper_cor_n3_lower` — Corollary `cor:n3-lower`: for every field `F`,
  `N(3) ≥ 5`.
-/

open scoped BigOperators
open Matrix

namespace Zpd
namespace PaperM3D4

/-! ## Lemma `lem:scalar-cancel` -/

/-- Lemma `lem:scalar-cancel`: if `V ∈ M_3(F)` is a nonzero matrix and
`a ∈ F` satisfies `a • V = 0`, then `a = 0`.

The proof follows the paper: pick an entry `(r, s)` of `V`.  The `(r, s)`
entry of `a • V` is `a * V r s`, which is zero; since `a ≠ 0` is assumed for
contradiction, `V r s = 0` for every `r, s`, contradicting `V ≠ 0`. -/
theorem paper_lem_scalar_cancel {F : Type*} [Field F] {V : M3 F}
    (hV : V ≠ 0) {a : F} (h : a • V = 0) : a = 0 := by
  by_contra ha
  apply hV
  ext r s
  have hentry : (a • V) r s = 0 := by
    rw [h]
    simp only [Matrix.zero_apply]
  rw [Matrix.smul_apply, smul_eq_mul] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left ha

/-! ## Recalled Corollary `cor:recall-n4` -/

/-- Recalled Corollary `cor:recall-n4`: for every field `F` and every
`d ≥ 2`, `N(d) ≥ 4`.  This is the programme-library theorem
`Zpd.PaperM2.paper_cor_all_d_n4` (from the degree-three paper), restated
here in the paper-facing namespace. -/
theorem paper_cor_recall_n4 (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    PaperM2.N_ge_four F d :=
  PaperM2.paper_cor_all_d_n4 F hd

/-! ## Threshold condition `N(d) ≥ 5` and Corollary `cor:n3-lower` -/

/-- `N(d) ≥ 5` is the condition that the multilinear Nullstellensatz holds
at every degree `m` with `1 ≤ m < 5`.  This is the exact analogue of
`PaperM2.N_ge_four`, which encodes `N(d) ≥ 4` as `∀ m < 4, Goodd F d m`. -/
def N_ge_five (F : Type*) [Field F] (d : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < 5 → PaperM2.Goodd F d m

/-- Compatibility of the general multilinear word evaluation `evalPm` with
the degree-four evaluation `evalP4d` used in
`MultilinearNullstellensatzM3Deg4`.

Both sum over `σ : Equiv.Perm (Fin 4)` and differ only in the parenthesization
of the four factors: `wordProd 4` is right-associated, while `evalP4d` uses
the left-associated product.  Associativity of matrix multiplication makes
them equal. -/
lemma wordEvalPm_four (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) :
    PaperM2.wordEvalPm F 4 3 σ x =
      x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) := by
  unfold PaperM2.wordEvalPm
  simp only [PaperM2.wordProd_succ, PaperM2.wordProd_zero, mul_assoc, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rfl

lemma evalPm4_eq_evalP4d (F : Type*) [Field F]
    (f : PaperM2.Pm F 4) (x : Fin 4 → M3 F) :
    PaperM2.evalPm F 4 3 f x = evalP4d 3 f x := by
  unfold PaperM2.evalPm evalP4d
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [wordEvalPm_four F σ x]

/-- Degree-four input of Corollary `cor:n3-lower`: the general threshold
predicate `PaperM2.Goodd F 3 4` holds for every field `F`.

The proof translates zero-set inclusion for `evalPm` into zero-set inclusion
for `evalP4d`, applies the degree-four rigidity theorem
`P4d_three_nullstellensatz_ZP4d` to obtain `g = lam • f`, and takes the
identity correction `h = 0`. -/
theorem paper_cor_n3_lower_degree_four (F : Type*) [Field F] :
    PaperM2.Goodd F 3 4 := by
  intro f g hZ
  have hZ' : ZP4d 3 f ⊆ ZP4d 3 g := by
    intro x hx
    change evalP4d 3 f x = 0 at hx
    have hx' : x ∈ PaperM2.ZPm F 4 3 f := by
      change PaperM2.evalPm F 4 3 f x = 0
      rw [evalPm4_eq_evalP4d]
      exact hx
    have hy : x ∈ PaperM2.ZPm F 4 3 g := hZ hx'
    change PaperM2.evalPm F 4 3 g x = 0 at hy
    rw [evalPm4_eq_evalP4d] at hy
    exact hy
  obtain ⟨lam, hlam⟩ := P4d_three_nullstellensatz_ZP4d F f g hZ'
  refine ⟨lam, 0, ?_, ?_⟩
  · -- `0` is a polynomial identity on `M_3(F)` at degree four.
    intro x
    unfold PaperM2.evalPm
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  · -- `g = lam • f + 0`.
    rw [hlam, add_zero]

/-- Corollary `cor:n3-lower`: for every field `F` we have `N(3) ≥ 5`.

The degrees `m = 1, 2, 3` come from the recalled bound `N(3) ≥ 4`
(`PaperM2.paper_cor_all_d_n4`, encoded by `PaperM2.N_ge_four`), and the degree
`m = 4` case is `paper_cor_n3_lower_degree_four`, proved from the
degree-four rigidity theorem with `h = 0`. -/
theorem paper_cor_n3_lower (F : Type*) [Field F] : N_ge_five F 3 := by
  intro m hm1 hm5
  have h4 : PaperM2.N_ge_four F 3 :=
    PaperM2.paper_cor_all_d_n4 F (d := 3) (by norm_num)
  interval_cases m
  · exact h4 1 (by norm_num) (by norm_num)
  · exact h4 2 (by norm_num) (by norm_num)
  · exact h4 3 (by norm_num) (by norm_num)
  · exact paper_cor_n3_lower_degree_four F

end PaperM3D4
end Zpd
