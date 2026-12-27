import Research.Zpd.FzpdM2Char3Coord
import Research.Zpd.FzpdM2PositiveOdd
import Research.Zpd.FzpdF4Arithmetic

/-!
# Assembly of the characteristic-three positivity argument

The certified word-space equality feeds the existing Theorem B diagonal-slice
argument.  A good zero eliminates the two remaining trace forms.  The final
ledger theorem is parameterized by the independent `ZMod 3` census, which is
the only case not covered by a nonroot of `t³ - t`.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2
open Zpd.FzpdM2.TheoremB
-- Import the canonical coefficient transport across ring equivalences.
open Zpd.FzpdM2.F4Arithmetic.F4

variable {F : Type*} [Field F] [CharP F 3]

/-- A field of characteristic three cannot also have characteristic two. -/
lemma not_charP2_of_charP3 : ¬ CharP F 2 := by
  -- Keep the characteristic-three witness explicit before assuming characteristic two.
  have h3 : CharP F 3 := inferInstance
  intro h2
  have h23 : 2 = 3 := CharP.eq F h2 h3
  norm_num at h23

/-- Theorem B's diagonal-slice bound follows from any proof that the
universal-zero annihilator is the word space. -/
lemma theoremB_bound_of_V2sub (hchar2 : ¬ CharP F 2)
    (hV : V2sub F = WordSpace3 F) {α : P3c F} (hα : α ≠ 0)
    (hrank : rf3 α = 4) :
    (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔ Submodule.span F {TplusForm (F := F), TminusForm (F := F)} := by
  intro φ hφ
  have hdecomp : WordSpace3 F =
      Submodule.span F {TplusForm, TminusForm} ⊔ W2space F :=
    ((Zpd.FzpdM2.WordSpace.paper_word_space F).2.1 hchar2).1
  have hzero : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0 :=
    (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
  obtain ⟨lam, mu, S, hS, hrepr⟩ :=
    exists_combinedForm_of_zeroPres hV hdecomp hzero
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_charP2 hchar2
  have hI : Ialpha F α = Submodule.span F {α} := Ialpha_eq_span_of_rf4 hα hrank
  obtain ⟨S0, hS0, hEq⟩ := exists_common_traceless_matrix hα hS h2 (by
    intro X hX
    refine (mem_span_singleton_iff_vec α (contractionVector S X)).mp ?_
    rw [← hI]
    exact contractionVector_mem_Ialpha_of_traceM_zero hα h2 hzero hrepr hS hX)
  rw [hrepr]
  exact combinedForm_mem_sup lam mu hEq

/-- A rank-four form is positive when the universal-zero annihilator is the
word space.  This is the good-zero half of the Theorem B consequence,
specialized to the bound proved above. -/
lemma isFZPD3_of_rf4_of_V2sub (hchar2 : ¬ CharP F 2)
    (hV : V2sub F = WordSpace3 F) {α : P3c F} (hα : α ≠ 0)
    (hrank : rf3 α = 4) : IsFZPD3 α := by
  have hgood := exists_good_zero hchar2 hα
  have hB := theoremB_bound_of_V2sub hchar2 hV hα hrank
  have hnon : ¬ (Cplus α = 0 ∧ Cminus α = 0) := by
    intro h
    have h3 := (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).1 h
    have h34 : (3 : ℕ) = 4 := h3.symm.trans hrank
    norm_num at h34
  have hcoann : (Ef (coeffP3 α)).dualCoannihilator ≤ Uf (coeffP3 α) := by
    intro φ hφ
    have hsum := hB hφ
    obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp hsum
    obtain ⟨lam, mu, htrace⟩ := Submodule.mem_span_pair.mp ht
    have hzero := (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
    obtain ⟨a, b, c, hz, hpq⟩ := hgood
    have hxz : evalMap (coeffP3 α) ![a, b, c] = 0 := by
      rw [Zpd.FZPDM2.M7.evalMap_eq_toML3,
        Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
      exact hz
    have hφx : φ ![a, b, c] = 0 := hzero _ hxz
    have hux : u ![a, b, c] = 0 := apply_eq_zero_of_mem_Uf hu hxz
    have htx : t ![a, b, c] = 0 := by
      have hsumx := congrArg (fun g : WGen F 3 => g ![a, b, c]) hut
      simpa only [MultilinearMap.add_apply, hux, hφx, zero_add] using hsumx
    rw [← htrace] at htx
    have hl0 : lam * traceM (a * b * c) + mu * traceM (a * c * b) = 0 := by
      simpa only [TplusForm_apply, TminusForm_apply, MultilinearMap.add_apply,
        MultilinearMap.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] using htx
    have hC0 : Cplus α * traceM (a * b * c) +
        Cminus α * traceM (a * c * b) = 0 := by
      have htrace0 := trace_evalMap α ![a, b, c]
      rw [hxz] at htrace0
      simpa only [traceM, Matrix.zero_apply, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] using htrace0.symm
    have hpq' : traceM (a * b * c) ≠ 0 ∨ traceM (a * c * b) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hpq (Prod.ext h.1 h.2)
    obtain ⟨k, hlam, hmu⟩ := proportional_of_common_nonzero_zero
      (show Cplus α ≠ 0 ∨ Cminus α ≠ 0 by
        by_contra h
        push_neg at h
        exact hnon ⟨h.1, h.2⟩) hpq' hC0 hl0
    have htU : t ∈ Uf (coeffP3 α) := by
      rw [← htrace]
      have heq : lam • (TplusForm (F := F)) + mu • (TminusForm (F := F)) =
          k • (traceLM F).compMultilinearMap (evalMap (coeffP3 α)) := by
        apply MultilinearMap.ext
        intro x
        simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply,
          TplusForm_apply, TminusForm_apply, traceLM_apply, smul_eq_mul]
        rw [hlam, hmu]
        change k * Cplus α * traceM (x 0 * x 1 * x 2) +
          k * Cminus α * traceM (x 0 * x 2 * x 1) =
            k * traceM (evalMap (coeffP3 α) x)
        linear_combination -k * (trace_evalMap α x)
      rw [heq]
      apply Submodule.smul_mem
      rw [Uf_eq_range]
      exact ⟨traceLM F, rfl⟩
    rw [← hut]
    exact Submodule.add_mem _ hu htU
  rw [Zpd.FZPDM2.M7.isFZPD3_iff_toML3]
  intro φ hzero
  have hmem := (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mpr hzero
  have hu := hcoann hmem
  rw [Uf_eq_range] at hu
  obtain ⟨τ, rfl⟩ := hu
  exact ⟨τ, fun _ => rfl⟩

/-- Every nonzero form is positive over a characteristic-three field with a
parameter for which `t³ - t` is nonzero. -/
lemma isFZPD3_of_q_ne (t : F) (ht : t ^ 3 - t ≠ 0)
    {α : P3c F} (hα : α ≠ 0) : IsFZPD3 α := by
  have hchar2 : ¬ CharP F 2 := not_charP2_of_charP3 (F := F)
  by_cases hT : Cplus α = 0 ∧ Cminus α = 0
  · exact Zpd.FZPDM2.TraceZeroOdd.paper_prop_trace_zero_odd F hchar2 α
      (Zpd.FzpdM2.PositiveOdd.memT_of_cyclic_sums_eq_zero hT) hα
  · have hrank : rf3 α = 4 :=
      (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).2 hT
    exact isFZPD3_of_rf4_of_V2sub hchar2
      (V2sub_eq_wordSpace_of_q_ne t ht) hα hrank

/-- Factorization of the root polynomial in any commutative ring. -/
lemma cube_sub_factor (t : F) : t ^ 3 - t = t * (t - 1) * (t + 1) := by
  ring

/-- A root of `t³ - t` is one of `0`, `1`, or `-1`. -/
lemma root_eq_zero_or_one_or_neg_one {t : F} (ht : t ^ 3 - t = 0) :
    t = 0 ∨ t = 1 ∨ t = -1 := by
  rw [cube_sub_factor] at ht
  rcases mul_eq_zero.mp ht with hleft | hright
  · rcases mul_eq_zero.mp hleft with ht0 | ht1
    · exact Or.inl ht0
    · exact Or.inr (Or.inl (sub_eq_zero.mp ht1))
  · exact Or.inr (Or.inr (by linear_combination hright))

/-- If the field is not of cardinality three, some parameter is not a root of
`t³ - t`.  Otherwise all elements would be the three distinct roots. -/
lemma exists_q_ne_of_card_ne_three (hcard : Nat.card F ≠ 3) :
    ∃ t : F, t ^ 3 - t ≠ 0 := by
  by_cases h : ∃ t : F, t ^ 3 - t ≠ 0
  · exact h
  · have hall : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
      intro x
      apply root_eq_zero_or_one_or_neg_one
      by_contra hx
      exact h ⟨x, hx⟩
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h0n : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
    letI : Fact (2 < 3) := ⟨by norm_num⟩
    have h1n : (1 : F) ≠ -1 := (CharP.neg_one_ne_one (R := F) 3).symm
    have huniv : (Set.univ : Set F) = {0, 1, -1} := by
      apply Set.Subset.antisymm
      · intro x _
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hall x
      · exact Set.subset_univ _
    have hn : (Set.univ : Set F).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨0, 1, -1, h01, h0n, h1n, huniv⟩
    have hc : Nat.card F = 3 := by
      rw [← Set.ncard_univ F]
      exact hn
    exact (hcard hc).elim

/-- The complete characteristic-three ledger statement follows from the
extension-field argument and a separately supplied positivity proof over `ZMod 3`. -/
theorem statement_char3_all_of_zmod3
    (hsmall : ∀ α : P3c (ZMod 3), α ≠ 0 → IsFZPD3 α) :
    Statement_char3_all := by
  intro F _field _char3 α hα
  by_cases hc : Nat.card F = 3
  · have hpos : 0 < Nat.card F := by rw [hc]; norm_num
    letI : Finite F := (Nat.card_pos_iff.mp hpos).2
    letI : Fintype F := Fintype.ofFinite F
    have hcard' : Fintype.card F = 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact hc
    let e : ZMod 3 ≃+* F := ZMod.ringEquiv F hcard'
    -- Transport the form along the inverse equivalence and use the canonical map API.
    let β : P3c (ZMod 3) := mapP3c e.symm α
    have hβ : β ≠ 0 := (mapP3c_ne_zero_iff e.symm α).mpr hα
    have hβpos : IsFZPD3 β := hsmall β hβ
    have hposIff : IsFZPD3 α ↔ IsFZPD3 β := (isFZPD3_mapP3c_iff e.symm α).symm
    exact hposIff.mpr hβpos
  · obtain ⟨t, ht⟩ := exists_q_ne_of_card_ne_three (F := F) hc
    exact isFZPD3_of_q_ne t ht hα

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.theoremB_bound_of_V2sub
#print axioms Zpd.FzpdM2.Char3Cert.isFZPD3_of_rf4_of_V2sub
#print axioms Zpd.FzpdM2.Char3Cert.isFZPD3_of_q_ne
#print axioms Zpd.FzpdM2.Char3Cert.exists_q_ne_of_card_ne_three
#print axioms Zpd.FzpdM2.Char3Cert.statement_char3_all_of_zmod3
