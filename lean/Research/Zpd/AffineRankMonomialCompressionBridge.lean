import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialCompressionF2

/-!
# Paper-level Item 15 (`lem:compression`)

`AffineRankMonomialCompressionF2.compression_BMat_pair` handles the span of
two `5 × 2` matrices.  This module derives the paper statement for every
subspace `W` of dimension at most two.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

lemma bmat_mono {W₁ W₂ : Submodule F2 (Mat52 F2)} (h : W₁ ≤ W₂) :
    BMat W₁ ⊆ BMat W₂ := by
  intro L hL
  rcases hL with ⟨hLplane, w, hw, hwne, horth⟩
  exact ⟨hLplane, w, h hw, hwne, horth⟩

/-- A two-plane in `F₂^5` exists (used when `W = ⊥`). -/
lemma exists_plane2 : ∃ V : Submodule F2 V5, IsPlane2 V := by
  obtain ⟨p, q, hp, hq, hpq, _⟩ := ZpdAffineRank.MonomialS2.exists_plane_witness 0 0
  exact ⟨Submodule.span F2 ({p, q} : Set V5), ZpdAffineRank.MonomialS2.isPlane2_span_pair hp hq hpq⟩

lemma bMat_bot_eq_empty : BMat (⊥ : Submodule F2 (Mat52 F2)) = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, w, hw, hwne, _⟩
  rw [Submodule.mem_bot] at hw
  exact hwne hw

/-- Any subspace of `M_{5×2}(F₂)` of dimension at most two is contained in the
span of two of its elements. -/
lemma exists_pair_span {W : Submodule F2 (Mat52 F2)}
    (hW : Module.finrank F2 W ≤ 2) :
    ∃ M1 M2 : Mat52 F2, W ≤ Submodule.span F2 ({M1, M2} : Set (Mat52 F2)) := by
  classical
  by_cases h0 : Module.finrank F2 W = 0
  · refine ⟨0, 0, ?_⟩
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    intro w hw
    rw [hWbot, Submodule.mem_bot] at hw
    rw [hw]
    exact Submodule.zero_mem _
  · have hcases : Module.finrank F2 W = 1 ∨ Module.finrank F2 W = 2 := by
      interval_cases Module.finrank F2 W <;> simp_all
    rcases hcases with h1 | h2
    · -- dimension 1
      have hnebot : W ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at h1
        norm_num at h1
      obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
      refine ⟨v, v, ?_⟩
      intro w hw
      have hvneW : (⟨v, hvW⟩ : W) ≠ 0 := by
        intro hEq
        exact hvne (congrArg Subtype.val hEq)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hvneW ⟨w, hw⟩
      have hc' : w = c • v := by
        have hval := congrArg Subtype.val hc
        simpa using hval.symm
      rw [hc']
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Set.mem_insert _ _
    · -- dimension 2
      haveI : FiniteDimensional F2 W :=
        Module.finite_of_finrank_pos (by rw [h2]; norm_num)
      let b := Module.finBasis F2 W
      let e : Fin (Module.finrank F2 W) ≃ Fin 2 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, h2])
      let b2 : Module.Basis (Fin 2) F2 W := b.reindex e
      refine ⟨(b2 0).1, (b2 1).1, ?_⟩
      intro w hw
      let wW : W := ⟨w, hw⟩
      have hsum := b2.sum_repr wW
      have hrepr : wW = b2.repr wW 0 • b2 0 + b2.repr wW 1 • b2 1 :=
        hsum.symm.trans (Fin.sum_univ_two (fun i => b2.repr wW i • b2 i))
      have hval := congrArg Subtype.val hrepr
      change w = b2.repr wW 0 • (b2 0).1 + b2.repr wW 1 • (b2 1).1 at hval
      rw [hval]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Set.mem_insert _ _
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- Item 15 (`lem:compression`) for all subspaces of dimension at most two. -/
theorem paper_lem_compression : PaperCompressionStatement := by
  intro W hW
  by_cases hbot : W = ⊥
  · obtain ⟨V, hV⟩ := exists_plane2
    refine ⟨V, hV, ?_⟩
    rw [hbot, bMat_bot_eq_empty]
    exact Set.empty_subset _
  · obtain ⟨M1, M2, hspan⟩ := exists_pair_span hW
    obtain ⟨V, hV, hsub⟩ := ZpdAffineRank.MonomialS2.compression_BMat_pair M1 M2
    refine ⟨V, hV, ?_⟩
    exact Set.Subset.trans (bmat_mono hspan) hsub

end Monomial
end ZpdAffineRank
