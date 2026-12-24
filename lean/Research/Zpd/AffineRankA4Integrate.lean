import Research.Zpd.AffineRankA4Reductions
import Research.Zpd.AffineRankA4Fibre
import Research.Zpd.AffineRankA4TwoSpace
import Research.Zpd.AffineRankA4Determinants
import Research.Zpd.AffineRankK3Data

/-!
# Integration of proved components into the paper's statements

This file wraps the rank-one fibre lemma and the K3/K4 rank-one bases and
outside-line bounds in the exact paper notation, and prepares the proof of
`prop:no-s2` from those components.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-! ## Lemma `lem:rank-one-fibre` -/

theorem paper_lem_rank_one_fibre : Statement_lem_rank_one_fibre (K := K) := by
  intro m hm l1 l2 hind t
  obtain ⟨M, hrank, h1, h2⟩ :=
    Zpd.A4Paper.rank_one_fibre (K := K) (m := m) hm l1 l2 hind (t 0) (t 1)
  exact ⟨M, hrank, h1, h2⟩

/-! ## Lemma `lem:rank-one-bases`: rank-one spanning part -/

theorem paper_lem_rank_one_bases_core :
    ((∀ k : Fin 23,
        K3Basis (K := K) k ∈ paperK3 (K := K) ∧
          (K3Basis (K := K) k).rank = 1) ∧
      Submodule.span K (Set.range (K3Basis (K := K))) = paperK3 (K := K)) ∧
    ((∀ k : Fin 16,
        ZpdAffineRankA4.K4Basis (K := K) k ∈ paperK4 (K := K) ∧
          (ZpdAffineRankA4.K4Basis (K := K) k).rank = 1) ∧
      Submodule.span K (Set.range (ZpdAffineRankA4.K4Basis (K := K))) =
          paperK4 (K := K)) := by
  constructor
  · simpa [paperK3, K3Basis] using
      ZpdAffineA3.K3Data.rank_one_bases_K3 (K := K)
  · simpa [paperK4] using
      ZpdAffineRankA4.rank_one_bases_K4 (K := K)

/-- Lemma `lem:rank-one-bases` with both the spanning statements and the
coordinate determinants `-1` (K3) and `1` (K4). -/
theorem paper_lem_rank_one_bases : Statement_lem_rank_one_bases (K := K) := by
  rcases paper_lem_rank_one_bases_core (K := K) with ⟨⟨h3mem, h3span⟩, ⟨h4mem, h4span⟩⟩
  refine ⟨⟨h3mem, h3span, ?_⟩, ⟨h4mem, h4span, ?_⟩⟩
  · exact Zpd.A4Paper.coordMatrix_K3_det K
  · exact Zpd.A4Paper.coordMatrix_K4_det K

/-! ## Lemma `lem:outside-line` -/

theorem paper_lem_outside_line : Statement_lem_outside_line (K := K) := by
  constructor
  · intro v0 hv0
    have hspan : outsideSpanK3 (K := K) v0 =
        ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0 := rfl
    rw [hspan]
    exact ZpdAffineA3.K3Data.outside_line_K3 (K := K) v0 hv0
  · intro v0 hv0
    exact ZpdAffineRankA4.outside_line_K4 (K := K) v0 hv0

/-! ## Decomposition `V = K_i ⊕ U` for `K_4` and `K_3` -/

/-- The block projection of a `7 × 7` matrix keeping columns `< q`. -/
def blockPart (q : ℕ) (M : Mat77 K) : Mat77 K :=
  Matrix.of fun i j => if (j : ℕ) < q then M i j else 0

/-- The border projection of a `7 × 7` matrix keeping columns `≥ q`. -/
def borderPart (q : ℕ) (M : Mat77 K) : Mat77 K :=
  Matrix.of fun i j => if (j : ℕ) < q then 0 else M i j

lemma blockPart_add_borderPart (q : ℕ) (M : Mat77 K) :
    blockPart q M + borderPart q M = M := by
  ext i j
  by_cases h : (j : ℕ) < q <;> simp [blockPart, borderPart, h]

lemma blockPart3_mem_VK4 {M : Mat77 K} (hM : M ∈ paperVK4 (K := K)) :
    blockPart 3 M ∈ Zpd.A4Lower.VK4 (K := K) := by
  have hVK : M ∈ Zpd.A4Lower.VK4 (K := K) := hM
  rw [Zpd.A4Lower.mem_VK4_iff] at hVK ⊢
  obtain ⟨h00, h10, h20, h30, h40⟩ := hVK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [blockPart] using h00
  · simpa [blockPart] using h10
  · simpa [blockPart] using h20
  · simpa [blockPart] using h30
  · simpa [blockPart] using h40

lemma blockPart3_mem_block4 {M : Mat77 K} (hM : M ∈ paperVK4 (K := K)) :
    blockPart 3 M ∈ block4 (K := K) := by
  rw [block4, Zpd.A4Lower.K4Block, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · exact blockPart3_mem_VK4 hM
  · rw [LinearMap.mem_ker]
    ext q
    have hq : ¬ ((q.2.1 + 3 : ℕ) < 3) := by omega
    simp [Zpd.A4Lower.border4LM, blockPart, hq]

lemma borderPart3_mem_border4 (M : Mat77 K) :
    borderPart 3 M ∈ border4 (K := K) := by
  intro i j hj
  simp [borderPart, hj]

lemma VK4_eq_block4_sup_border4 :
    paperVK4 (K := K) = block4 (K := K) ⊔ border4 (K := K) := by
  apply le_antisymm
  · intro M hM
    have hsum : blockPart 3 M + borderPart 3 M = M := blockPart_add_borderPart 3 M
    rw [← hsum]
    exact Submodule.add_mem_sup (blockPart3_mem_block4 hM) (borderPart3_mem_border4 M)
  · exact sup_le block4_le_VK4 border4_le_VK4

lemma blockPart4_mem_VK3 {M : Mat77 K} (hM : M ∈ paperVK3 (K := K)) :
    blockPart 4 M ∈ Zpd.A4Lower.VK3 K := by
  have hVK : M ∈ Zpd.A4Lower.VK3 K := hM
  rw [Zpd.A4Lower.mem_VK3_iff] at hVK ⊢
  obtain ⟨h00, h10, h43, h20, h30⟩ := hVK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [blockPart] using h00
  · simpa [blockPart] using h10
  · simpa [blockPart] using h43
  · simpa [blockPart] using h20
  · simpa [blockPart] using h30

lemma blockPart4_mem_block3 {M : Mat77 K} (hM : M ∈ paperVK3 (K := K)) :
    blockPart 4 M ∈ block3 (K := K) := by
  rw [block3, Zpd.A4Lower.K3Block, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · exact blockPart4_mem_VK3 hM
  · rw [LinearMap.mem_ker]
    ext q
    have hq : ¬ ((q.2.1 + 4 : ℕ) < 4) := by omega
    simp [Zpd.A4Lower.border3LM, blockPart, hq]

lemma borderPart4_mem_border3 (M : Mat77 K) :
    borderPart 4 M ∈ border3 (K := K) := by
  intro i j hj
  simp [borderPart, hj]

lemma VK3_eq_block3_sup_border3 :
    paperVK3 (K := K) = block3 (K := K) ⊔ border3 (K := K) := by
  apply le_antisymm
  · intro M hM
    have hsum : blockPart 4 M + borderPart 4 M = M := blockPart_add_borderPart 4 M
    rw [← hsum]
    exact Submodule.add_mem_sup (blockPart4_mem_block3 hM) (borderPart4_mem_border3 M)
  · exact sup_le block3_le_VK3 border3_le_VK3


/-- Lemma `lem:rank-one-two-space` in the exact statement ledger. -/
theorem paper_lem_rank_one_two_space : Statement_lem_rank_one_two_space (K := K) := by
  intro U hdim hhit
  have hhit' : ∀ u : Fin 2 → K, u ≠ 0 →
      ∃ a : Fin 4 → K, a ≠ 0 ∧ ZpdAffineRankA4.outer a u ∈ U := by
    intro u hu
    have hne : U ⊓ PLine2 (K := K) u ≠ ⊥ := hhit u hu
    obtain ⟨M, hMU, hMne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨hMU', hMP⟩ := Submodule.mem_inf.mp hMU
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hMP
    refine ⟨a, ?_, ?_⟩
    · intro ha0
      apply hMne
      rw [← ha]
      ext i j
      simp [vecMulVecRight, ha0]
    · change (vecMulVecRight (K := K) u) a ∈ U
      rw [ha]
      exact hMU'
  obtain ⟨a0, ha0, hU⟩ := Zpd.A4Paper.rank_one_two_space U hdim hhit'
  refine ⟨a0, ha0, ?_⟩
  apply le_antisymm
  · intro M hM
    obtain ⟨u, rfl⟩ := (hU M).mp hM
    exact LinearMap.mem_range.mpr ⟨u, rfl⟩
  · rintro M ⟨u, hu⟩
    exact (hU M).mpr ⟨u, hu.symm⟩

end ZpdPaperAudit
