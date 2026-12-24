import Research.Zpd.AffineRankA4Statements

/-!
# Audit reductions for `zpd-affine-rank-a4.tex`

Unconditional restatements of the already-proved lower bounds and affine
fibre lemma, plus the formal implication `lem:upper-41 → cor:upper-41`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-! ## Lemma `lem:affine-fibre` -/

theorem paper_lem_affine_fibre : Statement_lem_affine_fibre (K := K) := by
  intro A hdim c π b hπ
  exact ZpdAffineA3.lem_affine_fibre (K := K) c π hπ
    {x : A.kerMuMat | (x : Mat77 K).rank ≤ 2}
    (by
      change Matrix.rank ((0 : A.kerMuMat) : Mat77 K) ≤ 2
      simp [Matrix.rank_zero])
    b

/-! ## Lemma `lem:lower` in the paper notation -/

lemma flatK4_nonempty (K : Type*) [Field K] :
    (↑(Zpd.A4Lower.flatK4 K) : Set (Mat77 K)).Nonempty := by
  refine ⟨Zpd.A4Lower.baseK4 K, ?_⟩
  simp [Zpd.A4Lower.flatK4]

lemma flatK3_nonempty (K : Type*) [Field K] :
    (↑(Zpd.A4Lower.flatK3 K) : Set (Mat77 K)).Nonempty := by
  refine ⟨Zpd.A4Lower.baseK3 K, ?_⟩
  simp [Zpd.A4Lower.flatK3]

theorem paper_lem_lower : Statement_lem_lower (K := K) := by
  constructor
  · refine ⟨Zpd.A4Lower.flatK3 K, ?_, flatK3_nonempty K,
      Zpd.A4Lower.flatK3_finrank_direction K, ?_⟩
    · intro A hA
      exact Zpd.A4Lower.flatK3_subset_VK3 K hA
    · intro A hA
      exact Zpd.A4Lower.rank_ge_three_of_mem_flatK3 K hA
  · refine ⟨Zpd.A4Lower.flatK4 K, ?_, flatK4_nonempty K,
      Zpd.A4Lower.flatK4_finrank_direction K, ?_⟩
    · intro A hA
      exact Zpd.A4Lower.flatK4_subset_VK4 K hA
    · intro A hA
      exact Zpd.A4Lower.rank_ge_three_of_mem_flatK4 K hA

lemma mValue_bddAbove (V : Submodule K (Mat77 K)) :
    ∃ n, ∀ a ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat77 K),
      (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆ (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧ (S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty ∧
        ZpdAffineRank.AvoidsRankLe2 S ∧
        Module.finrank K S.direction = d}, a ≤ n := by
  refine ⟨49, ?_⟩
  intro a ha
  obtain ⟨S, _hSV, _hne, _hav, hdim⟩ := ha
  rw [← hdim]
  calc Module.finrank K S.direction
      ≤ Module.finrank K (Mat77 K) := Submodule.finrank_le _
    _ = 49 := by simp [Module.finrank_matrix]

lemma le_mValue_of_hasAvoidingFlat (V : Submodule K (Mat77 K)) (d : ℕ)
    (h : HasAvoidingFlat77 (K := K) V d) :
    d ≤ ZpdAffineRank.mValue V := by
  classical
  obtain ⟨S, hSV, hne, hdim, hav⟩ := h
  unfold ZpdAffineRank.mValue
  have hbdd := mValue_bddAbove (K := K) V
  rw [Nat.sSup_def hbdd]
  apply Nat.find_spec hbdd
  exact ⟨S, (fun M hM => hSV M hM), hne, (fun M hM => hav M hM), hdim⟩

theorem paper_m_ge_40_K4 : 40 ≤ paperMA4 (K := K) := by
  rw [paperMA4_eq_mValue_VK4]
  exact le_mValue_of_hasAvoidingFlat (paperVK4 (K := K)) 40 paper_lem_lower.2

theorem paper_m_ge_40_K3 : 40 ≤ paperMA3 (K := K) := by
  rw [paperMA3_eq_mValue_kerA3]
  have hVK : ZpdAffineA3.kerA3 (K := K) = paperVK3 (K := K) := by
    rw [← VK3_A4Lower_eq_kerA3]
    rfl
  rw [hVK]
  exact le_mValue_of_hasAvoidingFlat (paperVK3 (K := K)) 40 paper_lem_lower.1

/-! ## Dimension of the full kernel spaces -/

lemma finrank_paperVK4 : Module.finrank K (paperVK4 (K := K)) = 44 :=
  Zpd.A4Lower.finrank_VK4 (K := K)

lemma finrank_paperVK3 : Module.finrank K (paperVK3 (K := K)) = 44 :=
  Zpd.A4Lower.finrank_VK3 K

/-! ## Existence of intermediate-dimensional submodules -/

lemma exists_submodule_finrank_eq_of_le {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] (D : Submodule K M) {r : ℕ}
    (hr : r ≤ Module.finrank K D) :
    ∃ D' : Submodule K M,
      D' ≤ D ∧ Module.finrank K D' = r := by
  classical
  let b : Module.Basis (Fin (Module.finrank K D)) K D := Module.finBasis K D
  let f : Fin r → Fin (Module.finrank K D) := fun i => ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  let v : Fin r → D := fun i => b (f i)
  have hliD : LinearIndependent K v :=
    b.linearIndependent.comp f (fun i j h => by
      have hv : i.1 = j.1 := by
        have := congrArg Fin.val h
        simpa [f] using this
      exact Fin.ext hv)
  have hliM : LinearIndependent K (fun i : Fin r => (v i : M)) := by
    have h := hliD.map' (Submodule.subtype D) (by
      rw [LinearMap.ker_eq_bot]
      exact Subtype.val_injective)
    simpa [Function.comp_def, v] using h
  let D' : Submodule K M :=
    Submodule.span K (Set.range (fun i : Fin r => (v i : M)))
  refine ⟨D', ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  · rw [finrank_span_eq_card hliM]
    simp

lemma exists_affine_codim_two_subspace_of_dim_ge
    (V : Submodule K (Mat77 K)) (hV : Module.finrank K V = 44)
    (S : AffineSubspace K (Mat77 K)) (hSV : AffContained S V)
    (hne : (↑S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty)
    (havoid : AffAvoidsRankLe2 S)
    (hdim : 42 ≤ Module.finrank K S.direction) :
    ∃ S' : AffineSubspace K (Mat77 K),
      AffContained S' V ∧ AffCodim V S' = 2 ∧ AffAvoidsRankLe2 S' := by
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨D', hD'le, hD'dim⟩ :=
    exists_submodule_finrank_eq_of_le (K := K) S.direction (r := 42) hdim
  let S' : AffineSubspace K (Mat77 K) := AffineSubspace.mk' p D'
  refine ⟨S', ?_, ?_, ?_⟩
  · intro x hx
    have hxD' : x -ᵥ p ∈ D' := by
      simpa [S'] using hx
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hSV x hxS
  · unfold AffCodim
    rw [AffineSubspace.direction_mk']
    rw [hV, hD'dim]
  · intro x hx
    have hxD' : x -ᵥ p ∈ D' := by
      simpa [S'] using hx
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact havoid x hxS

/-- A general dimension lemma: no codimension-two avoiding affine subspace in
a 44-dimensional matrix space implies `mValue ≤ 41`. -/
lemma mValue_le_of_no_codim2 (V : Submodule K (Mat77 K))
    (hV : Module.finrank K V = 44) (hno : NoCodim2Avoiding (K := K) V) :
    ZpdAffineRank.mValue V ≤ 41 := by
  classical
  unfold ZpdAffineRank.mValue
  have hbound : ∀ d ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat77 K),
      (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆ (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧ (S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty ∧
        ZpdAffineRank.AvoidsRankLe2 S ∧
        Module.finrank K S.direction = d}, d ≤ 41 := by
    intro d hd
    by_contra hle
    have h42 : 42 ≤ d := by omega
    obtain ⟨S, hSV, hne, havoid, hdim⟩ := hd
    have hSV' : AffContained S V := fun x hx => hSV hx
    have hdim' : 42 ≤ Module.finrank K S.direction := by omega
    obtain ⟨S', hS'V, hcodim, havoid'⟩ :=
      exists_affine_codim_two_subspace_of_dim_ge V hV S hSV' hne havoid hdim'
    exact hno S' hS'V hcodim havoid'
  have hbdd : ∃ n, ∀ a ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat77 K),
      (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆ (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧ (S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty ∧
        ZpdAffineRank.AvoidsRankLe2 S ∧
        Module.finrank K S.direction = d}, a ≤ n := ⟨41, hbound⟩
  rw [Nat.sSup_def hbdd]
  exact Nat.find_le hbound

/-- Corollary `cor:upper-41` from Lemma `lem:upper-41`. -/
theorem paper_cor_upper_41_of_lem_upper_41
    (h : Statement_lem_upper_41 (K := K)) : Statement_cor_upper_41 (K := K) := by
  constructor
  · rw [paperMA3_eq_mValue_kerA3]
    have hVK : ZpdAffineA3.kerA3 (K := K) = paperVK3 (K := K) := by
      rw [← VK3_A4Lower_eq_kerA3]
      rfl
    rw [hVK]
    exact mValue_le_of_no_codim2 (paperVK3 (K := K)) finrank_paperVK3 h.1
  · rw [paperMA4_eq_mValue_VK4]
    exact mValue_le_of_no_codim2 (paperVK4 (K := K)) finrank_paperVK4 h.2

end ZpdPaperAudit
