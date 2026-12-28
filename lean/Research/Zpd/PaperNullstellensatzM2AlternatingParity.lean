import Research.Zpd.PaperNullstellensatzM2MixedRankScalar

/-!
# Alternating minimal balanced sets and the split-two certificate

If `T` and its complement both isolate one word, their membership patterns
alternate along that word.  Consequently `T` is one of the two endpoint parity
covers, not an arbitrary intermediate parity cover.  We package this sharper
information into the P128 split-two residual certificate.  The remaining gap
is unchanged; this is an exact structural reduction of that case.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.AlternatingParity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.SupportedParityPath

variable {F : Type*} [Field F]

/-- A balanced set and its complement cannot both isolate a word unless the
set is an endpoint parity cover.  Indeed, after writing it as `parityCover σ k`,
an intermediate `k` would make the two positions `2k-1` and `2k` both belong
to the set, leaving an adjacent pair disjoint from its complement. -/
theorem eq_parityCover_zero_or_of_isolates_compl
    {q : ℕ} {σ : Equiv.Perm (Fin (2 * q))} {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ) :
    T = parityCover σ 0 ∨ T = parityCover σ q := by
  obtain ⟨k, hk, hTk⟩ := eq_parityCover_of_positionCover_of_card σ
    (positionCover_of_isolates hTisol) hTcard
  by_cases hk0 : k = 0
  · left
    simpa only [hk0] using hTk
  by_cases hkq : k = q
  · right
    simpa only [hkq] using hTk
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hklt : k < q := Nat.lt_of_le_of_ne hk hkq
  let i : Fin (2 * q) := ⟨2 * k - 1, by omega⟩
  have hi : i.val + 1 < 2 * q := by
    dsimp only [i]
    exact by omega
  have hcov := positionCover_of_isolates hTCisol i hi
  have hleft : σ i ∈ parityCover (q := q) σ k := by
    rw [mem_parityCover_iff]
    left
    dsimp only [i]
    exact by omega
  have hright : σ ⟨i.val + 1, hi⟩ ∈ parityCover (q := q) σ k := by
    rw [mem_parityCover_iff]
    right
    dsimp only [i]
    exact by omega
  rw [hTk] at hcov
  rcases hcov with hl | hr
  · exact ((Finset.mem_compl.mp hl) hleft).elim
  · exact ((Finset.mem_compl.mp hr) hright).elim

/-- The canonical balanced minimal-complement witness, sharpened by the
endpoint parity-cover alternative. -/
theorem exists_isolates_compl_parityEndpoint_of_minimalDetected_balanced
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hTmin : MinimalDetected α T) :
    ∃ σ : Equiv.Perm (Fin (2 * q)), Isolates T σ ∧ Isolates Tᶜ σ ∧
      partSum α T σ ≠ 0 ∧ partSum α Tᶜ σ ≠ 0 ∧
      (T = parityCover σ 0 ∨ T = parityCover σ q) := by
  obtain ⟨σ, hTisol, hTCisol, hTsum, hTCsum⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      hTcard hTmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
  have hend := eq_parityCover_zero_or_of_isolates_compl hTcard hTisol hTCisol
  exact ⟨σ, hTisol, hTCisol, hTsum, hTCsum, hend⟩

/-- P128's exact split-two equality certificate with one additional conclusion:
the minimal balanced set is an endpoint parity cover of the certified word.
All the original residual, run-cover, isolation, cardinality, and detection
fields are retained. -/
theorem exists_splitTwo_equality_certificate_of_scalar_ne_parityEndpoint
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ σ : Equiv.Perm (Fin 10),
      (A ∩ T).card = 2 ∧ α σ ≠ 0 ∧ residual α β lamA σ ≠ 0 ∧
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      Isolates (A ∪ T) σ ∧ (A ∪ T).card = 7 ∧
      Detected (residual α β lamA) (A ∪ T) ∧
      (T = parityCover (q := 5) σ 0 ∨ T = parityCover (q := 5) σ 5) := by
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (Zpd.PaperM2.MixedRankScalar.scalar_eq_of_card_inter_ne_two
      hP hAmin hTmin hAcard hTcard hnot hA hT)
  obtain ⟨σ, hTisol, hTCisol, hTsum, hTCsum, hend⟩ :=
    exists_isolates_compl_parityEndpoint_of_minimalDetected_balanced
      (q := 5) (α := α) (T := T) hTcard hTmin
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTsum
    exact hTsum
  have hβσ : β σ = lamT * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  have hres : residual α β lamA σ ≠ 0 := by
    change β σ - lamA * α σ ≠ 0
    rw [hβσ]
    apply sub_ne_zero.mpr
    intro heq
    exact hne (mul_right_cancel₀ hασ heq).symm
  have hoddLe := Zpd.PaperM2.RunGap.oddGapCount_add_four_le_card_of_residual_apply_ne_zero
    (q := 5) hP hAmin.1 hA hres
  rw [hAcard] at hoddLe
  have hodd : oddGapCount A σ = 0 := by omega
  have hboundGe := Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
    hP hAmin.1 hA hres
  have hboundLe := runCoverBound_le_parity σ A
  rw [hAcard] at hboundLe
  have hbound : runCoverBound σ A = 7 := by omega
  have hUnionIsol : Isolates (A ∪ T) σ :=
    hTisol.mono (Finset.subset_union_right : T ⊆ A ∪ T)
  have hUnionCard : (A ∪ T).card = 7 := by
    have hc := Finset.card_union_add_card_inter A T
    rw [hAcard, hTcard, hinter] at hc
    exact by omega
  have hUnionDet : Detected (residual α β lamA) (A ∪ T) := by
    refine ⟨σ, ?_⟩
    rw [partSum_of_singleton _ hUnionIsol]
    exact hres
  exact ⟨σ, hinter, hασ, hres, hbound, hodd, hUnionIsol, hUnionCard,
    hUnionDet, hend⟩

end Zpd.PaperM2.AlternatingParity
