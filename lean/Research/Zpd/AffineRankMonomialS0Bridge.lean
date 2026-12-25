import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialS0Reduction
import Research.Zpd.AffineRankMonomialCodim2Proof
import Research.Zpd.AffineRankMonomialStratum0KSpace

/-!
# Paper-level bridges for the stratum `s = 0`

This module connects the `s = 0` development in
`AffineRankMonomialS0Reduction` (definitions `Kills`, `IsThreeSpace`,
`AffinePlaneCorners`, `NoAffinePlaneCover`, `StratumS0`, `IsS0Affine`) with
the paper wrapper `PaperAffineRankMonomial` (`KillsKLambda`,
`AffinePlaneOfFour`, `NoAffinePlaneCoverStatement`, `PaperS0ReductionStatement`).

It proves Item 12 (`lem:s0-reduction`) unconditionally, and reduces Item 13
(`prop:monomial-s0`) and `StratumExclusion 0` to the finite-geometry assertion
`NoAffinePlaneCover`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-! ## Converting the `s = 0` definitions -/

lemma kills_iff_killsKLambda (φ : Module.Dual F2 (KSpace F2))
    (Lam : Submodule F2 V5) :
    Kills φ Lam ↔ KillsKLambda φ Lam := by
  unfold Kills KillsKLambda
  rfl

lemma isThreeSpace_iff (Lam : Submodule F2 V5) :
    IsThreeSpace Lam ↔ Module.finrank F2 Lam = 3 :=
  Iff.rfl

lemma affinePlaneCorners_iff (a b c d : Module.Dual F2 (KSpace F2)) :
    AffinePlaneCorners a b c d ↔ AffinePlaneOfFour a b c d := by
  unfold AffinePlaneCorners AffinePlaneCornersGen AffinePlaneOfFour
  rfl

lemma noAffinePlaneCover_iff :
    NoAffinePlaneCover ↔ NoAffinePlaneCoverStatement := by
  unfold NoAffinePlaneCover NoAffinePlaneCoverStatement
  constructor
  · intro h a b c d hc
    rcases h a b c d ((affinePlaneCorners_iff a b c d).mpr hc) with
      ⟨Lam, hLam, hnot⟩
    refine ⟨Lam, hLam, ?_⟩
    rwa [← kills_iff_killsKLambda a Lam, ← kills_iff_killsKLambda b Lam,
      ← kills_iff_killsKLambda c Lam, ← kills_iff_killsKLambda d Lam]
  · intro h a b c d hc
    rcases h a b c d ((affinePlaneCorners_iff a b c d).mp hc) with
      ⟨Lam, hLam, hnot⟩
    refine ⟨Lam, hLam, ?_⟩
    rwa [kills_iff_killsKLambda a Lam, kills_iff_killsKLambda b Lam,
      kills_iff_killsKLambda c Lam, kills_iff_killsKLambda d Lam]

/-! ## A quotient presentation for a codimension-three affine subspace of `K_S` -/

/-- From a nonempty affine subspace `T` of `K_S` with direction of dimension
`17` one obtains a surjective linear map `π : K_S → F₂³` whose fibre over
`b = π p` is exactly `T`. -/
lemma exists_quotient_presentation_kspace
    (T : AffineSubspace F2 (KSpace F2))
    (hne : (↑T : Set (KSpace F2)).Nonempty)
    (hdim : Module.finrank F2 T.direction = 17) :
    ∃ (π : KSpace F2 →ₗ[F2] (Fin 3 → F2)) (p : KSpace F2),
      p ∈ T ∧ Function.Surjective π ∧
      (∀ C : KSpace F2, π C = π p ↔ C ∈ T) := by
  classical
  let D : Submodule F2 (KSpace F2) := T.direction
  have hDfin : Module.finrank F2 D = 17 := hdim
  have hquot := Submodule.finrank_quotient_add_finrank D
  rw [finrank_KSpace, hDfin] at hquot
  have hqfin : Module.finrank F2 (KSpace F2 ⧸ D) = 3 := by
    have h3 : Module.finrank F2 (KSpace F2 ⧸ D) + 17 = 3 + 17 := by
      rw [hquot]
    exact Nat.add_right_cancel h3
  let eQ : (KSpace F2 ⧸ D) ≃ₗ[F2] (Fin 3 → F2) :=
    LinearEquiv.ofFinrankEq (KSpace F2 ⧸ D) (Fin 3 → F2) (by
      rw [hqfin, Module.finrank_fin_fun])
  let π : KSpace F2 →ₗ[F2] (Fin 3 → F2) := eQ.toLinearMap.comp (Submodule.mkQ D)
  have hπsurj : Function.Surjective π := eQ.surjective.comp (Submodule.mkQ_surjective D)
  have hπker : ∀ C : KSpace F2, π C = 0 ↔ C ∈ D := by
    intro C
    constructor
    · intro hC
      have hz : eQ (Submodule.mkQ D C) = 0 := hC
      have hmk0 : Submodule.mkQ D C = 0 := by
        apply eQ.injective
        rw [hz, map_zero]
      exact (Submodule.Quotient.mk_eq_zero D).mp hmk0
    · intro hC
      have hmk0 : Submodule.mkQ D C = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hC
      change eQ (Submodule.mkQ D C) = 0
      rw [hmk0, map_zero]
  obtain ⟨p, hpT⟩ := hne
  refine ⟨π, p, hpT, hπsurj, ?_⟩
  intro C
  constructor
  · intro hC
    have hsub : C - p ∈ D := by
      have hz : π (C - p) = 0 := by rw [map_sub, hC, sub_self]
      exact (hπker (C - p)).mp hz
    have hsub' : C -ᵥ p ∈ T.direction := by
      change C - p ∈ T.direction at hsub
      exact hsub
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpT C).mp hsub'
  · intro hCT
    have hmem : C -ᵥ p ∈ T.direction :=
      AffineSubspace.vsub_mem_direction hCT hpT
    have hsub : C - p ∈ D := hmem
    have hz : π (C - p) = 0 := (hπker (C - p)).mpr hsub
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

/-- If `T` is nonempty of direction dimension `17` and contains no matrix of
rank at most two, then in the quotient presentation `b = π p` is nonzero. -/
lemma quotient_base_ne_zero_of_avoid
    (T : AffineSubspace F2 (KSpace F2))
    (hne : (↑T : Set (KSpace F2)).Nonempty)
    (hdim : Module.finrank F2 T.direction = 17)
    (hav : ∀ C ∈ T, 3 ≤ C.1.rank) :
    ∃ (π : KSpace F2 →ₗ[F2] (Fin 3 → F2)) (p : KSpace F2),
      p ∈ T ∧ Function.Surjective π ∧
      (∀ C : KSpace F2, π C = π p ↔ C ∈ T) ∧
      π p ≠ 0 := by
  obtain ⟨π, p, hpT, hπsurj, hfib⟩ :=
    exists_quotient_presentation_kspace T hne hdim
  refine ⟨π, p, hpT, hπsurj, hfib, ?_⟩
  intro hb0
  have h0 : π (0 : KSpace F2) = π p := by rw [map_zero, hb0]
  have h0T : (0 : KSpace F2) ∈ T := (hfib 0).mp h0
  have hrank := hav 0 h0T
  change 3 ≤ (0 : Mat5 F2).rank at hrank
  rw [Matrix.rank_zero] at hrank
  norm_num at hrank

/-! ## Item 12: `lem:s0-reduction` -/

/-- Item 12 (`lem:s0-reduction`) unconditionally, using `s0_reduction` from
`AffineRankMonomialS0Reduction`. -/
theorem paper_lem_s0_reduction : PaperS0ReductionStatement := by
  intro S hSV hne hdim hbr hav
  obtain ⟨T, hTne, hTdim, hTav⟩ :=
    kspace_avoiding_of_codim3_border_zero hSV hne hdim hbr hav
  obtain ⟨π, p, hpT, hπsurj, hfib, hbne⟩ :=
    quotient_base_ne_zero_of_avoid T hTne hTdim hTav
  have havoid : ∀ C : KSpace F2, π C = π p → ¬ C.1.rank ≤ 2 := by
    intro C hC hle
    have hCT : C ∈ T := (hfib C).mp hC
    have h3 := hTav C hCT
    exact Nat.not_lt_of_le h3 (Nat.lt_succ_of_le hle)
  obtain ⟨f0, f1, f2, f3, hcorn, hcov⟩ :=
    s0_reduction π hπsurj hbne havoid
  refine ⟨f0, f1, f2, f3, (affinePlaneCorners_iff f0 f1 f2 f3).mp hcorn, ?_⟩
  intro Lam hLam
  rcases hcov Lam hLam with h | h | h | h
  · exact Or.inl ((kills_iff_killsKLambda f0 Lam).mp h)
  · exact Or.inr (Or.inl ((kills_iff_killsKLambda f1 Lam).mp h))
  · exact Or.inr (Or.inr (Or.inl ((kills_iff_killsKLambda f2 Lam).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((kills_iff_killsKLambda f3 Lam).mp h)))

/-! ## Item 13: `prop:monomial-s0` and `StratumExclusion 0` -/

/-- `KSpaceExclusion0` from the finite-geometry assertion `NoAffinePlaneCover`. -/
theorem kspaceExclusion0_of_noAffinePlaneCover
    (hcover : NoAffinePlaneCover) : KSpaceExclusion0 := by
  intro T hne hdim
  obtain ⟨π, p, hpT, hπsurj, hfib⟩ :=
    exists_quotient_presentation_kspace T hne hdim
  let eK : KSpace F2 →ₗ[F2] Vmon F2 := embKLin
  let πV : Vmon F2 →ₗ[F2] (Fin 3 → F2) := π.comp (topLeftKS F2)
  have hπVsurj : Function.Surjective πV := by
    intro y
    obtain ⟨C, hC⟩ := hπsurj y
    refine ⟨eK C, ?_⟩
    have htop : topLeftKS F2 (eK C) = C := by
      apply Subtype.ext
      change topLeftLin F2 (emb5 F2 C.1) = C.1
      exact topLeft_emb5 C.1
    change π (topLeftKS F2 (eK C)) = y
    rw [htop, hC]
  have hs0 : StratumS0 πV := by
    refine ⟨hπVsurj, ?_⟩
    intro B
    change π (topLeftKS F2 ⟨B.1, borderU_le_Vmon B.2⟩) = 0
    have htop : topLeftKS F2 ⟨B.1, borderU_le_Vmon B.2⟩ = 0 := by
      apply Subtype.ext
      change topLeftLin F2 B.1 = 0
      exact B.2
    rw [htop, map_zero]
  by_cases hb0 : π p = 0
  · have h0 : π (0 : KSpace F2) = π p := by rw [map_zero, hb0]
    have h0T : (0 : KSpace F2) ∈ T := (hfib 0).mp h0
    refine ⟨0, h0T, ?_⟩
    change (0 : Mat5 F2).rank ≤ 2
    rw [Matrix.rank_zero]
    norm_num
  · let pV : Vmon F2 := eK p
    have hp : πV pV = π p := by
      change π (topLeftKS F2 (eK p)) = π p
      have htop' : topLeftKS F2 (eK p) = p := by
        apply Subtype.ext
        change topLeftLin F2 (emb5 F2 p.1) = p.1
        exact topLeft_emb5 p.1
      rw [htop']
    let S : AffineSubspace F2 (Mat7 F2) := affineFibre (Vmon F2) πV pV
    have hS : IsS0Affine S := by
      refine ⟨πV, π p, hs0, hb0, ?_⟩
      intro M
      rw [show S = affineFibre (Vmon F2) πV pV from rfl, mem_affineFibre_iff]
      constructor
      · rintro ⟨hM, hπM⟩
        exact ⟨hM, by rwa [hp] at hπM⟩
      · rintro ⟨hM, hπM⟩
        exact ⟨hM, by rwa [← hp] at hπM⟩
    obtain ⟨M, hMS, hMrank⟩ := prop_monomial_s0 hcover S hS
    rw [show S = affineFibre (Vmon F2) πV pV from rfl, mem_affineFibre_iff] at hMS
    rcases hMS with ⟨hMV, hπM⟩
    rw [hp] at hπM
    let C : KSpace F2 := ⟨topLeftLin F2 M, (mem_Vmon_iff M).mp hMV⟩
    have hCV : C ∈ T := by
      apply (hfib C).mp
      exact hπM
    have hCrank : C.1.rank ≤ 2 := by
      exact le_trans (rank_topLeft_le M) hMrank
    exact ⟨C, hCV, hCrank⟩

/-- `NoAffinePlaneCoverStatement` from the finite-geometry assertion
`NoAffinePlaneCover`. -/
theorem noAffinePlaneCoverStatement_of_noAffinePlaneCover
    (hcover : NoAffinePlaneCover) : NoAffinePlaneCoverStatement :=
  noAffinePlaneCover_iff.mp hcover

/-- Item 13 (`prop:monomial-s0`) from the finite-geometry assertion
`NoAffinePlaneCover`. -/
theorem paper_prop_s0_of_noAffinePlaneCover
    (hcover : NoAffinePlaneCover) : PaperPropS0Statement :=
  stratumExclusion_zero_of_kspaceExclusion0
    (kspaceExclusion0_of_noAffinePlaneCover hcover)

end Monomial
end ZpdAffineRank
