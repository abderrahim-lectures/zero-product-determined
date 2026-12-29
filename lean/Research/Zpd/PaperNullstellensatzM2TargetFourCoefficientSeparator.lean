import Research.Zpd.PaperNullstellensatzM2JointPositionCancellation
import Research.Zpd.PaperNullstellensatzM2SeparatorAssembly
import Research.Zpd.PaperNullstellensatzM2DepthFourMultiCube

/-!
# Coefficient cancellation at target-four separator words

The exported joint-position competitor theorem is strengthened from global
undetection on a retained set to vanishing of just the distinguished block.
At a target-minimal detected four-set, a low run-cover word has the local
coefficient ratio.  Consequently an actual source-expansion cube cannot
survive at a separator word shared with residual support.  The exact
alternative is a second cube term realizing all retained positions jointly.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourCoefficientSeparator

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.CubeTermCoherence
open Zpd.PaperM2.JointPositionCancellation

universe u
variable {F : Type u} [Field F]

/-- Finite signed-cube evaluation depends only on the permutation class of
its list.  This is used to put a distinguished actual term first. -/
lemma evalList_eq_of_perm {m t : ℕ} {Cs Ds : List (CubeTerm F m t)}
    (h : Cs.Perm Ds) : evalList Cs = evalList Ds := by
  funext σ
  rw [CubeTermCoherence.evalList_apply, CubeTermCoherence.evalList_apply]
  exact (h.map (fun E => E.coeff * cubeVec (F := F) E.edges E.base σ)).sum_eq

/-- Put a distinguished member of a signed-cube expansion first. -/
lemma eq_eval_add_evalList_erase {m t : ℕ} {α : Equiv.Perm (Fin m) → F}
    {Cs : List (CubeTerm F m t)} (hα : α = evalList Cs)
    {C : CubeTerm F m t} (hC : C ∈ Cs) :
    α = eval C + evalList (Cs.erase C) := by
  rw [hα, evalList_eq_of_perm (List.perm_cons_erase hC), evalList_cons]

/-- **Zero-block joint-position competitor.**  Only the block at `τ` is
assumed to vanish; other blocks of the same retained set may be detected.
The competitor belongs to the tail after erasing one occurrence of `C`. -/
theorem exists_jointPosition_competitor_of_partSum_eq_zero {m t : ℕ}
    {α : Equiv.Perm (Fin m) → F} {Cs : List (CubeTerm F m t)}
    (hα : α = evalList Cs) {C : CubeTerm F m t} (hCmem : C ∈ Cs)
    (hCcoeff : C.coeff ≠ 0) {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hzero : partSum α U τ = 0) :
    ∃ D ∈ Cs.erase C, ∃ ρ : Equiv.Perm (Fin m),
      D.coeff ≠ 0 ∧ cubeVec (F := F) D.edges D.base ρ ≠ 0 ∧
      SameBlock U τ ρ ∧ (∀ r ∈ U, ρ.symm r = τ.symm r) ∧
      partSum (cubeVec (F := F) D.edges D.base) U τ =
        cubeVec (F := F) D.edges D.base ρ := by
  have hαform : α = eval C + evalList (Cs.erase C) :=
    eq_eval_add_evalList_erase hα hCmem
  have hzero' : partSum (eval C + evalList (Cs.erase C)) U τ = 0 := by
    rwa [← hαform]
  rw [partSum_add] at hzero'
  have hCpart : partSum (eval C) U τ ≠ 0 := by
    unfold eval
    rw [partSum_smul]
    have hCblock : partSum (cubeVec (F := F) C.edges C.base) U τ =
        cubeVec (F := F) C.edges C.base τ :=
      partSum_cubeVec_eq_apply_of_support C.disjoint C.base τ U hCcover hτ
    rw [hCblock]
    exact mul_ne_zero hCcoeff hτ
  have htail : partSum (evalList (Cs.erase C)) U τ ≠ 0 := by
    intro htailzero
    rw [htailzero, add_zero] at hzero'
    exact hCpart hzero'
  rw [Zpd.PaperM2.GlobalCubeSign.partSum_evalList] at htail
  obtain ⟨x, hxmem, hx⟩ := exists_mem_of_list_sum_ne_zero htail
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hxmem
  have hDcoeff : D.coeff ≠ 0 := by
    intro hcoeff
    rw [hcoeff, zero_mul] at hx
    exact hx rfl
  have hDpart : partSum (cubeVec (F := F) D.edges D.base) U τ ≠ 0 := by
    intro hpart
    rw [hpart, mul_zero] at hx
    exact hx rfl
  obtain ⟨ρ, hτρ, hρ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hDpart
  have hDcover : EdgeCover D.edges D.base U :=
    (detected_cubeVec_iff_edgeCover (F := F) D.edges D.disjoint D.base U).mp
      ⟨τ, hDpart⟩
  have hDblock : partSum (cubeVec (F := F) D.edges D.base) U ρ =
      cubeVec (F := F) D.edges D.base ρ :=
    partSum_cubeVec_eq_apply_of_support D.disjoint D.base ρ U hDcover hρ
  have hDvalue : partSum (cubeVec (F := F) D.edges D.base) U τ =
      cubeVec (F := F) D.edges D.base ρ := by
    calc
      partSum (cubeVec (F := F) D.edges D.base) U τ =
          partSum (cubeVec (F := F) D.edges D.base) U ρ :=
        partSum_congr _ hτρ
      _ = cubeVec (F := F) D.edges D.base ρ := hDblock
  refine ⟨D, hD, ρ, hDcoeff, hρ, hτρ, ?_, hDvalue⟩
  intro r hrU
  have hpos : τ.symm r = ρ.symm r :=
    Zpd.PaperM2.PartitionKernel.symm_eq_of_sameBlock_of_mem hτρ hrU
  exact hpos.symm

/-- **Actual coefficient cancellation at a target-four separator.**  Suppose
`C` has local scalar `lam`, and an oriented source cube supplies `σ` with low
run-cover cost on `C`.  If `σ` and residual support `τ` had a common allowed
isolating partition, survival of the source coefficient at `σ` would transport
`lam` to `τ`, a contradiction.  Thus the source coefficient cancels, and the
preceding zero-block theorem produces an actual joint-position competitor. -/
theorem exists_jointPosition_competitor_of_targetFour_separator
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {Cs : List (CubeTerm F 10 4)} (hα : α = evalList Cs)
    {E : CubeTerm F 10 4} (hEmem : E ∈ Cs) (hEcoeff : E.coeff ≠ 0)
    {σ τ : Equiv.Perm (Fin 10)} {U : Finset (Fin 10)}
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0)
    (hUcard : U.card < 7) (hσisol : Isolates U σ) (hτisol : Isolates U τ)
    (hEcover : EdgeCover E.edges E.base U)
    (hEσ : cubeVec (F := F) E.edges E.base σ ≠ 0) :
    ∃ D ∈ Cs.erase E, ∃ ρ : Equiv.Perm (Fin 10),
      D.coeff ≠ 0 ∧ cubeVec (F := F) D.edges D.base ρ ≠ 0 ∧
      SameBlock U σ ρ ∧ (∀ r ∈ U, ρ.symm r = σ.symm r) ∧
      partSum (cubeVec (F := F) D.edges D.base) U σ =
        cubeVec (F := F) D.edges D.base ρ := by
  have hresσ : residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hσrun
  have hασ : α σ = 0 := by
    by_contra hασne
    have hβσ : β σ = lam * α σ := by
      apply sub_eq_zero.mp
      exact hresσ
    have hβτ : β τ = lam * α τ :=
      Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
        hP hUcard hσisol hτisol hασne hβσ
    exact hτ (sub_eq_zero.mpr hβτ)
  have hzero : partSum α U σ = 0 := by
    rw [partSum_of_singleton α hσisol, hασ]
  exact exists_jointPosition_competitor_of_partSum_eq_zero
    hα hEmem hEcoeff hEcover hEσ hzero

/-- **Two-expansion form.**  If actual source and target cubes support the
same oriented separator word, both coefficients cancel and both expansions
have joint-position competitors.  This retains the aligned two-list data that
is lost when source and target cancellations are treated independently. -/
theorem exists_jointPosition_competitors_of_targetFour_separator
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {Cs Ds : List (CubeTerm F 10 4)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds)
    {E G : CubeTerm F 10 4}
    (hEmem : E ∈ Cs) (hEcoeff : E.coeff ≠ 0)
    (hGmem : G ∈ Ds) (hGcoeff : G.coeff ≠ 0)
    {σ τ : Equiv.Perm (Fin 10)} {U : Finset (Fin 10)}
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0)
    (hUcard : U.card < 7) (hσisol : Isolates U σ) (hτisol : Isolates U τ)
    (hEcover : EdgeCover E.edges E.base U)
    (hGcover : EdgeCover G.edges G.base U)
    (hEσ : cubeVec (F := F) E.edges E.base σ ≠ 0)
    (hGσ : cubeVec (F := F) G.edges G.base σ ≠ 0) :
    α σ = 0 ∧ β σ = 0 ∧
    (∃ D ∈ Cs.erase E, ∃ ρ : Equiv.Perm (Fin 10),
      D.coeff ≠ 0 ∧ cubeVec (F := F) D.edges D.base ρ ≠ 0 ∧
      SameBlock U σ ρ ∧ (∀ r ∈ U, ρ.symm r = σ.symm r) ∧
      partSum (cubeVec (F := F) D.edges D.base) U σ =
        cubeVec (F := F) D.edges D.base ρ) ∧
    (∃ H ∈ Ds.erase G, ∃ ρ : Equiv.Perm (Fin 10),
      H.coeff ≠ 0 ∧ cubeVec (F := F) H.edges H.base ρ ≠ 0 ∧
      SameBlock U σ ρ ∧ (∀ r ∈ U, ρ.symm r = σ.symm r) ∧
      partSum (cubeVec (F := F) H.edges H.base) U σ =
        cubeVec (F := F) H.edges H.base ρ) := by
  have hsource := exists_jointPosition_competitor_of_targetFour_separator
    hP hCdet hC hα hEmem hEcoeff hσrun hτ hUcard hσisol hτisol hEcover hEσ
  have hresσ : residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hσrun
  have hασ : α σ = 0 := by
    by_contra hασne
    have hβσ : β σ = lam * α σ := sub_eq_zero.mp hresσ
    have hβτ : β τ = lam * α τ :=
      Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
        hP hUcard hσisol hτisol hασne hβσ
    exact hτ (sub_eq_zero.mpr hβτ)
  have hβσ : β σ = 0 := by
    have hβratio : β σ = lam * α σ := sub_eq_zero.mp hresσ
    rw [hβratio, hασ, mul_zero]
  have hzeroβ : partSum β U σ = 0 := by
    rw [partSum_of_singleton β hσisol, hβσ]
  have htarget := exists_jointPosition_competitor_of_partSum_eq_zero
    hβ hGmem hGcoeff hGcover hGσ hzeroβ
  exact ⟨hασ, hβσ, hsource, htarget⟩

/-- In the normalized configuration, a target-minimal four-set supplies the
scalar and both kinds of separated words.  The first word has low run cost and
the local ratio; the second supports its residual.  No common allowed
isolating partition can separate them. -/
theorem exists_ratio_separated_words_of_target_minimalDetected_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (lamC : F) (σ τ : Equiv.Perm (Fin 10)), lamC ≠ 0 ∧
      MinimalDetected α C ∧
      (∀ ρ, partSum β C ρ = lamC * partSum α C ρ) ∧
      α σ ≠ 0 ∧ β σ = lamC * α σ ∧ runCoverBound σ C < 7 ∧
      residual α β lamC τ ≠ 0 ∧
      ∀ U : Finset (Fin 10), U.card < 7 →
        ¬ (Isolates U σ ∧ Isolates U τ) := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hAT⟩ := hconfig
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  obtain ⟨σrun, hασrun, hσrun⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hCcard hCmin
  have hresσrun : residual α β lamC σrun = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCmin.1 hC hσrun
  have hβσrun : β σrun = lamC * α σrun := sub_eq_zero.mp hresσrun
  have hresne : residual α β lamC ≠ 0 := by
    intro hreszero
    have hpoint : β = lamC • α := by
      funext ρ
      have hρ := congrFun hreszero ρ
      change β ρ - lamC * α ρ = 0 at hρ
      change β ρ = (lamC • α) ρ
      rw [Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mp hρ
    obtain ⟨ρ, hρ⟩ := hAmin.1
    have hzero := hAzero ρ
    rw [hpoint, Zpd.PaperM2.CubeFiltration.partSum_smul] at hzero
    have hlamzero : lamC = 0 := by
      rcases mul_eq_zero.mp hzero with hlam | hαsum
      · exact hlam
      · exact (hρ hαsum).elim
    exact hlamC hlamzero
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 10), residual α β lamC τ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hresne
    funext τ
    exact hn τ
  refine ⟨lamC, σrun, τ, hlamC, hCmin, hC, hασrun, hβσrun, hσrun, hτ, ?_⟩
  intro U hUcard hcommon
  have hβτ : β τ = lamC * α τ :=
    Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
      hP hUcard hcommon.1 hcommon.2 hασrun hβσrun
  exact hτ (sub_eq_zero.mpr hβτ)

/-- Run-pattern form of target-four ratio separation.  The residual word has
exactly the even-four-gap and balanced-five-gap pattern used in the exhaustive
multi-orientation separator search, while the ratio word has low run cost on
`C`.  The complement block `D` is an actual source-minimal detected set. -/
theorem exists_ratio_separated_words_with_run_patterns_of_target_minimalDetected_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (lamC : F) (D : Finset (Fin 10)) (σ τ : Equiv.Perm (Fin 10)),
      lamC ≠ 0 ∧ D ⊆ Cᶜ ∧ MinimalDetected α D ∧ D.card = 5 ∧
      (∀ ρ, partSum β D ρ = lamC * partSum α D ρ) ∧
      MinimalDetected α C ∧
      (∀ ρ, partSum β C ρ = lamC * partSum α C ρ) ∧
      α σ ≠ 0 ∧ β σ = lamC * α σ ∧ runCoverBound σ C < 7 ∧
      residual α β lamC τ ≠ 0 ∧
      runCoverBound τ C = 7 ∧ oddGapCount C τ = 0 ∧
      runCoverBound τ D = 7 ∧ oddGapCount D τ = 1 ∧
      runCoverBound τ Dᶜ = 7 ∧ oddGapCount Dᶜ τ = 1 ∧
      ∀ U : Finset (Fin 10), U.card < 7 →
        ¬ (Isolates U σ ∧ Isolates U τ) := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hAT⟩ := hconfig
  obtain ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, hBDcard, hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  obtain ⟨σ, hασ, hσrun⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hCcard hCmin
  have hresσ : residual α β lamC σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCmin.1 hC hσrun
  have hβσ : β σ = lamC * α σ := sub_eq_zero.mp hresσ
  have hresne : residual α β lamC ≠ 0 := by
    intro hreszero
    have hpoint : β = lamC • α := by
      funext ρ
      have hρ := congrFun hreszero ρ
      change β ρ - lamC * α ρ = 0 at hρ
      change β ρ = (lamC • α) ρ
      rw [Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mp hρ
    obtain ⟨ρ, hρ⟩ := hAmin.1
    have hzero := hAzero ρ
    rw [hpoint, Zpd.PaperM2.CubeFiltration.partSum_smul] at hzero
    have hlamzero : lamC = 0 := by
      rcases mul_eq_zero.mp hzero with hlam | hαsum
      · exact hlam
      · exact (hρ hαsum).elim
    exact hlamC hlamzero
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 10), residual α β lamC τ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hresne
    funext τ
    exact hn τ
  obtain ⟨hCbound, hCodd⟩ :=
    Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hCmin.1 hCcard hC hτ
  have hDge : 7 ≤ runCoverBound τ D :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hDmin.1 hD hτ
  have hDle := runCoverBound_le_parity τ D
  rw [hDcard] at hDle
  have hDbound : runCoverBound τ D = 7 := by omega
  have hDid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ D
  rw [hDcard, hDbound] at hDid
  have hDodd : oddGapCount D τ = 1 := by omega
  have hDCdet : Detected α Dᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hDmin
  have hDCcard : Dᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hDcard]
  have hDCallowed : Dᶜ.card < 7 := by
    rw [hDCcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamDC, hDCscalar⟩ := hP Dᶜ hDCallowed
  have hDlamDC : lamC = lamDC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected hDmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hDmin)
      hD hDCscalar
  have hτDC : residual α β lamDC τ ≠ 0 := by
    rw [← hDlamDC]
    exact hτ
  have hDCge : 7 ≤ runCoverBound τ Dᶜ :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hDCdet hDCscalar hτDC
  have hDCle := runCoverBound_le_parity τ Dᶜ
  rw [hDCcard] at hDCle
  have hDCbound : runCoverBound τ Dᶜ = 7 := by omega
  have hDCid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ Dᶜ
  rw [hDCcard, hDCbound] at hDCid
  have hDCodd : oddGapCount Dᶜ τ = 1 := by omega
  refine ⟨lamC, D, σ, τ, hlamC, hDC, hDmin, hDcard, hD, hCmin, hC,
    hασ, hβσ, hσrun, hτ, hCbound, hCodd, hDbound, hDodd,
    hDCbound, hDCodd, ?_⟩
  intro U hUcard hcommon
  have hβτ : β τ = lamC * α τ :=
    Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
      hP hUcard hcommon.1 hcommon.2 hασ hβσ
  exact hτ (sub_eq_zero.mpr hβτ)

end Zpd.PaperM2.TargetFourCoefficientSeparator
