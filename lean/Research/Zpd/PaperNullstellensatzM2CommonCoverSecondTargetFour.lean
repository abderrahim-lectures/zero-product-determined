import Research.Zpd.PaperNullstellensatzM2CrossMatchingDestinationDefect
import Research.Zpd.PaperNullstellensatzM2ComplementScalar

/-!
# A second target-minimal four-set in the common-cover branch

This module strengthens P149's destination-defect analysis for a fixed
source/target expansion split into two common-matching classes.  If the second
matching misses the destination four-set, the old non-common-cover theorem
gives a contradiction.  If it covers that set, transport along the second
matching produces another source- and target-minimal four-set.  Its scalar is
nonzero and differs from the original destination scalar.

The new ingredient is a second transport through a minimum transversal which
misses the first matching.  Both component expansions of the second matching
are detected at the original destination.  The transported destination-defect
residual remains nonzero at the new transversal; this residual witness, rather
than a detection-union argument, proves that the two scalars differ.

The theorem is conditional on the displayed two-class expansion and isolation
data.  It does not prove `TargetMinimalFourExclusion`: the remaining two-scalar
branch is compatible with the third-scalar uniqueness theorem of P149.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CommonCoverSecondTargetFour

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.TransversalScalar
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.CrossMatchingScalar
open Zpd.PaperM2.CrossMatchingDestinationDefect
open Zpd.PaperM2.TwoMatchingClassResidual
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.SupportSurgery
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar

universe u
variable {F : Type u} [Field F]

/-- A coefficient vector whose block sums all vanish is not canonically
`Detected` on that block. -/
lemma not_detected_of_partSum_eq_zero {m : ℕ}
    {γ : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    (hzero : ∀ σ, partSum γ U σ = 0) : ¬ Detected γ U := by
  intro hdet
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (hzero σ)

/-- Noncoverage of a common matching makes every block sum of its signed-cube
expansion zero.  Zero coefficients and internal cancellation are allowed. -/
lemma partSum_evalList_eq_zero_of_commonMatchingClass_of_not_pairCover
    {m t : ℕ} {P : Finset (Finset (Fin m))} {Cs : List (CubeTerm F m t)}
    (hclass : CommonMatchingClass P Cs) {U : Finset (Fin m)}
    (hU : ¬ PairCover P U) (σ : Equiv.Perm (Fin m)) :
    partSum (evalList Cs) U σ = 0 := by
  apply partSum_evalList_eq_zero_of_forall_not_pairCover Cs U ?_ σ
  intro C hC hcover
  apply hU
  rw [← hclass C hC]
  exact hcover

/-- Detection-free form of common-matching noncoverage, with no nonzero
coefficient hypothesis. -/
lemma not_detected_evalList_of_commonMatchingClass_of_not_pairCover
    {m t : ℕ} {P : Finset (Finset (Fin m))} {Cs : List (CubeTerm F m t)}
    (hclass : CommonMatchingClass P Cs) {U : Finset (Fin m)}
    (hU : ¬ PairCover P U) : ¬ Detected (evalList Cs) U := by
  apply not_detected_of_partSum_eq_zero
  intro σ
  exact partSum_evalList_eq_zero_of_commonMatchingClass_of_not_pairCover
    hclass hU σ

/-- **Second target-minimal four-set in the forced common-cover branch.**

The hypotheses are the actual normalized `(7,10)` configuration and a fixed
source/target expansion split into common-`P` and common-`Q` classes.  Both
`A,C` are minimum `P`-transversals, `Q` misses `A`, and the `P`-source
component is nonzero on `A`.

If `Q` misses `C`, P149's non-common-cover exclusion applies.  Otherwise the
proof returns a new four-set `W` with the following properties:

* `W` is both source-minimal and target-minimal detected;
* `W` is a minimum `Q`-transversal but does not cover `P`;
* its nonzero scalar `lamW` differs from the original nonzero scalar `lamC`;
* on `C`, the `P`-source and both `Q`-components are detected, while the
  `P`-target component is undetected.

The scalar separation is witnessed by transporting the `lamC`-residual from
`C` to `W`.  No cancellation inside either matching class is assumed. -/
theorem exists_second_targetMinimal_four_of_twoMatchingClasses
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (Cs Ds Es Gs : List (CubeTerm F 10 4))
    {P Q : Finset (Finset (Fin 10))}
    (hα : α = evalList (Cs ++ Es)) (hβ : β = evalList (Ds ++ Gs))
    (hCclass : CommonMatchingClass P Cs)
    (hDclass : CommonMatchingClass P Ds)
    (hEclass : CommonMatchingClass Q Es)
    (hGclass : CommonMatchingClass Q Gs)
    (hPmatch : PairMatching P)
    (hAcardP : A.card = P.card) (hCcardP : C.card = P.card)
    (hAP : PairCover P A) (hCP : PairCover P C)
    (hQA : ¬ PairCover Q A)
    {σ : Equiv.Perm (Fin 10)} (hσ : partSum (evalList Cs) A σ ≠ 0) :
    ∃ (lamC : F) (W : Finset (Fin 10)) (lamW : F),
      lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ ξ, partSum β C ξ = lamC * partSum α C ξ) ∧
      W.card = 4 ∧ MinimalDetected α W ∧ MinimalDetected β W ∧
      (A ∩ W).card = 1 ∧ (C ∩ W).card = 1 ∧
      PairCover Q W ∧ ¬ PairCover P W ∧
      (∀ ξ, partSum β W ξ = lamW * partSum α W ξ) ∧
      lamW ≠ 0 ∧ lamW ≠ lamC ∧
      Detected (evalList Cs) C ∧ ¬ Detected (evalList Ds) C ∧
      Detected (evalList Es) C ∧ Detected (evalList Gs) C := by
  by_cases hQC : PairCover Q C
  · -- The canonical target-four incidence theorem supplies the original
    -- nonzero scalar and its source-minimal detected block.
    obtain ⟨lamC, hCminα, hCscalar, hlamC⟩ :=
      Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
        hP hK hCminβ hCcard
    obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
    -- Noncoverage of `Q` on `A` isolates both `P`-components there.
    have hEsA : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) A := by
      intro E hE hcover
      apply hQA
      rw [← hEclass E hE]
      exact hcover
    have hGsA : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) A := by
      intro G hG hcover
      apply hQA
      rw [← hGclass G hG]
      exact hcover
    have hEsAzero : ∀ ξ, partSum (evalList Es) A ξ = 0 := by
      intro ξ
      exact partSum_evalList_eq_zero_of_forall_not_pairCover Es A hEsA ξ
    have hGsAzero : ∀ ξ, partSum (evalList Gs) A ξ = 0 := by
      intro ξ
      exact partSum_evalList_eq_zero_of_forall_not_pairCover Gs A hGsA ξ
    have hDsAzero : ∀ ξ, partSum (evalList Ds) A ξ = 0 := by
      intro ξ
      have hzero := hAzero ξ
      rw [hβ, evalList_append, partSum_add, hGsAzero ξ, add_zero] at hzero
      exact hzero
    have hDsNotA : ¬ Detected (evalList Ds) A :=
      not_detected_of_partSum_eq_zero hDsAzero
    -- Minimum-`P`-transversal transport preserves the target component's
    -- undetected status from `A` to `C`.
    have hPIff := detected_evalList_iff_of_common_matching_of_minimalCover
      Ds hDclass hPmatch hAcardP hCcardP hAP hCP
    have hDsNotC : ¬ Detected (evalList Ds) C := by
      intro hdet
      exact hDsNotA (hPIff.mpr hdet)
    have hCsDetA : Detected (evalList Cs) A := ⟨σ, hσ⟩
    have hCsC : Detected (evalList Cs) C :=
      detected_evalList_of_detected_of_common_matching_of_minimalCover
        Cs hCclass hPmatch hAcardP hCcardP hAP hCP hCsDetA
    -- Since the full target is detected on `C` and its `P`-component is not,
    -- the `Q`-target component must carry a detection witness.
    have hCdetβ : Detected (evalList (Ds ++ Gs)) C := by
      rw [← hβ]
      exact hCminβ.1
    rw [evalList_append] at hCdetβ
    have hGsC : Detected (evalList Gs) C := by
      rcases detected_add_cases hCdetβ with hDdet | hGdet
      · exact (hDsNotC hDdet).elim
      · exact hGdet
    -- Detection makes the target `Q`-list nonempty.  Any of its terms then
    -- identifies `Q` as a depth-four pair matching.
    have hGsne : Gs ≠ [] := by
      intro hnil
      subst Gs
      rw [evalList_nil] at hGsC
      have hnot : ¬ Detected (0 : Equiv.Perm (Fin 10) → F) C :=
        not_detected_of_partSum_eq_zero (partSum_zero C)
      exact hnot hGsC
    obtain ⟨G, hGmem⟩ := List.exists_mem_of_ne_nil Gs hGsne
    have hQmatch : PairMatching Q := by
      rw [← hGclass G hGmem]
      exact pairMatching_cubePairs G.disjoint G.base
    have hQcard : Q.card = 4 := by
      calc
        Q.card = (cubePairs G.edges G.base).card := by rw [hGclass G hGmem]
        _ = G.edges.length := card_cubePairs G.disjoint G.base
        _ = 4 := G.length_eq
    have hPcard : P.card = 4 := hAcardP.symm.trans hAcard
    have hcardPQ : P.card = Q.card := hPcard.trans hQcard.symm
    have hPneQ : P ≠ Q := by
      intro heq
      apply hQA
      rw [← heq]
      exact hAP
    have hCcardQ : C.card = Q.card := hCcard.trans hQcard.symm
    -- Choose a minimum `Q`-transversal which misses `P`.  This is possible
    -- precisely because the two equal-cardinality matchings are distinct.
    obtain ⟨W, hWcardQ, hWQ, hWP⟩ :=
      exists_minimumTransversal_not_pairCover_of_ne
        hQmatch hPmatch hcardPQ.symm hPneQ.symm
    have hWcard : W.card = 4 := hWcardQ.trans hQcard
    have hWallowed : W.card < 7 := by
      rw [hWcard]
      exact of_decide_eq_true rfl
    -- Transport the detected `Q`-target component from `C` to `W`.
    have hGsW : Detected (evalList Gs) W :=
      detected_evalList_of_detected_of_common_matching_of_minimalCover
        Gs hGclass hQmatch hCcardQ hWcardQ hQC hWQ hGsC
    have hCsWzero : ∀ ξ, partSum (evalList Cs) W ξ = 0 :=
      partSum_evalList_eq_zero_of_commonMatchingClass_of_not_pairCover hCclass hWP
    have hDsWzero : ∀ ξ, partSum (evalList Ds) W ξ = 0 :=
      partSum_evalList_eq_zero_of_commonMatchingClass_of_not_pairCover hDclass hWP
    have hCsNotW : ¬ Detected (evalList Cs) W :=
      not_detected_of_partSum_eq_zero hCsWzero
    have hDsNotW : ¬ Detected (evalList Ds) W :=
      not_detected_of_partSum_eq_zero hDsWzero
    have hβWlist : Detected (evalList (Ds ++ Gs)) W := by
      rw [evalList_append]
      exact detected_add_right_of_not_detected_left hDsNotW hGsW
    have hβW : Detected β W := by
      rw [hβ]
      exact hβWlist
    have hαW : Detected α W :=
      Zpd.PaperM2.TargetIncidence.detected_source_of_detected_target
        hP hWallowed hβW
    -- On `W`, only the `Q`-source component can carry source detection.
    -- Transport it back to `C`, obtaining both component detections there.
    have hαWlist : Detected (evalList (Cs ++ Es)) W := by
      rw [← hα]
      exact hαW
    rw [evalList_append] at hαWlist
    have hEsW : Detected (evalList Es) W := by
      rcases detected_add_cases hαWlist with hCdet | hEdet
      · exact (hCsNotW hCdet).elim
      · exact hEdet
    have hEsC : Detected (evalList Es) C :=
      detected_evalList_of_detected_of_common_matching_of_minimalCover
        Es hEclass hQmatch hWcardQ hCcardQ hWQ hQC hEsW
    -- The new detected four-set is target-minimal, hence also source-minimal
    -- with a nonzero local scalar by the canonical target incidence theorem.
    have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
    have hWminβ : MinimalDetected β W :=
      Zpd.PaperM2.ComplementScalar.minimalDetected_of_card_eq_of_lowMarginKernel
        hKβ hWcard hβW
    obtain ⟨lamW, hWminα, hWscalar, hlamW⟩ :=
      Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
        hP hK hWminβ hWcard
    -- The full source on `A` is the nonzero `P`-component, and its scalar is
    -- zero.  Thus the destination-defect theorem gives a `lamC`-residual
    -- witness for the `Q`-remainder on `C`.
    have hfullσ : partSum α A σ ≠ 0 := by
      rw [hα, evalList_append, partSum_add, hEsAzero σ, add_zero]
      exact hσ
    have hAscalar : partSum β A σ = 0 * partSum α A σ := by
      rw [hAzero σ, zero_mul]
    have hdetectedA : detectedScalar α A σ β = 0 :=
      detectedScalar_eq_of_target_eq α β 0 A σ hfullσ hAscalar
    have hgap : detectedScalar (evalList (Cs ++ Es)) A σ
        (evalList (Ds ++ Gs)) ≠ lamC := by
      rw [← hα, ← hβ, hdetectedA]
      exact Ne.symm hlamC
    have hCscalarList : ∀ ξ, partSum (evalList (Ds ++ Gs)) C ξ =
        lamC * partSum (evalList (Cs ++ Es)) C ξ := by
      intro ξ
      rw [← hα, ← hβ]
      exact hCscalar ξ
    obtain ⟨ρ, hρsource, hρeq, hρne, hresC⟩ :=
      exists_remainder_residual_eq_opposite_defect_of_not_pairCover
        Cs Ds Es Gs hCclass hDclass lamC hPmatch hAcardP hCcardP
          hAP hCP hEsA hGsA hσ hCscalarList hgap
    -- Express that residual as one common-`Q` signed-cube expansion and
    -- transport its detection witness to `W`.
    have hresExp : residual (evalList Es) (evalList Gs) lamC =
        evalList (Gs ++ Es.map (scale (-lamC))) :=
      Zpd.PaperM2.CubeTermCoherence.exists_residual_evalList
        (α := evalList Es) (β := evalList Gs) Es Gs rfl rfl lamC
    have hRclass : ∀ R ∈ Gs ++ Es.map (scale (-lamC)),
        cubePairs R.edges R.base = Q := by
      intro R hR
      rcases List.mem_append.mp hR with hRG | hRE
      · exact hGclass R hRG
      · obtain ⟨E, hEmem, hER⟩ := List.mem_map.mp hRE
        subst R
        exact hEclass E hEmem
    have hresCList : Detected (evalList (Gs ++ Es.map (scale (-lamC)))) C := by
      rw [← hresExp]
      exact hresC
    have hresWList : Detected (evalList (Gs ++ Es.map (scale (-lamC)))) W :=
      detected_evalList_of_detected_of_common_matching_of_minimalCover
        (Gs ++ Es.map (scale (-lamC))) hRclass hQmatch
          hCcardQ hWcardQ hQC hWQ hresCList
    have hresW : Detected (residual (evalList Es) (evalList Gs) lamC) W := by
      rw [hresExp]
      exact hresWList
    -- At `W` the `P`-components vanish, so the transported remainder residual
    -- is the full residual.  If `lamW = lamC`, the local scalar equation would
    -- instead make every full residual block sum zero.
    have hfullResW : Detected (residual α β lamC) W := by
      obtain ⟨ξ, hξ⟩ := hresW
      refine ⟨ξ, ?_⟩
      rw [partSum_residual] at hξ ⊢
      rw [hα, hβ, evalList_append, evalList_append, partSum_add, partSum_add,
        hCsWzero ξ, hDsWzero ξ, zero_add, zero_add]
      exact hξ
    have hlamWC : lamW ≠ lamC := by
      intro heq
      obtain ⟨ξ, hξ⟩ := hfullResW
      apply hξ
      rw [partSum_residual, hWscalar ξ, heq, sub_self]
    -- Different nonzero scalar classes on minimal four-sets cannot be
    -- short-linked.  Hence both new intersections have exactly one label.
    have hAform : ∀ ξ, partSum β A ξ = 0 * partSum α A ξ := by
      intro ξ
      rw [hAzero ξ, zero_mul]
    have hAW : (A ∩ W).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hWcard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hAmin hWminα hnear hAform hWscalar
      exact hlamW heq.symm
    have hCW : (C ∩ W).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hWcard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hCminα hWminα hnear hCscalar hWscalar
      exact hlamWC heq.symm
    exact ⟨lamC, W, lamW, hlamC, hCminα, hCscalar, hWcard, hWminα, hWminβ,
      hAW, hCW, hWQ, hWP, hWscalar, hlamW, hlamWC, hCsC, hDsNotC, hEsC, hGsC⟩
  · -- Away from a common `Q`-cover, P149's destination-defect wrapper already
    -- gives a contradiction, so no second scalar class is needed in that case.
    exact (false_of_target_minimalDetected_four_of_twoMatchingClasses_of_not_pairCover
      hP hK hconfig hCminβ hCcard Cs Ds Es Gs hα hβ hCclass hDclass
        hEclass hGclass hPmatch hAcardP hCcardP hAP hCP hQA hQC hσ).elim

end Zpd.PaperM2.CommonCoverSecondTargetFour
