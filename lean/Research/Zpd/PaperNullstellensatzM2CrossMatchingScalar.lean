import Research.Zpd.PaperNullstellensatzM2TransversalScalar

/-!
# Scalar and residual transport from an isolated matching component

The canonical minimum-transversal theorem applies to two whole expansions with
one common matching.  This module extends it to expansions with arbitrary
additional summands.  At one reference block both additional summands are
required to vanish.  The full target/source ratio there is then exactly the
ratio of the isolated components, so mate exchange transports that scalar to
every minimum transversal of the component matching.

For cube-list remainders, non-coverage of their matchings gives the required
vanishing without any nonzero-coefficient hypothesis.  Under the canonical
`PartitionProp` for the full vectors, detection of the full residual on the
allowed isolating block implies detection of the component residual on every
minimum transversal.  No converse, detection union, or cross-matching scalar
synchronization is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CrossMatchingScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubePosition
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.StaircasePencil
open Zpd.PaperM2.CubeSurvival
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.PartitionRelationSpace
open Zpd.PaperM2.TransversalScalar

universe u
variable {F : Type u} [Field F]

/-- Adding source and target summands which vanish on the reference block does
not change the detected target/source ratio.  No relation between the vectors
is needed for this exact identity. -/
lemma detectedScalar_add_eq_of_right_zero {m : ℕ}
    (α β α₀ β₀ : Equiv.Perm (Fin m) → F)
    (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0) :
    detectedScalar (α + α₀) T σ (β + β₀) = detectedScalar α T σ β := by
  -- Expand both block sums; the two zero hypotheses remove the remainders.
  unfold detectedScalar
  change partSum (β + β₀) T σ * (partSum (α + α₀) T σ)⁻¹ =
    partSum β T σ * (partSum α T σ)⁻¹
  rw [partSum_add, partSum_add, hα₀, hβ₀, add_zero, add_zero]

/-- If no cube in a list has its label matching covered by `T`, then every
one of its block sums on `T` vanishes.  Zero coefficients are allowed. -/
lemma partSum_evalList_eq_zero_of_forall_not_pairCover {m t : ℕ}
    (Cs : List (CubeTerm F m t)) (T : Finset (Fin m))
    (hCs : ∀ C ∈ Cs, ¬ PairCover (cubePairs C.edges C.base) T)
    (σ : Equiv.Perm (Fin m)) : partSum (evalList Cs) T σ = 0 := by
  -- Write the list block sum as a sum of its individual cube contributions.
  rw [partSum_evalList]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
  -- A nonzero unsigned cube block sum would detect the cube and hence cover
  -- its matching, contrary to the hypothesis on this list.
  have hcube : partSum (cubeVec (F := F) C.edges C.base) T σ = 0 := by
    by_contra hne
    apply hCs C hC
    exact (matchingDetected_cubeVec C.disjoint C.base T).mp ⟨σ, hne⟩
  rw [hcube, mul_zero]

/-- **Cross-matching scalar transport.**  Isolate a common-matching component
on one block by requiring arbitrary source and target remainders to vanish
there.  The full ratio on that block is transported to the component ratio on
every other minimum cover, with a nonzero component source block. -/
theorem exists_detectedScalar_eq_of_common_matching_of_isolatedBlock {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) =
        detectedScalar (evalList Cs) V ρ (evalList Ds) := by
  -- First transport the ratio within the isolated common-matching components.
  obtain ⟨ρ, hρ, hratio⟩ :=
    exists_detectedScalar_eq_of_common_matching_of_minimalCover
      Cs Ds hCs hDs hP hTcard hVcard hT hV hσ
  refine ⟨ρ, hρ, ?_⟩
  -- At the initial block the full and component ratios coincide exactly.
  calc
    detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) =
        detectedScalar (evalList Cs) T σ (evalList Ds) :=
      detectedScalar_add_eq_of_right_zero
        (evalList Cs) (evalList Ds) α₀ β₀ T σ hα₀ hβ₀
    _ = detectedScalar (evalList Cs) V ρ (evalList Ds) := hratio

/-- Cube-list form of cross-matching scalar transport.  The two remainders may
contain arbitrary matchings; only their non-coverage of the initial block is
used, and no cancellation inside either remainder is assumed. -/
theorem exists_detectedScalar_evalList_append_eq_of_not_pairCover {m t : ℕ}
    (Cs Ds Es Gs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)) =
        detectedScalar (evalList Cs) V ρ (evalList Ds) := by
  -- Non-coverage makes both evaluated remainders vanish on the initial block.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  have htransport := exists_detectedScalar_eq_of_common_matching_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hP hTcard hVcard hT hV
      hσ hEszero hGszero
  -- Append evaluation turns the two list splittings into function addition.
  rw [evalList_append, evalList_append]
  exact htransport

/-- **One-way residual detection transport from an isolated block.**  The
partition relation is assumed only for the full source and target, not for the
component pair.  Full residual detection on the allowed initial block forces
component residual detection on every minimum transversal of its matching. -/
theorem detected_residual_evalList_of_isolatedBlock {m d t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList Cs + α₀) (evalList Ds + β₀) d)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) (hTd : T.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0)
    (hdet : Detected (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) T) :
    Detected (residual (evalList Cs) (evalList Ds) lam) V := by
  -- The full source is detected at the same reference word as its component.
  have hfullσ : partSum (evalList Cs + α₀) T σ ≠ 0 := by
    rw [partSum_add, hα₀, add_zero]
    exact hσ
  -- Transport the full initial ratio to a nonzero component block over `V`.
  obtain ⟨ρ, hρ, hratio⟩ :=
    exists_detectedScalar_eq_of_common_matching_of_isolatedBlock
      Cs Ds α₀ β₀ hCs hDs hP hTcard hVcard hT hV hσ hα₀ hβ₀
  -- Convert full residual detection to nonvanishing of its local scalar.
  have hlocal := (detected_residualTarget_iff_localScalar_ne_zero
    hrel lam hTd hfullσ).mp hdet
  have hshift := localScalarOnTargets_residual hrel lam hfullσ
  change detectedScalar (evalList Cs + α₀) T σ
      (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) ≠ 0 at hlocal
  change detectedScalar (evalList Cs + α₀) T σ
      (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) =
    detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam at hshift
  have hfactor :
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam ≠ 0 := by
    rw [← hshift]
    exact hlocal
  refine ⟨ρ, ?_⟩
  -- At the transported reference word, the ratio formula reconstructs the
  -- component target block from its nonzero component source block.
  have htarget : partSum (evalList Ds) V ρ =
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) *
        partSum (evalList Cs) V ρ := by
    have hratio' := hratio.symm
    unfold detectedScalar at hratio'
    change partSum (evalList Ds) V ρ * (partSum (evalList Cs) V ρ)⁻¹ =
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) at hratio'
    calc
      partSum (evalList Ds) V ρ =
          (partSum (evalList Ds) V ρ * (partSum (evalList Cs) V ρ)⁻¹) *
            partSum (evalList Cs) V ρ := by
        rw [mul_assoc, inv_mul_cancel₀ hρ, mul_one]
      _ = detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) *
            partSum (evalList Cs) V ρ := by rw [hratio']
  -- The residual now factors as the nonzero scalar shift times the nonzero
  -- transported component source block.
  rw [partSum_residual, htarget, ← sub_mul]
  exact mul_ne_zero hfactor hρ

/-- Concrete cube-list residual transport.  Non-coverage isolates the first
component on `T`; detection of the full residual then yields detection of its
component residual on every minimum `P`-transversal. -/
theorem detected_residual_evalList_of_not_pairCover {m d t : ℕ}
    (Cs Ds Es Gs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) d)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) (hTd : T.card < d)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hdet : Detected (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) lam) T) :
    Detected (residual (evalList Cs) (evalList Ds) lam) V := by
  -- Isolate both list remainders using their matching non-coverage hypotheses.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  -- Expose function addition so the arbitrary-remainder theorem applies.
  rw [evalList_append, evalList_append] at hrel hdet
  exact detected_residual_evalList_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hrel lam hP hTcard hVcard
      hT hV hTd hσ hEszero hGszero hdet

/-- **Two-way residual detection transport between isolated blocks.**  This
generalizes the common-whole-matching theorem: arbitrary remainders are
allowed, provided they vanish at the initial reference word and throughout
the destination block. -/
theorem detected_residual_iff_of_isolatedBlocks {m d t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList Cs + α₀) (evalList Ds + β₀) d)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hTd : T.card < d) (hVd : V.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀T : partSum α₀ T σ = 0) (hβ₀T : partSum β₀ T σ = 0)
    (hα₀V : ∀ τ, partSum α₀ V τ = 0)
    (hβ₀V : ∀ τ, partSum β₀ V τ = 0) :
    Detected (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) T ↔
      Detected (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) V := by
  -- The full source at the initial reference is its nonzero component source.
  have hfullσ : partSum (evalList Cs + α₀) T σ ≠ 0 := by
    rw [partSum_add, hα₀T, add_zero]
    exact hσ
  -- Transport the initial full ratio to a component-detected word over `V`.
  obtain ⟨ρ, hρ, hratio⟩ :=
    exists_detectedScalar_eq_of_common_matching_of_isolatedBlock
      Cs Ds α₀ β₀ hCs hDs hP hTcard hVcard hT hV hσ hα₀T hβ₀T
  have hfullρ : partSum (evalList Cs + α₀) V ρ ≠ 0 := by
    rw [partSum_add, hα₀V ρ, add_zero]
    exact hρ
  -- Destination noncoverage identifies the component and full ratios again.
  have hdestination : detectedScalar (evalList Cs) V ρ (evalList Ds) =
      detectedScalar (evalList Cs + α₀) V ρ (evalList Ds + β₀) :=
    (detectedScalar_add_eq_of_right_zero
      (evalList Cs) (evalList Ds) α₀ β₀ V ρ (hα₀V ρ) (hβ₀V ρ)).symm
  have hfullratio :
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) =
        detectedScalar (evalList Cs + α₀) V ρ (evalList Ds + β₀) :=
    hratio.trans hdestination
  have hsync :
      localScalarOnTargets (evalList Cs + α₀) T σ ⟨evalList Ds + β₀, hrel⟩ =
        localScalarOnTargets (evalList Cs + α₀) V ρ ⟨evalList Ds + β₀, hrel⟩ :=
    hfullratio
  -- Shift the synchronized target scalar by `lam` on both residual blocks.
  have hshiftT := localScalarOnTargets_residual hrel lam hfullσ
  have hshiftV := localScalarOnTargets_residual hrel lam hfullρ
  have hresidual : localScalarOnTargets (evalList Cs + α₀) T σ
      (residualTarget hrel lam) =
      localScalarOnTargets (evalList Cs + α₀) V ρ (residualTarget hrel lam) := by
    rw [hshiftT, hshiftV, hsync]
  rw [detected_residualTarget_iff_localScalar_ne_zero hrel lam hTd hfullσ,
    detected_residualTarget_iff_localScalar_ne_zero hrel lam hVd hfullρ,
    hresidual]

/-- Full-list residual detection is equivalent on any two allowed minimum
`P`-covers which both miss every source and target remainder matching. -/
theorem detected_residual_evalList_iff_of_not_pairCover {m d t : ℕ}
    (Cs Ds Es Gs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) d)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hTd : T.card < d) (hVd : V.card < d)
    (hEsT : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGsT : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    (hEsV : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) V)
    (hGsV : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0) :
    Detected (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) lam) T ↔
      Detected (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) lam) V := by
  -- Each non-cover hypothesis gives vanishing at every word on its block.
  have hEszeroT := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEsT σ
  have hGszeroT := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGsT σ
  have hEszeroV : ∀ τ, partSum (evalList Es) V τ = 0 := by
    intro τ
    exact partSum_evalList_eq_zero_of_forall_not_pairCover Es V hEsV τ
  have hGszeroV : ∀ τ, partSum (evalList Gs) V τ = 0 := by
    intro τ
    exact partSum_evalList_eq_zero_of_forall_not_pairCover Gs V hGsV τ
  -- Rewrite append evaluation and apply the arbitrary-remainder equivalence.
  rw [evalList_append, evalList_append] at hrel ⊢
  exact detected_residual_iff_of_isolatedBlocks
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hrel lam hP hTcard hVcard
      hT hV hTd hVd hσ hEszeroT hGszeroT hEszeroV hGszeroV

end Zpd.PaperM2.CrossMatchingScalar
