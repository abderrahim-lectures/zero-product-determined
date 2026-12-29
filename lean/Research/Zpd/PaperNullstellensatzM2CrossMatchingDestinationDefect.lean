import Research.Zpd.PaperNullstellensatzM2CrossMatchingResidualDefect
import Research.Zpd.PaperNullstellensatzM2TwoMatchingClassResidual
import Research.Zpd.PaperNullstellensatzM2TargetIncidence

/-!
# The residual defect at the destination scalar

P148's residual-defect formula is usually specialized at the initial scalar,
where the isolated component disappears.  This module specializes it instead
at the scalar of the destination block.  The full residual then disappears,
while the isolated component has the nonzero defect `(lam0 - lam) * A`.
Consequently the arbitrary remainder is forced to be detected on the
destination block and its value at the transported word is exactly the
opposite defect.  In particular, no nonvanishing hypothesis on the full source
is needed.

If the destination remainder residual is identically zero, this forced
nonvanishing is a contradiction unless the initial and destination scalars
agree.  Thus the same computation also gives a cancellation-safe scalar
synchronization criterion.  No detection union or source-vanishing inference
from residual detection is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CrossMatchingDestinationDefect

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.PartitionRelationSpace
open Zpd.PaperM2.TransversalScalar
open Zpd.PaperM2.CrossMatchingScalar
open Zpd.PaperM2.CrossMatchingResidualDefect
open Zpd.PaperM2.TwoMatchingClassResidual

universe u
variable {F : Type u} [Field F]

/-- **Forced remainder detection at the destination scalar.**  Isolate a
common-matching component on the initial block `T`, transport it to another
minimum cover `V`, and let `lam` be the full local scalar on `V`.  If the
initial full ratio differs from `lam`, then at the transported word the
remainder residual is the explicit opposite defect and is nonzero.  The
selected word also witnesses canonical `Detected` of the remainder residual
on `V`.

Only the destination local scalar equation is used; neither allowedness of
`V` nor a `PartitionProp` premise is necessary for this algebraic statement. -/
theorem exists_remainder_residual_eq_opposite_defect_of_isolatedBlock {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0)
    (hVscalar : ∀ ξ, partSum (evalList Ds + β₀) V ξ =
      lam * partSum (evalList Cs + α₀) V ξ)
    (hgap : detectedScalar (evalList Cs + α₀) T σ
      (evalList Ds + β₀) ≠ lam) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual α₀ β₀ lam) V ρ =
        (lam - detectedScalar (evalList Cs + α₀) T σ
          (evalList Ds + β₀)) * partSum (evalList Cs) V ρ ∧
      partSum (residual α₀ β₀ lam) V ρ ≠ 0 ∧
      Detected (residual α₀ β₀ lam) V := by
  -- Transport the component and retain P148's exact remainder-plus-defect
  -- decomposition at the destination scalar `lam`.
  obtain ⟨ρ, hρ, hdecomp⟩ := exists_partSum_residual_decomposition_of_isolatedBlock
    Cs Ds α₀ β₀ hCs hDs lam hP hTcard hVcard hT hV hσ hα₀ hβ₀
  -- The destination scalar equation makes the full residual block sum zero.
  have hfullzero : partSum
      (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) V ρ = 0 := by
    rw [partSum_residual, hVscalar ρ]
    exact sub_self _
  -- Hence the remainder and the transported component defect add to zero.
  have hsum : partSum (residual α₀ β₀ lam) V ρ +
      (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam) *
        partSum (evalList Cs) V ρ = 0 := hdecomp.symm.trans hfullzero
  -- Solve for the remainder.  The sign is now `lam - lam0`, opposite to the
  -- component defect in the original decomposition.
  have hrem : partSum (residual α₀ β₀ lam) V ρ =
      (lam - detectedScalar (evalList Cs + α₀) T σ
        (evalList Ds + β₀)) * partSum (evalList Cs) V ρ := by
    have hneg : partSum (residual α₀ β₀ lam) V ρ =
        -((detectedScalar (evalList Cs + α₀) T σ
          (evalList Ds + β₀) - lam) * partSum (evalList Cs) V ρ) :=
      eq_neg_of_add_eq_zero_left hsum
    calc
      partSum (residual α₀ β₀ lam) V ρ =
          -((detectedScalar (evalList Cs + α₀) T σ
            (evalList Ds + β₀) - lam) * partSum (evalList Cs) V ρ) := hneg
      _ = (lam - detectedScalar (evalList Cs + α₀) T σ
          (evalList Ds + β₀)) * partSum (evalList Cs) V ρ := by
        rw [← neg_mul, neg_sub]
  -- Both factors are nonzero: the scalar gap was assumed and transport gave
  -- a nonzero component source block.  No full-source factor occurs here.
  have hgap' : lam - detectedScalar (evalList Cs + α₀) T σ
      (evalList Ds + β₀) ≠ 0 := sub_ne_zero.mpr (Ne.symm hgap)
  have hremNe : partSum (residual α₀ β₀ lam) V ρ ≠ 0 := by
    rw [hrem]
    exact mul_ne_zero hgap' hρ
  -- The same selected word is a canonical detection witness on `V`.
  have hdet : Detected (residual α₀ β₀ lam) V := ⟨ρ, hremNe⟩
  exact ⟨ρ, hρ, hrem, hremNe, hdet⟩

/-- **Scalar synchronization from destination remainder vanishing.**  Under
the same isolated-component transport hypotheses, if the full destination
block has scalar `lam` and the remainder's `lam`-residual vanishes at every
word of that block, then the initial full ratio is necessarily `lam`.

This is the contrapositive of the forced-defect theorem.  It retains arbitrary
remainder terms away from the destination block and makes no claim about
cancellation on other covers. -/
theorem detectedScalar_eq_of_isolatedBlock_of_remainder_residual_eq_zero {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0)
    (hVscalar : ∀ ξ, partSum (evalList Ds + β₀) V ξ =
      lam * partSum (evalList Cs + α₀) V ξ)
    (hremzero : ∀ ρ, partSum (residual α₀ β₀ lam) V ρ = 0) :
    detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) = lam := by
  -- A strict scalar gap would force a nonzero destination remainder, contrary
  -- to the pointwise zero hypothesis.
  by_contra hgap
  obtain ⟨ρ, _hρ, _hrem, hremNe, _hdet⟩ :=
    exists_remainder_residual_eq_opposite_defect_of_isolatedBlock
      Cs Ds α₀ β₀ hCs hDs lam hP hTcard hVcard hT hV hσ hα₀ hβ₀
        hVscalar hgap
  exact hremNe (hremzero ρ)

/-- **Cube-list form of forced remainder detection.**  Noncoverage isolates
the common component only on the initial block.  On the destination block the
remainder matchings may be covered and may cancel internally.  A destination
scalar gap nevertheless produces an explicit nonzero remainder residual and
canonical residual detection there. -/
theorem exists_remainder_residual_eq_opposite_defect_of_not_pairCover
    {m t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hVscalar : ∀ ξ, partSum (evalList (Ds ++ Gs)) V ξ =
      lam * partSum (evalList (Cs ++ Es)) V ξ)
    (hgap : detectedScalar (evalList (Cs ++ Es)) T σ
      (evalList (Ds ++ Gs)) ≠ lam) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList Es) (evalList Gs) lam) V ρ =
        (lam - detectedScalar (evalList (Cs ++ Es)) T σ
          (evalList (Ds ++ Gs))) * partSum (evalList Cs) V ρ ∧
      partSum (residual (evalList Es) (evalList Gs) lam) V ρ ≠ 0 ∧
      Detected (residual (evalList Es) (evalList Gs) lam) V := by
  -- Initial noncoverage gives exactly the two zero remainder blocks required
  -- by the arbitrary-remainder theorem.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  -- Expose function addition in the destination scalar, initial ratio, and
  -- goal, then invoke the general forced-defect theorem.
  rw [evalList_append, evalList_append] at hVscalar hgap ⊢
  exact exists_remainder_residual_eq_opposite_defect_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs lam hP hTcard hVcard
      hT hV hσ hEszero hGszero hVscalar hgap

/-- **Two-ended cube-list scalar synchronization.**  If every remainder
matching is uncovered on both the initial and destination blocks, and the
full destination block has scalar `lam`, then the initial full ratio equals
`lam`.  This uses only the exact block-vanishing consequences of noncoverage;
it does not infer a detection union. -/
theorem detectedScalar_evalList_append_eq_of_not_pairCover_both
    {m t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hEsT : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGsT : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    (hEsV : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) V)
    (hGsV : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hVscalar : ∀ ξ, partSum (evalList (Ds ++ Gs)) V ξ =
      lam * partSum (evalList (Cs ++ Es)) V ξ) :
    detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)) = lam := by
  -- Isolate the initial component using noncoverage on `T`.
  have hEszeroT := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEsT σ
  have hGszeroT := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGsT σ
  -- Noncoverage on `V` makes the complete remainder residual zero at every
  -- destination word, with no nonzero-coefficient assumption.
  have hremzero : ∀ ρ, partSum (residual (evalList Es) (evalList Gs) lam) V ρ = 0 := by
    intro ρ
    have hEszeroV := partSum_evalList_eq_zero_of_forall_not_pairCover Es V hEsV ρ
    have hGszeroV := partSum_evalList_eq_zero_of_forall_not_pairCover Gs V hGsV ρ
    rw [partSum_residual, hEszeroV, hGszeroV, mul_zero, sub_self]
  -- Rewrite the list splittings and apply the arbitrary-remainder scalar
  -- synchronization theorem.
  rw [evalList_append, evalList_append] at hVscalar ⊢
  exact detectedScalar_eq_of_isolatedBlock_of_remainder_residual_eq_zero
    Cs Ds (evalList Es) (evalList Gs) hCs hDs lam hP hTcard hVcard
      hT hV hσ hEszeroT hGszeroT hVscalar hremzero

/-- The detected scalar is the displayed local ratio whenever the source
block is nonzero.  This division-free normalization is used to turn the
abstract `detectedScalar` synchronization theorem into an equality of the
actual scalars in a canonical target-four configuration. -/
lemma detectedScalar_eq_of_target_eq {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (lam0 : F) (T : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (hσ : partSum α T σ ≠ 0)
    (htarget : partSum β T σ = lam0 * partSum α T σ) :
    detectedScalar α T σ β = lam0 := by
  -- Expand the ratio and cancel the nonzero source block on the right.
  unfold detectedScalar
  change partSum β T σ * (partSum α T σ)⁻¹ = lam0
  rw [htarget, mul_assoc, mul_inv_cancel₀ hσ, mul_one]

/-- **Residual detection of one matching class requires a cover.**  If every
source and target cube has the same label matching `Q`, then on a set not
covering `Q` both complete block sums vanish.  Their residual therefore has
no detection witness.  No nonzero-coefficient hypothesis is needed. -/
theorem not_detected_residual_evalList_of_not_pairCover {m t : ℕ}
    {Q : Finset (Finset (Fin m))} {Es Gs : List (CubeTerm F m t)}
    (hEclass : CommonMatchingClass Q Es)
    (hGclass : CommonMatchingClass Q Gs) (lam : F)
    {V : Finset (Fin m)} (hQV : ¬ PairCover Q V) :
    ¬ Detected (residual (evalList Es) (evalList Gs) lam) V := by
  -- Noncoverage of the common matching gives noncoverage of every constituent
  -- cube in both lists.
  have hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) V := by
    intro E hE hcover
    apply hQV
    rw [← hEclass E hE]
    exact hcover
  have hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) V := by
    intro G hG hcover
    apply hQV
    rw [← hGclass G hG]
    exact hcover
  -- Both source and target block sums vanish at every word on `V`.
  have hzero : ∀ ρ, partSum (residual (evalList Es) (evalList Gs) lam) V ρ = 0 := by
    intro ρ
    have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es V hEs ρ
    have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs V hGs ρ
    rw [partSum_residual, hEszero, hGszero, mul_zero, sub_self]
  -- A canonical detection witness would contradict the displayed vanishing.
  intro hdet
  obtain ⟨ρ, hρ⟩ := hdet
  exact hρ (hzero ρ)

/-- **A scalar gap forces a common cover.**  Split both source and target
expansions into a common-`P` component and a common-`Q` remainder.  Suppose
`Q` is uncovered on the isolated initial minimum `P`-transversal `T`.  If the
full destination block has scalar `lam` different from the initial ratio,
then the destination minimum `P`-transversal `V` must cover `Q`.

This is a geometric consequence of the forced remainder residual, not a
cross-matching cancellation or detection-union assertion. -/
theorem pairCover_right_of_scalar_gap_of_twoMatchingClasses {m t : ℕ}
    (Cs Ds Es Gs : List (CubeTerm F m t))
    {P Q : Finset (Finset (Fin m))}
    (hCclass : CommonMatchingClass P Cs)
    (hDclass : CommonMatchingClass P Ds)
    (hEclass : CommonMatchingClass Q Es)
    (hGclass : CommonMatchingClass Q Gs)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hQT : ¬ PairCover Q T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hVscalar : ∀ ξ, partSum (evalList (Ds ++ Gs)) V ξ =
      lam * partSum (evalList (Cs ++ Es)) V ξ)
    (hgap : detectedScalar (evalList (Cs ++ Es)) T σ
      (evalList (Ds ++ Gs)) ≠ lam) : PairCover Q V := by
  -- The class equations turn initial `Q`-noncoverage into the constituentwise
  -- hypotheses of the forced-defect theorem.
  have hEsT : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T := by
    intro E hE hcover
    apply hQT
    rw [← hEclass E hE]
    exact hcover
  have hGsT : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T := by
    intro G hG hcover
    apply hQT
    rw [← hGclass G hG]
    exact hcover
  -- If `Q` were also uncovered on `V`, the remainder residual would be
  -- undetected there, contradicting the forced destination detection.
  by_contra hQV
  obtain ⟨ρ, _hρ, _hrem, _hremNe, hdet⟩ :=
    exists_remainder_residual_eq_opposite_defect_of_not_pairCover
      Cs Ds Es Gs hCclass hDclass lam hP hTcard hVcard hT hV
        hEsT hGsT hσ hVscalar hgap
  have hnot := not_detected_residual_evalList_of_not_pairCover
    hEclass hGclass lam hQV
  exact hnot hdet

/-- **Scalar synchronization away from the second matching.**  Under the
same two-class splitting, if `Q` is uncovered at both minimum `P`-transversal
endpoints, then the initial full ratio equals the full destination scalar.
Only the unresolved common-cover case can therefore carry a scalar gap. -/
theorem detectedScalar_evalList_append_eq_of_twoMatchingClasses_of_not_pairCover
    {m t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P Q : Finset (Finset (Fin m))}
    (hCclass : CommonMatchingClass P Cs)
    (hDclass : CommonMatchingClass P Ds)
    (hEclass : CommonMatchingClass Q Es)
    (hGclass : CommonMatchingClass Q Gs)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hQT : ¬ PairCover Q T) (hQV : ¬ PairCover Q V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hVscalar : ∀ ξ, partSum (evalList (Ds ++ Gs)) V ξ =
      lam * partSum (evalList (Cs ++ Es)) V ξ) :
    detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)) = lam := by
  -- A gap would force a `Q`-cover on `V`, contrary to the second noncoverage
  -- hypothesis.
  by_contra hgap
  have hcover := pairCover_right_of_scalar_gap_of_twoMatchingClasses
    Cs Ds Es Gs hCclass hDclass hEclass hGclass lam hP hTcard hVcard
      hT hV hQT hσ hVscalar hgap
  exact hQV hcover

/-- **Target-minimal-four exclusion in the two-class non-common-cover case.**
Assume the source and target have fixed expansions split into a common-`P`
component and a common-`Q` remainder.  Let the zero-scalar four-set `A` and a
target-minimal four-set `C` both be minimum `P`-transversals, with `Q`
uncovered on both.  A nonzero source component on `A` then gives an immediate
contradiction: scalar synchronization forces the nonzero scalar of `C` to be
zero.

This is a proved, explicitly hypothesis-qualified branch of
`TargetMinimalFourExclusion`.  The remaining case is precisely when the
required common-matching isolation is unavailable or the destination covers
`Q`; no general two-class decomposition is asserted. -/
theorem false_of_target_minimalDetected_four_of_twoMatchingClasses_of_not_pairCover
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
    (hQA : ¬ PairCover Q A) (hQC : ¬ PairCover Q C)
    {σ : Equiv.Perm (Fin 10)} (hσ : partSum (evalList Cs) A σ ≠ 0) : False := by
  -- The canonical target-four incidence theorem supplies the nonzero scalar
  -- and its local block equation on `C`.
  obtain ⟨lamC, _hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  obtain ⟨_hAmin, _hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  -- Rewrite the zero block equation in the multiplicative form expected by
  -- the scalar-normalization lemma.
  have hA : ∀ ξ, partSum β A ξ = 0 * partSum α A ξ := by
    intro ξ
    rw [hAzero ξ, zero_mul]
  -- Initial `Q`-noncoverage makes both remainder block sums vanish at `σ`.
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
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es A hEsA σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs A hGsA σ
  -- The full source on `A` is therefore the nonzero component source.
  have hfullσ : partSum (evalList (Cs ++ Es)) A σ ≠ 0 := by
    rw [evalList_append, partSum_add, hEszero, add_zero]
    exact hσ
  -- Transfer the canonical local scalar equations to the fixed expansions.
  have hAscalar : partSum (evalList (Ds ++ Gs)) A σ =
      0 * partSum (evalList (Cs ++ Es)) A σ := by
    rw [← hα, ← hβ]
    exact hA σ
  have hCscalar : ∀ ξ, partSum (evalList (Ds ++ Gs)) C ξ =
      lamC * partSum (evalList (Cs ++ Es)) C ξ := by
    intro ξ
    rw [← hα, ← hβ]
    exact hC ξ
  -- On two non-common covers the destination-defect theorem synchronizes the
  -- detected scalar with `lamC`.  The zero local ratio on `A` identifies the
  -- same detected scalar with zero.
  have hsync := detectedScalar_evalList_append_eq_of_twoMatchingClasses_of_not_pairCover
    Cs Ds Es Gs hCclass hDclass hEclass hGclass lamC hPmatch
      hAcardP hCcardP hAP hCP hQA hQC hσ hCscalar
  have hzero : detectedScalar (evalList (Cs ++ Es)) A σ
      (evalList (Ds ++ Gs)) = 0 :=
    detectedScalar_eq_of_target_eq (evalList (Cs ++ Es)) (evalList (Ds ++ Gs))
      0 A σ hfullσ hAscalar
  have hzeroLam : (0 : F) = lamC := hzero.symm.trans hsync
  exact hlamC hzeroLam.symm

end Zpd.PaperM2.CrossMatchingDestinationDefect
