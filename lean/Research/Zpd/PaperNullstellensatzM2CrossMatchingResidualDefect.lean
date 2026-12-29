import Research.Zpd.PaperNullstellensatzM2CrossMatchingScalar

/-!
# The residual defect after cross-matching scalar transport

`CrossMatchingScalar` transports the ratio of an isolated common-matching
component from one minimum transversal to every other minimum transversal. Its
one-way residual theorem then studies the component, while its two-way theorem
requires both remainders to vanish on the whole destination block.

This module records the exact coefficient relation at the transported word,
with no destination-vanishing hypothesis. If `lam0` is the transported ratio,
the component residual at `lam` is `(lam0 - lam)` times its nonzero source
block. Consequently the full residual is the arbitrary remainder residual plus
this displayed defect. All remainder terms and internal cancellation are
retained. In particular, vanishing of the remainder residual at the single
transported word suffices to transport full residual nonvanishing; no
remainder noncoverage or detection union is asserted on the destination.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CrossMatchingResidualDefect

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.PartitionRelationSpace
open Zpd.PaperM2.TransversalScalar
open Zpd.PaperM2.CrossMatchingScalar

universe u
variable {F : Type u} [Field F]

/-- **Additive residual-defect identity.** If the component target block is
`lam0` times its source block, then subtracting `lam` from the full target
leaves the remainder residual plus `(lam0 - lam)` times the component source.
The remainders are arbitrary, and no noncancellation premise is used. -/
lemma partSum_residual_add_eq_of_target_eq {m : ℕ}
    (α β α₀ β₀ : Equiv.Perm (Fin m) → F) (lam0 lam : F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (htarget : partSum β U σ = lam0 * partSum α U σ) :
    partSum (residual (α + α₀) (β + β₀) lam) U σ =
      partSum (residual α₀ β₀ lam) U σ +
        (lam0 - lam) * partSum α U σ := by
  -- Expand all three residuals and the two function additions before using
  -- the transported component ratio.
  calc
    partSum (residual (α + α₀) (β + β₀) lam) U σ =
        (partSum β U σ + partSum β₀ U σ) -
          lam * (partSum α U σ + partSum α₀ U σ) := by
      rw [partSum_residual, partSum_add, partSum_add]
    _ = (partSum β₀ U σ - lam * partSum α₀ U σ) +
          (lam0 - lam) * partSum α U σ := by
      rw [htarget]
      ring
    _ = partSum (residual α₀ β₀ lam) U σ +
          (lam0 - lam) * partSum α U σ := by
      rw [partSum_residual]

/-- **Cross-matching residual decomposition.** Isolate a common-matching
component at the initial block, but impose nothing on either remainder at the
destination. Scalar transport chooses a destination word with nonzero
component source, and the full residual there has the exact remainder-plus-
defect decomposition. -/
theorem exists_partSum_residual_decomposition_of_isolatedBlock {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) V ρ =
        partSum (residual α₀ β₀ lam) V ρ +
          (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam) *
            partSum (evalList Cs) V ρ := by
  -- Transport the initial full ratio to a component-detected word over `V`.
  obtain ⟨ρ, hρ, hratio⟩ :=
    exists_detectedScalar_eq_of_common_matching_of_isolatedBlock
      Cs Ds α₀ β₀ hCs hDs hP hTcard hVcard hT hV hσ hα₀ hβ₀
  refine ⟨ρ, hρ, ?_⟩
  -- Divide-free reconstruction of the component target block uses the proved
  -- nonzero component source block, so it is valid in every field.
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
  -- The algebraic defect identity now applies with `lam0` equal to the full
  -- initial ratio; the destination remainders are left completely arbitrary.
  exact partSum_residual_add_eq_of_target_eq
    (evalList Cs) (evalList Ds) α₀ β₀
    (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀)) lam V ρ htarget

/-- Cube-list form of the residual decomposition. Noncoverage is used only on
the initial block `T`, exactly where it makes both remainders vanish. The
formula holds on every minimum `P`-cover `V`, including covers of remainder
matchings. -/
theorem exists_partSum_residual_decomposition_evalList_append_of_not_pairCover
    {m t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) lam) V ρ =
        partSum (residual (evalList Es) (evalList Gs) lam) V ρ +
          (detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)) - lam) *
            partSum (evalList Cs) V ρ := by
  -- Initial noncoverage gives precisely the two zero block sums required by
  -- the arbitrary-remainder theorem.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  rw [evalList_append, evalList_append]
  exact exists_partSum_residual_decomposition_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs lam hP hTcard hVcard hT hV
      hσ hEszero hGszero

/-- **Pointwise-remainder nonvanishing criterion.** If the transported scalar
differs from `lam`, then at the transported word the full residual is nonzero
whenever the remainder residual vanishes there. The remainder may be nonzero
elsewhere on the same destination block and may internally cancel elsewhere. -/
theorem exists_partSum_residual_ne_zero_of_isolatedBlock {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (lam : F) (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0)
    (hgap : detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      (partSum (residual α₀ β₀ lam) V ρ = 0 →
        partSum (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) V ρ ≠ 0) := by
  -- Use the exact decomposition and retain its nonzero defect as a named
  -- factor before imposing pointwise remainder vanishing.
  obtain ⟨ρ, hρ, hdecomp⟩ := exists_partSum_residual_decomposition_of_isolatedBlock
    Cs Ds α₀ β₀ hCs hDs lam hP hTcard hVcard hT hV hσ hα₀ hβ₀
  refine ⟨ρ, hρ, ?_⟩
  intro hremainder
  have hdefect :
      (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam) *
        partSum (evalList Cs) V ρ ≠ 0 := mul_ne_zero hgap hρ
  rw [hdecomp, hremainder, zero_add]
  exact hdefect

/-- Detection on the allowed initial block supplies the nonzero scalar gap in
the preceding theorem. Thus initial full residual detection transports to full
residual nonvanishing at the selected destination word, under only the
explicit pointwise remainder-residual zero condition. -/
theorem exists_partSum_residual_ne_zero_of_detected_residual_of_isolatedBlock
    {m d t : ℕ} (Cs Ds : List (CubeTerm F m t))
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
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      (partSum (residual α₀ β₀ lam) V ρ = 0 →
        partSum (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) V ρ ≠ 0) := by
  -- The initial full source is nonzero because the isolated remainder vanishes.
  have hfullσ : partSum (evalList Cs + α₀) T σ ≠ 0 := by
    rw [partSum_add, hα₀, add_zero]
    exact hσ
  -- Convert residual detection to nonvanishing of its local scalar, then use
  -- the affine shift formula for residual targets.
  have hlocal := (detected_residualTarget_iff_localScalar_ne_zero
    hrel lam hTd hfullσ).mp hdet
  have hshift := localScalarOnTargets_residual hrel lam hfullσ
  change detectedScalar (evalList Cs + α₀) T σ
      (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) ≠ 0 at hlocal
  change detectedScalar (evalList Cs + α₀) T σ
      (residual (evalList Cs + α₀) (evalList Ds + β₀) lam) =
    detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam at hshift
  have hgap : detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀) - lam ≠ 0 := by
    rw [← hshift]
    exact hlocal
  exact exists_partSum_residual_ne_zero_of_isolatedBlock
    Cs Ds α₀ β₀ hCs hDs lam hP hTcard hVcard hT hV hσ hα₀ hβ₀ hgap

/-- Full cube-list form of initial-detection transport. The only destination
condition is the displayed pointwise vanishing of the residual of the two
remainder expansions; no destination noncoverage hypothesis is introduced. -/
theorem exists_partSum_residual_ne_zero_of_detected_residual_of_not_pairCover
    {m d t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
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
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      (partSum (residual (evalList Es) (evalList Gs) lam) V ρ = 0 →
        partSum (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) lam) V ρ ≠ 0) := by
  -- Rewrite append evaluation once, then apply the arbitrary-remainder
  -- detection theorem with the two initial noncoverage vanishing facts.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  rw [evalList_append, evalList_append] at hrel hdet ⊢
  exact exists_partSum_residual_ne_zero_of_detected_residual_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hrel lam hP hTcard hVcard
      hT hV hTd hσ hEszero hGszero hdet

/-- **Residual at the transported ratio.**  Subtracting the initial full ratio
`lam0` kills the isolated component at the transported destination word.  Thus
the full `lam0`-residual is exactly the arbitrary remainder's `lam0`-residual.
This is the low/high specialization of the general defect formula. -/
theorem exists_partSum_residual_at_detectedScalar_eq_remainder_of_isolatedBlock
    {m t : ℕ} (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList Cs + α₀) (evalList Ds + β₀)
        (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))) V ρ =
      partSum (residual α₀ β₀
        (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))) V ρ := by
  -- Specialize the defect formula to `lam = lam0`; the defect coefficient is
  -- then literally zero, with no cancellation hypothesis on the remainder.
  obtain ⟨ρ, hρ, hdecomp⟩ := exists_partSum_residual_decomposition_of_isolatedBlock
    Cs Ds α₀ β₀ hCs hDs
    (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))
    hP hTcard hVcard hT hV hσ hα₀ hβ₀
  refine ⟨ρ, hρ, ?_⟩
  rw [hdecomp, sub_self, zero_mul, add_zero]

/-- Cube-list form of residual reduction at the transported ratio.  Only the
initial noncoverage hypotheses are needed; on the destination the remainder
can cover other matchings and can cancel internally. -/
theorem exists_partSum_residual_at_detectedScalar_eq_remainder_of_not_pairCover
    {m t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList (Cs ++ Es)) (evalList (Ds ++ Gs))
        (detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)))) V ρ =
      partSum (residual (evalList Es) (evalList Gs)
        (detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)))) V ρ := by
  -- The initial noncoverage facts isolate the component, after which the
  -- arbitrary-remainder at-ratio theorem applies verbatim.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  rw [evalList_append, evalList_append]
  exact exists_partSum_residual_at_detectedScalar_eq_remainder_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hP hTcard hVcard hT hV
      hσ hEszero hGszero

/-- **Low/high scalar-gap equation for the remainder.**  Let `lam0` be the full
ratio on the isolated initial block and let `lamV` be the full ratio at any
nonzero destination reference.  At the transported word, the remainder's
`lam0`-residual equals `(lamV - lam0)` times the full source block.  The full
source factor is retained, so possible cancellation by a remainder is visible
rather than assumed away. -/
theorem exists_remainder_residual_eq_scalar_gap_of_isolatedBlock
    {m d t : ℕ} (Cs Ds : List (CubeTerm F m t))
    (α₀ β₀ : Equiv.Perm (Fin m) → F) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList Cs + α₀) (evalList Ds + β₀) d)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) (hVd : V.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hα₀ : partSum α₀ T σ = 0) (hβ₀ : partSum β₀ T σ = 0)
    {τ : Equiv.Perm (Fin m)}
    (hτ : partSum (evalList Cs + α₀) V τ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual α₀ β₀
        (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))) V ρ =
      (detectedScalar (evalList Cs + α₀) V τ (evalList Ds + β₀) -
        detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀)) *
          partSum (evalList Cs + α₀) V ρ := by
  -- First remove the isolated component by subtracting its transported ratio.
  obtain ⟨ρ, hρ, hzero⟩ :=
    exists_partSum_residual_at_detectedScalar_eq_remainder_of_isolatedBlock
      Cs Ds α₀ β₀ hCs hDs hP hTcard hVcard hT hV hσ hα₀ hβ₀
  refine ⟨ρ, hρ, ?_⟩
  -- On the allowed destination block, the residual target is reconstructed
  -- from any nonzero full-source reference, even if the source cancels at `ρ`.
  have hblock := partSum_eq_localScalarOnTargets (d := d) hVd hτ
    (residualTarget hrel
      (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))) ρ
  have hshift := localScalarOnTargets_residual hrel
    (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀)) hτ
  rw [hshift] at hblock
  change partSum (residual (evalList Cs + α₀) (evalList Ds + β₀)
      (detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀))) V ρ =
    (detectedScalar (evalList Cs + α₀) V τ (evalList Ds + β₀) -
      detectedScalar (evalList Cs + α₀) T σ (evalList Ds + β₀)) *
        partSum (evalList Cs + α₀) V ρ at hblock
  exact hzero.symm.trans hblock

/-- Full cube-list scalar-gap equation.  This is the cancellation-safe second
relation for low/high matchings: initial noncoverage isolates one component,
while the destination equation retains both the arbitrary remainder residual
and the full-source factor. -/
theorem exists_remainder_residual_eq_scalar_gap_of_not_pairCover
    {m d t : ℕ} (Cs Ds Es Gs : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList (Cs ++ Es)) (evalList (Ds ++ Gs)) d)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) (hVd : V.card < d)
    (hEs : ∀ E ∈ Es, ¬ PairCover (cubePairs E.edges E.base) T)
    (hGs : ∀ G ∈ Gs, ¬ PairCover (cubePairs G.edges G.base) T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0)
    {τ : Equiv.Perm (Fin m)}
    (hτ : partSum (evalList (Cs ++ Es)) V τ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      partSum (residual (evalList Es) (evalList Gs)
        (detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs)))) V ρ =
      (detectedScalar (evalList (Cs ++ Es)) V τ (evalList (Ds ++ Gs)) -
        detectedScalar (evalList (Cs ++ Es)) T σ (evalList (Ds ++ Gs))) *
          partSum (evalList (Cs ++ Es)) V ρ := by
  -- Rewrite the list splittings as function sums and invoke the general
  -- scalar-gap equation with the two initial zero remainder blocks.
  have hEszero := partSum_evalList_eq_zero_of_forall_not_pairCover Es T hEs σ
  have hGszero := partSum_evalList_eq_zero_of_forall_not_pairCover Gs T hGs σ
  rw [evalList_append, evalList_append] at hrel ⊢
  rw [evalList_append] at hτ
  exact exists_remainder_residual_eq_scalar_gap_of_isolatedBlock
    Cs Ds (evalList Es) (evalList Gs) hCs hDs hrel hP hTcard hVcard
      hT hV hVd hσ hEszero hGszero hτ

end Zpd.PaperM2.CrossMatchingResidualDefect
