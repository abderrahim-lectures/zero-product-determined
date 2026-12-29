import Research.Zpd.PaperNullstellensatzM2DepthFourAudit
import Research.Zpd.PaperNullstellensatzM2MinimalUnionClosure
import Research.Zpd.PaperNullstellensatzM2DepthThreeLower

/- Named arithmetic certificates end with `done`, as required by the strict
proof-block audit; suppress the corresponding linter's false-positive warning
when `omega` has already closed the certificate. -/
set_option linter.unusedTactic false

/-!
# Near-half minimal detected sets at the even boundary

Two canonical closures leave a smaller exact residual at the even boundary
`(m,d) = (2*q,q+2)`.  If every inclusion-minimal detected set is strictly
below the union threshold, pairwise allowed unions give proportionality.
Independently, if there is no minimal detected set below the middle rank
`q`, the top-cube expansion gives middle connectivity and hence
proportionality.  Therefore every non-proportional partition pair has both:

* a lower minimal detected witness, of cardinality `< q`; and
* a near-half minimal detected witness, with `q + 2 ≤ 2 * card`.

The second witness automatically has `2 * card ≤ 2 * q`.  The module turns
this pointwise obstruction into an exact reformulation of the canonical
`DepthFourPartitionProperty`, and then applies the existing final assembly to
`paper_thm_source_statement`.  No connectivity, detection-union, scalar
synchronization, or source-vanishing assertion is added beyond the cited
canonical theorems.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NearHalfMinimalAssembly

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourReduction

universe u

variable {F : Type u} [Field F]

/-- A near-half minimal detected witness at the even boundary.  The lower
bound is exactly the negation of the strict hypothesis used by the canonical
pairwise-union closure. -/
def NearHalfMinimalDetected {q : ℕ}
    (α : Equiv.Perm (Fin (2 * q)) → F) : Prop :=
  ∃ T : Finset (Fin (2 * q)),
    MinimalDetected α T ∧ q + 2 ≤ 2 * T.card

/-- The exact remaining depth-four property.  Both existence hypotheses are
kept explicit: the lower witness is what remains after top-stratum closure,
and the near-half witness is what remains after minimal-union closure. -/
def LowerNearHalfDepthFourPartitionProperty (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := q) α →
        NearHalfMinimalDetected α →
          ∃ lam : F, β = lam • α

/-- If all minimal detected sets lie strictly below the union threshold, the
canonical minimal-union theorem proves proportionality.  This closure does
not use the depth-four kernel hypothesis. -/
theorem exists_smul_of_evenBoundary_of_not_nearHalfMinimalDetected
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hno : ¬ NearHalfMinimalDetected α) : ∃ lam : F, β = lam • α := by
  apply Zpd.PaperM2.MinimalUnionClosure.exists_smul_of_evenBoundary_of_minimalDetected_two_mul_card_lt
    hq hP
  intro T hTmin
  have hnle : ¬ q + 2 ≤ 2 * T.card := by
    intro hlarge
    exact hno ⟨T, hTmin, hlarge⟩
  exact Nat.lt_of_not_ge hnle

/-- If no minimal detected set has cardinality below `q`, the canonical
 top-cube expansion gives middle connectivity.  At the even boundary this is
 equivalent to detected-union connectivity, which proves proportionality.
 No low-margin or zero-total hypothesis is needed. -/
theorem exists_smul_of_evenBoundary_of_not_hasLowerMinimalDetected
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hno : ¬ Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := q) α) :
    ∃ lam : F, β = lam • α := by
  have hmid : MiddleConnected α q (q + 1) :=
    Zpd.PaperM2.DepthThreeLower.middleConnected_of_not_hasLowerMinimalDetected hno
  have hconn : DetectedUnionConnected α (q + 2) :=
    detectedUnionConnected_of_middleConnected_even hq hmid
  have hd : 2 ≤ q + 2 := by omega; done
  have hm : 1 ≤ 2 * q := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  exact exists_smul_of_unionConnected_source hd hm hsource hP hconn

/-- **Pointwise exact obstruction.**  Every non-proportional even-boundary
partition pair has both a lower and a near-half minimal detected witness.
Each conjunct is proved by contradicting non-proportionality with one of the
two unconditional closures above. -/
theorem hasLower_and_nearHalf_of_not_exists_smul
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := q) α ∧
      NearHalfMinimalDetected α := by
  constructor
  · by_contra hno
    exact hnot (exists_smul_of_evenBoundary_of_not_hasLowerMinimalDetected hq hP hno)
  · by_contra hno
    exact hnot (exists_smul_of_evenBoundary_of_not_nearHalfMinimalDetected hq hP hno)

/-- Rank bounds for every near-half witness in the depth-four kernel.  The
lower bound four comes from low-margin vanishing, the defining near-half
bound is retained verbatim, and the last two bounds are the canonical
odd-gap/minimal-complement estimate at word length `2*q`. -/
theorem card_bounds_of_nearHalfMinimalDetected
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hK : LowMarginKernel α 4) (hTmin : MinimalDetected α T)
    (hlarge : q + 2 ≤ 2 * T.card) :
    4 ≤ T.card ∧ q + 2 ≤ 2 * T.card ∧ 2 * T.card ≤ 2 * q ∧ T.card ≤ q := by
  have hfour : 4 ≤ T.card :=
    Zpd.PaperM2.MinimalUnionClosure.four_le_card_of_lowMarginKernel_four hK hTmin
  have hdouble : 2 * T.card ≤ 2 * q := by
    have hhalf := Zpd.PaperM2.MinimalComplement.two_mul_card_le_of_minimalDetected hTmin
    exact hhalf
  have hhalf : T.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hTmin
  exact ⟨hfour, hlarge, hdouble, hhalf⟩

/-- The complete depth-four property is equivalent to its lower/near-half
residual.  The forward implication only forgets hypotheses.  Conversely, a
non-proportional pair supplies both residual hypotheses by the pointwise
obstruction theorem. -/
theorem depthFourPartitionProperty_iff_lowerNearHalf
    {q : ℕ} (hq : 1 ≤ q) :
    DepthFourPartitionProperty F q ↔ LowerNearHalfDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK _hlower _hnear
    exact h α β hP hK
  · intro h α β hP hK
    by_cases hdone : ∃ lam : F, β = lam • α
    · exact hdone
    · obtain ⟨hlower, hnear⟩ := hasLower_and_nearHalf_of_not_exists_smul hq hP hdone
      exact h α β hP hK hlower hnear

/-- Even-boundary pure partition closure from the exact residual property. -/
theorem partitionLemma_evenBoundary_of_lowerNearHalf
    {q : ℕ} (hq : 1 ≤ q) (hres : LowerNearHalfDepthFourPartitionProperty F q) :
    PartitionLemma F (q + 2) (2 * q) := by
  apply partitionLemma_evenBoundary_of_depthFour
  exact (depthFourPartitionProperty_iff_lowerNearHalf hq).mpr hres

/-- Final corrected-source assembly from the lower/near-half residual at every
open even boundary.  The canonical wrapper supplies all smaller dimensions
and right-suspension degree descent; the conclusion retains its usual
`g = lam • f` orientation through that canonical theorem. -/
theorem paper_thm_source_statement_of_lowerNearHalf
    (hres : ∀ (L : Type u) [Field L] (q : ℕ),
      5 ≤ q → LowerNearHalfDepthFourPartitionProperty L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_depthFour
  intro L _instL q hq
  have hq1 : 1 ≤ q := by omega; done
  exact (depthFourPartitionProperty_iff_lowerNearHalf (F := L) hq1).mpr
    (hres L q hq)

end Zpd.PaperM2.NearHalfMinimalAssembly
