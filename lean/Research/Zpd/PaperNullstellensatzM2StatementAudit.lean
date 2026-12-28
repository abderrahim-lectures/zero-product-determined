import Research.Zpd.PaperNullstellensatzM2DepthFourAudit
import Research.Zpd.PaperNullstellensatzM2DepthFourLower

/-!
# Statement audit: field descent and the exact mixed case at `q = 5`

The canonical depth-four wrapper quantifies over every field.  Scalar
extension shows that it is enough to assume the depth-four property over
infinite fields.  At the first open boundary, the two canonical extreme-case
theorems reduce the whole depth-four property to the configuration having
minimal detected sets of both cardinalities four and five.

No part of either remaining premise is asserted here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.StatementAudit

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourReduction
open Zpd.PaperM2.FieldExtension

universe u

/-- The low-margin kernel is preserved by every field extension. -/
lemma lowMarginKernel_scalarExtend
    {F K : Type u} [Field F] [Field K] [Algebra F K]
    {m t : ℕ} {α : Equiv.Perm (Fin m) → F}
    (hK : LowMarginKernel α t) :
    LowMarginKernel (scalarExtend K α) t := by
  intro U hUcard σ
  rw [partSum_scalarExtend, hK U hUcard σ, map_zero]

/-- Depth-four scalarity descends along every field extension. -/
theorem depthFourPartitionProperty_of_fieldExtension
    {F K : Type u} [Field F] [Field K] [Algebra F K] {q : ℕ}
    (h : DepthFourPartitionProperty K q) :
    DepthFourPartitionProperty F q := by
  intro α β hP hK
  apply Zpd.PaperM2.DirectAlgebra.exists_smul_of_scalarExtend (K := K)
  exact h (scalarExtend K α) (scalarExtend K β)
    (Zpd.PaperM2.DirectAlgebra.partitionProp_scalarExtend hP)
    (lowMarginKernel_scalarExtend hK)

/-- The full corrected source theorem follows from depth-four scalarity over
infinite fields alone.  The algebraic closure supplies the extension for every
finite or infinite base field. -/
theorem paper_thm_source_statement_of_depthFour_infiniteFields
    (h4 : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      5 ≤ q → DepthFourPartitionProperty L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro M _instM _instInfinite
  exact partitionLemma_evenBoundary_of_depthFour (h4 M q hq)

/-- Likewise, reduced zero-total middle connectivity is needed only over
infinite fields in the canonical final assembly. -/
theorem paper_thm_source_statement_of_reducedZeroTotal_infiniteFields
    (hred : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      5 ≤ q → Zpd.PaperM2.SupportSurgery.ReducedZeroTotalMiddleConnected L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro M _instM _instInfinite
  have hq1 : 1 ≤ q := by omega
  exact Zpd.PaperM2.DepthFourAudit.partitionLemma_evenBoundary_of_reduced
    hq1 (hred M q hq)

/-- The only unresolved configuration at `(q,d,m) = (5,7,10)`: both ranks of
inclusion-minimal detected sets occur.  The two existence hypotheses are
explicit and no global scalar is assumed. -/
def MixedDepthFourPartitionProperty (F : Type*) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 →
      LowMarginKernel α 4 →
        (∃ A : Finset (Fin 10), MinimalDetected α A ∧ A.card = 4) →
        (∃ T : Finset (Fin 10), MinimalDetected α T ∧ T.card = 5) →
        ∃ lam : F, β = lam • α

/-- At the ten-label depth-four boundary, every inclusion-minimal detected set
has cardinality four or five. -/
lemma card_eq_four_or_five_of_minimalDetected
    {F : Type*} [Field F] {α : Equiv.Perm (Fin 10) → F}
    {T : Finset (Fin 10)} (hK : LowMarginKernel α 4)
    (hmin : MinimalDetected α T) : T.card = 4 ∨ T.card = 5 := by
  have hle : T.card ≤ 5 :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
      (q := 5) hmin
  have hge : 4 ≤ T.card := by
    by_contra hnot
    have hlt : T.card < 4 := Nat.lt_of_not_ge hnot
    obtain ⟨σ, hσ⟩ := hmin.1
    exact hσ (hK T hlt σ)
  have hfinal : T.card = 4 ∨ T.card = 5 := by omega
  exact hfinal

/-- The mixed rank-four/rank-five case is sufficient for the entire depth-four
property at `q = 5`; the other two branches are exactly the canonical extreme
cases already proved. -/
theorem depthFourPartitionProperty_five_of_mixed
    {F : Type*} [Field F] (hMixed : MixedDepthFourPartitionProperty F) :
    DepthFourPartitionProperty F 5 := by
  intro α β hP hK
  by_cases h4 : ∃ T : Finset (Fin 10), MinimalDetected α T ∧ T.card = 4
  · by_cases h5 : ∃ T : Finset (Fin 10), MinimalDetected α T ∧ T.card = 5
    · exact hMixed α β hP hK h4 h5
    · apply Zpd.PaperM2.DepthFourLower.exists_smul_of_partitionProp_of_all_minimalDetected_card_four
        hP
      intro T hTmin
      rcases card_eq_four_or_five_of_minimalDetected hK hTmin with hT4 | hT5
      · exact hT4
      · exact (h5 ⟨T, hTmin, hT5⟩).elim
  · apply Zpd.PaperM2.DepthFourLower.exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
      hP hK
    intro T hTmin hTcard
    exact h4 ⟨T, hTmin, hTcard⟩

/-- Thus the canonical first open depth-four instance is logically equivalent
to its explicitly mixed configuration, with no strengthening hidden in the
new predicate. -/
theorem depthFourPartitionProperty_five_iff_mixed
    {F : Type*} [Field F] :
    DepthFourPartitionProperty F 5 ↔ MixedDepthFourPartitionProperty F := by
  constructor
  · intro h α β hP hK _h4 _h5
    exact h α β hP hK
  · exact depthFourPartitionProperty_five_of_mixed

/-- A purely combinatorial form of the mixed case: no second vector and no
partition proportionality hypothesis occurs. -/
def MixedDepthFourMiddleConnected (F : Type*) [Field F] : Prop :=
  ∀ α : Equiv.Perm (Fin 10) → F,
    LowMarginKernel α 4 →
      (∃ A : Finset (Fin 10), MinimalDetected α A ∧ A.card = 4) →
      (∃ T : Finset (Fin 10), MinimalDetected α T ∧ T.card = 5) →
      MiddleConnected α 5 (5 + 1)

/-- At `(q,d,m) = (5,7,10)`, detected middle connectivity gives global
proportionality through the canonical even active graph and singleton cover. -/
theorem exists_smul_of_partitionProp_of_middleConnected_five
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hmid : MiddleConnected α 5 (5 + 1)) :
    ∃ lam : F, β = lam • α := by
  have hactive : ActiveConnected α (5 + 1) :=
    activeConnected_of_middleConnected_even (q := 5)
      (of_decide_eq_true rfl) hmid
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  have hmin : min (7 - 1) 10 = 5 + 1 := of_decide_eq_true rfl
  have hcover' : SingletonCover 10 (5 + 1) := by
    rw [← hmin]
    exact hcover
  have hu : 5 + 1 < 7 := of_decide_eq_true rfl
  exact exists_smul_of_activeConnected hu hcover' hactive hP

/-- Mixed middle connectivity supplies the mixed scalar property. -/
theorem mixedDepthFourPartitionProperty_of_middleConnected
    {F : Type*} [Field F] (hmid : MixedDepthFourMiddleConnected F) :
    MixedDepthFourPartitionProperty F := by
  intro α β hP hK h4 h5
  exact exists_smul_of_partitionProp_of_middleConnected_five hP
    (hmid α hK h4 h5)

/-- Consequently the whole first open depth-four instance reduces to a
middle-graph assertion only for vectors having both minimal ranks. -/
theorem depthFourPartitionProperty_five_of_mixed_middleConnected
    {F : Type*} [Field F] (hmid : MixedDepthFourMiddleConnected F) :
    DepthFourPartitionProperty F 5 := by
  exact depthFourPartitionProperty_five_of_mixed
    (mixedDepthFourPartitionProperty_of_middleConnected hmid)

/-- Equivalent formulation at the concrete first open pure partition boundary. -/
theorem partitionLemma_seven_ten_of_mixed
    {F : Type*} [Field F] (hMixed : MixedDepthFourPartitionProperty F) :
    PartitionLemma F 7 10 := by
  have h4 : DepthFourPartitionProperty F 5 :=
    depthFourPartitionProperty_five_of_mixed hMixed
  exact partitionLemma_evenBoundary_of_depthFour h4

end Zpd.PaperM2.StatementAudit
