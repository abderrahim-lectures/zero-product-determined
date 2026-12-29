import Research.Zpd.PaperNullstellensatzM2DepthFourReduction

/-!
# Proportionality from pairwise unions of minimal detected sets

If every two inclusion-minimal detected sets have an allowed union, then the
canonical union graph is connected.  In particular, this happens whenever
`2 * T.card < d` for every minimal detected set `T`.  At the even boundary
`(m,d) = (2*q,q+2)`, this closes the uniform minimal-four stratum for every
`q ≥ 7`.  No cube-expansion, detection-union, or support assumption is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MinimalUnionClosure

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourReduction

variable {m d q : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- Pairwise allowed unions of inclusion-minimal detected sets give union
connectivity of the entire detected family. -/
theorem detectedUnionConnected_of_minimalDetected_union
    (h : ∀ T V : Finset (Fin m), MinimalDetected α T → MinimalDetected α V →
      (T ∪ V).card < d) : DetectedUnionConnected α d := by
  rw [detectedUnionConnected_iff_minimalDetectedUnionConnected]
  intro T V hTmin hVmin hTcard hVcard
  have hstep : UnionStep α d T V :=
    ⟨hTcard, hVcard, hTmin.1, hVmin.1, h T V hTmin hVmin⟩
  exact Relation.ReflTransGen.single hstep

/-- Pairwise allowed unions of inclusion-minimal detected sets force global
proportionality in the paper's source range. -/
theorem exists_smul_of_partitionProp_of_minimalDetected_union
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d)
    (h : ∀ T V : Finset (Fin m), MinimalDetected α T → MinimalDetected α V →
      (T ∪ V).card < d) : ∃ lam : F, β = lam • α := by
  have hconn : DetectedUnionConnected α d :=
    detectedUnionConnected_of_minimalDetected_union h
  exact exists_smul_of_unionConnected_source hd hm hsource hP hconn

/-- A uniform strict half-dimension bound on minimal detected sets supplies
the pairwise union hypothesis. -/
theorem detectedUnionConnected_of_minimalDetected_two_mul_card_lt
    (h : ∀ T : Finset (Fin m), MinimalDetected α T → 2 * T.card < d) :
    DetectedUnionConnected α d := by
  apply detectedUnionConnected_of_minimalDetected_union
  intro T V hTmin hVmin
  have hle : (T ∪ V).card ≤ T.card + V.card := Finset.card_union_le T V
  have hT := h T hTmin
  have hV := h V hVmin
  have hfinal : (T ∪ V).card < d := by
    omega; done
  exact hfinal

/-- If every inclusion-minimal detected set has cardinality strictly less
than `d/2`, then partition proportionality implies global proportionality. -/
theorem exists_smul_of_partitionProp_of_minimalDetected_two_mul_card_lt
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d)
    (h : ∀ T : Finset (Fin m), MinimalDetected α T → 2 * T.card < d) :
    ∃ lam : F, β = lam • α := by
  have hconn : DetectedUnionConnected α d :=
    detectedUnionConnected_of_minimalDetected_two_mul_card_lt h
  exact exists_smul_of_unionConnected_source hd hm hsource hP hconn

/-- Matrix zero-locus form of the strict half-dimension closure. -/
theorem exists_smul_of_zeroLocus_of_minimalDetected_two_mul_card_lt
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (h : ∀ T : Finset (Fin m), MinimalDetected f T → 2 * T.card < d) :
    ∃ lam : F, g = lam • f := by
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_partitionProp_of_minimalDetected_two_mul_card_lt
    hd hm hsource hP h

/-- Even-boundary form of the strict half-dimension closure. -/
theorem exists_smul_of_evenBoundary_of_minimalDetected_two_mul_card_lt
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (h : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T →
      2 * T.card < q + 2) : ∃ lam : F, β = lam • α := by
  have hd : 2 ≤ q + 2 := by
    omega; done
  have hm : 1 ≤ 2 * q := by
    omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by
    omega; done
  exact exists_smul_of_partitionProp_of_minimalDetected_two_mul_card_lt
    hd hm hsource hP h

/-- At every even boundary with `q ≥ 7`, uniform inclusion-minimal detected
four-sets have pairwise allowed unions and hence force proportionality. -/
theorem exists_smul_of_evenBoundary_of_all_minimalDetected_card_four
    {q : ℕ} (hq : 7 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (honly : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card = 4) :
    ∃ lam : F, β = lam • α := by
  have hq1 : 1 ≤ q := by
    omega; done
  apply exists_smul_of_evenBoundary_of_minimalDetected_two_mul_card_lt hq1 hP
  intro T hTmin
  have hcard := honly T hTmin
  have hfinal : 2 * T.card < q + 2 := by
    omega; done
  exact hfinal

/-- The uniform minimal-four special case of `DepthFourPartitionProperty`.
The low-margin hypothesis is retained so this is directly a depth-four
interface, although the stronger union argument does not need it. -/
def UniformFourDepthFourPartitionProperty (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) →
      Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4 →
        (∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card = 4) →
          ∃ lam : F, β = lam • α

/-- The uniform-four depth-four property is unconditional for every `q ≥ 7`. -/
theorem uniformFourDepthFourPartitionProperty_of_seven_le
    {q : ℕ} (hq : 7 ≤ q) : UniformFourDepthFourPartitionProperty F q := by
  intro α β hP _hK honly
  exact exists_smul_of_evenBoundary_of_all_minimalDetected_card_four hq hP honly

/-- A minimal detected set in the depth-four low-margin kernel has at least
four labels. -/
theorem four_le_card_of_lowMarginKernel_four
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (hK : Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4)
    {T : Finset (Fin (2 * q))} (hTmin : MinimalDetected α T) : 4 ≤ T.card := by
  by_contra hnot
  have hcard : T.card < 4 := Nat.lt_of_not_ge hnot
  obtain ⟨σ, hσ⟩ := hTmin.1
  exact hσ (hK T hcard σ)

/-- A non-four minimal detected set in the depth-four low-margin kernel has
at least five labels. -/
theorem five_le_card_of_lowMarginKernel_four_of_ne_four
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (hK : Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4)
    {T : Finset (Fin (2 * q))} (hTmin : MinimalDetected α T)
    (hne : T.card ≠ 4) : 5 ≤ T.card := by
  have hfour := four_le_card_of_lowMarginKernel_four hK hTmin
  have hfinal : 5 ≤ T.card := by
    omega; done
  exact hfinal

/-- The depth-four property restricted to sources having a minimal detected
set of cardinality at least five.  The existence hypothesis is explicit and
is used only to formulate the exact remaining branch. -/
def HigherMinimalDepthFourPartitionProperty (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) →
      Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4 →
        (∃ T : Finset (Fin (2 * q)), MinimalDetected α T ∧ 5 ≤ T.card) →
          ∃ lam : F, β = lam • α

/-- For `q ≥ 7`, the entire depth-four partition property is exactly its
higher-minimal-rank branch: the complementary uniform-four branch is closed
by pairwise allowed unions. -/
theorem depthFourPartitionProperty_iff_higherMinimal_of_seven_le
    {q : ℕ} (hq : 7 ≤ q) :
    DepthFourPartitionProperty F q ↔ HigherMinimalDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK _hhigher
    exact h α β hP hK
  · intro hHigher α β hP hK
    by_cases honly : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card = 4
    · exact exists_smul_of_evenBoundary_of_all_minimalDetected_card_four hq hP honly
    · push Not at honly
      obtain ⟨T, hTmin, hTne⟩ := honly
      have h5 : 5 ≤ T.card :=
        five_le_card_of_lowMarginKernel_four_of_ne_four hK hTmin hTne
      exact hHigher α β hP hK ⟨T, hTmin, h5⟩

end Zpd.PaperM2.MinimalUnionClosure
