import Research.Zpd.F4LiftRescuedCount

/-!
# Transport of rescued binary quartic classes

The rescued-class census is independent of the chosen model of a characteristic-two
field extension. In particular, the concrete computable field `F4` and the ledger's
`GaloisField 2 2` have equivalent rescued-class types. This isolates the remaining
numerical input as a computation over `F4`, without asserting its value.
-/

open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.F4LiftCount

open Zpd.FzpdM2.F4Lift
open Zpd.FzpdM2.F4Arithmetic
open Zpd.FzpdM2.F4Arithmetic.F4

variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]

/-- Positivity of an embedded binary form is preserved and reflected by a ring
isomorphism of characteristic-two fields. -/
lemma isFZPD4_embedF2_iff_of_ringEquiv (e : K ≃+* L) (α : P4c (ZMod 2)) :
    IsFZPD4 (embedF2 (F := K) α) ↔ IsFZPD4 (embedF2 (F := L) α) := by
  have htransport := isFZPD4_mapP4c_iff e (embedF2 (F := K) α)
  rw [mapP4c_embedF2] at htransport
  exact htransport.symm

/-- The representative-level rescued predicate is invariant under a ring
isomorphism. Binary negativity is unchanged; only lifted positivity is transported. -/
lemma rescuedRepresentative_iff_of_ringEquiv (e : K ≃+* L) (α : P4c (ZMod 2)) :
    RescuedRepresentative K α ↔ RescuedRepresentative L α := by
  constructor
  · rintro ⟨hneg, hpos⟩
    exact ⟨hneg, (isFZPD4_embedF2_iff_of_ringEquiv e α).mp hpos⟩
  · rintro ⟨hneg, hpos⟩
    exact ⟨hneg, (isFZPD4_embedF2_iff_of_ringEquiv e α).mpr hpos⟩

/-- The quotient-level rescued predicate is invariant under a ring isomorphism.
The underlying binary quotient itself is not changed by the equivalence. -/
lemma rescuedPredicate_iff_of_ringEquiv (e : K ≃+* L)
    (x : Quotient (g4OrbitSetoidPaper (ZMod 2))) :
    RescuedPredicate K x ↔ RescuedPredicate L x := by
  constructor
  · rintro ⟨α, hα, hpos⟩
    exact ⟨α, hα, (isFZPD4_embedF2_iff_of_ringEquiv e α).mp hpos⟩
  · rintro ⟨α, hα, hpos⟩
    exact ⟨α, hα, (isFZPD4_embedF2_iff_of_ringEquiv e α).mpr hpos⟩

/-- Rescued classes over two isomorphic characteristic-two fields are canonically
in bijection. On the underlying binary negative class this equivalence is the identity. -/
noncomputable def rescuedRingEquiv (e : K ≃+* L) : Rescued K ≃ Rescued L :=
  Equiv.subtypeEquiv (Equiv.refl BinaryNegative)
    (fun x => rescuedPredicate_iff_of_ringEquiv e x.1)

/-- Consequently the rescued-class cardinality is independent of the field model. -/
theorem natCard_rescued_eq_of_ringEquiv (e : K ≃+* L) :
    Nat.card (Rescued K) = Nat.card (Rescued L) :=
  Nat.card_congr (rescuedRingEquiv e)

/-- Binary negative classes which survive negation are also invariant under a ring
isomorphism, since their defining predicate is the negation of the rescued predicate. -/
noncomputable def survivingRingEquiv (e : K ≃+* L) : Surviving K ≃ Surviving L :=
  Equiv.subtypeEquiv (Equiv.refl BinaryNegative)
    (fun x => not_congr (rescuedPredicate_iff_of_ringEquiv e x.1))

/-- The surviving-class cardinality is independent of the field model. -/
theorem natCard_surviving_eq_of_ringEquiv (e : K ≃+* L) :
    Nat.card (Surviving K) = Nat.card (Surviving L) :=
  Nat.card_congr (survivingRingEquiv e)

/-- The actual lifted-negative quotient subtypes are in bijection across ring
isomorphisms.  The middle map transports survival; the outer maps are the canonical
surviving/lifted equivalences from `F4LiftCount`. -/
noncomputable def binaryLiftNegativeRingEquiv (e : K ≃+* L) :
    BinaryLiftNegative K ≃ BinaryLiftNegative L :=
  (survivingEquiv (F := K)).symm.trans
    ((survivingRingEquiv e).trans (survivingEquiv (F := L)))

/-- Thus the numerical lifted-negative census can be computed in either field model. -/
theorem natCard_binaryLiftNegative_eq_of_ringEquiv (e : K ≃+* L) :
    Nat.card (BinaryLiftNegative K) = Nat.card (BinaryLiftNegative L) :=
  Nat.card_congr (binaryLiftNegativeRingEquiv e)

/-- The concrete four-element model has characteristic two, checked by finite reduction. -/
local instance f4CharPTransport : CharP F4 2 :=
  (CharP.charP_iff_prime_eq_zero (R := F4) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The rescued census over the computable concrete `F4` model is exactly the
rescued census over the ledger's `GaloisField 2 2`. -/
theorem natCard_rescued_f4_eq_galois :
    Nat.card (Rescued F4) = Nat.card (Rescued (GaloisField 2 2)) :=
  natCard_rescued_eq_of_ringEquiv F4.ringEquivGaloisField

/-- The concrete and ledger fields have the same number of surviving binary classes. -/
theorem natCard_surviving_f4_eq_galois :
    Nat.card (Surviving F4) = Nat.card (Surviving (GaloisField 2 2)) :=
  natCard_surviving_eq_of_ringEquiv F4.ringEquivGaloisField

/-- The concrete and ledger fields have the same lifted-negative quotient cardinality. -/
theorem natCard_binaryLiftNegative_f4_eq_galois :
    Nat.card (BinaryLiftNegative F4) =
      Nat.card (BinaryLiftNegative (GaloisField 2 2)) :=
  natCard_binaryLiftNegative_eq_of_ringEquiv F4.ringEquivGaloisField

/-- The full corrected lift theorem can use a rescued census computed over `F4`.
This is only a reduction: the binary count `467` and rescued count `35` remain explicit. -/
theorem paper_thm_f4_lift_of_f4_censuses
    (hbinary : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hrescued : Nat.card (Rescued F4) = 35) : Statement_f4_lift_fixed := by
  apply paper_thm_f4_lift_of_censuses hbinary
  rw [← natCard_rescued_f4_eq_galois]
  exact hrescued

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.isFZPD4_embedF2_iff_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedRepresentative_iff_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedPredicate_iff_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedRingEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_rescued_eq_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.survivingRingEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_surviving_eq_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.binaryLiftNegativeRingEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_binaryLiftNegative_eq_of_ringEquiv
#print axioms Zpd.FzpdM2.F4LiftCount.f4CharPTransport
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_rescued_f4_eq_galois
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_surviving_f4_eq_galois
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_binaryLiftNegative_f4_eq_galois
#print axioms Zpd.FzpdM2.F4LiftCount.paper_thm_f4_lift_of_f4_censuses
