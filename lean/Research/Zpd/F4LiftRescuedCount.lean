import Research.Zpd.F4LiftCount
import Research.Zpd.F4LiftM3Transport
import Research.Zpd.F2NegTableData0

/-!
# Representative certificates for the rescued `F₄` classes

A complete duplicate-free list of binary negative orbit representatives also
classifies the rescued classes: filter it by binary negativity together with
positivity after embedding.  If all list members are already known to be
binary negative, the filter can instead be tested by any Boolean lift-status
function.  The final theorem reduces the corrected `thm:f4-lift` to one such
list certificate of length 467 whose rescued sublist has length 35.

No numerical census or lift status is asserted in this module.
-/

open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.F4LiftCount

open Zpd.FzpdM2.F4Lift
open Zpd.FzpdM2.ExactCountCertificate

/-- A quotient-subpredicate counted by filtering a complete list of
representatives for an ambient predicate.  Invariance of the subpredicate on
each quotient class is what turns ambient coverage into subpredicate coverage. -/
lemma natCard_quotient_subtype_eq_length_filter_of_reps
    {X : Type*} [Finite X] (s : Setoid X) (P Q : X → Prop)
    (reps : List X) (q : X → Bool) (hq : ∀ x ∈ reps, q x = true ↔ Q x)
    (hQP : ∀ x, Q x → P x)
    (hQrel : ∀ {a b : X}, s.r a b → Q a → Q b)
    (hcover : ∀ y : Quotient s, (∃ x, Quotient.mk s x = y ∧ P x) →
      ∃ x ∈ reps, Quotient.mk s x = y)
    (hnodup : (reps.map (Quotient.mk s)).Nodup) :
    Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ Q x} =
      (reps.filter q).length := by
  classical
  let filtered := reps.filter q
  have hfilteredP : ∀ x ∈ filtered, Q x := by
    intro x hx
    have hx' : x ∈ reps ∧ q x = true := List.mem_filter.mp hx
    exact (hq x hx'.1).mp hx'.2
  have hfilteredCover : ∀ y : Quotient s,
      (∃ x, Quotient.mk s x = y ∧ Q x) →
      ∃ x ∈ filtered, Quotient.mk s x = y := by
    intro y hy
    rcases hy with ⟨x, hxy, hQx⟩
    have hPx : P x := hQP x hQx
    rcases hcover y ⟨x, hxy, hPx⟩ with ⟨z, hzreps, hzy⟩
    have hrelzx : s.r z x := Quotient.exact (hzy.trans hxy.symm)
    have hrelxz : s.r x z := Setoid.symm hrelzx
    have hQz : Q z := hQrel hrelxz hQx
    have hzq : q z = true := (hq z hzreps).mpr hQz
    have hzfiltered : z ∈ filtered := List.mem_filter.mpr ⟨hzreps, hzq⟩
    exact ⟨z, hzfiltered, hzy⟩
  have hnodup' : List.Pairwise (fun a b : X =>
      Quotient.mk s a ≠ Quotient.mk s b) reps := by
    rw [← List.pairwise_map]
    exact hnodup
  have hfilteredNodup : (filtered.map (Quotient.mk s)).Nodup := by
    change List.Pairwise (fun a b : Quotient s => a ≠ b) (filtered.map (Quotient.mk s))
    rw [List.pairwise_map]
    exact hnodup'.filter q
  exact natCard_quotient_subtype_eq_length_of_reps s Q filtered
    hfilteredP hfilteredCover hfilteredNodup

/-- The representative-level predicate for a rescued binary class. -/
def RescuedRepresentative (F : Type*) [Field F] [CharP F 2]
    (α : P4c (ZMod 2)) : Prop :=
  ¬ IsFZPD4 α ∧ IsFZPD4 (embedF2 (F := F) α)

/-- The rescued classes expressed directly as a quotient subtype, rather than
as a subtype of `BinaryNegative`. -/
abbrev RescuedClass (F : Type*) [Field F] [CharP F 2] : Type :=
  {x : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
    ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = x ∧
      RescuedRepresentative F α}

variable {F : Type*} [Field F] [CharP F 2]

/-- Binary negativity and lifted positivity are invariant on a binary orbit. -/
lemma rescuedRepresentative_of_eqvGen {α β : P4c (ZMod 2)}
    (h : Relation.EqvGen (g4StepPaper (ZMod 2)) α β) :
    RescuedRepresentative F α → RescuedRepresentative F β := by
  rintro ⟨hneg, hpos⟩
  have hneg' : ¬ IsFZPD4 β :=
    (not_congr (isFZPD4_iff_of_eqvGen h)).mpr hneg
  have hpos' : IsFZPD4 (embedF2 (F := F) β) :=
    (isFZPD4_eqvGen_iff (eqvGen_embed α β h)).mp hpos
  exact ⟨hneg', hpos'⟩

/-- Identify the nested rescued subtype with its direct quotient-subtype
presentation. -/
noncomputable def rescuedEquivClass : Rescued F ≃ RescuedClass F where
  toFun x := ⟨x.1.1, by
    rcases x.2 with ⟨α, hα, hpos⟩
    have hneg : ¬ IsFZPD4 α := (negative_orbit_witness_iff α hα).mp x.1.2
    exact ⟨α, hα, hneg, hpos⟩⟩
  invFun x := by
    refine ⟨⟨x.1, ?_⟩, ?_⟩
    · rcases x.2 with ⟨α, hα, hneg, _⟩
      exact ⟨α, hα, hneg⟩
    · rcases x.2 with ⟨α, hα, _, hpos⟩
      exact ⟨α, hα, hpos⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- A complete duplicate-free list of binary negative representatives counts
the rescued classes by any Boolean test for the representative-level rescued
predicate. -/
theorem natCard_rescued_eq_length_filter_of_reps
    (reps : List (P4c (ZMod 2))) (status : P4c (ZMod 2) → Bool)
    (hstatus : ∀ α ∈ reps, status α = true ↔ RescuedRepresentative F α)
    (hcover : ∀ y : Quotient (g4OrbitSetoidPaper (ZMod 2)),
      (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
        ¬ IsFZPD4 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup) :
    Nat.card (Rescued F) = (reps.filter status).length := by
  classical
  calc
    Nat.card (Rescued F) = Nat.card (RescuedClass F) :=
      Nat.card_congr (rescuedEquivClass (F := F))
    _ = (reps.filter status).length :=
      natCard_quotient_subtype_eq_length_filter_of_reps
        (g4OrbitSetoidPaper (ZMod 2)) (fun α => ¬ IsFZPD4 α)
        (RescuedRepresentative F) reps status hstatus (fun _ h => h.1)
        (fun h => rescuedRepresentative_of_eqvGen h) hcover hnodup

/-- On a list already certified binary negative, any Boolean test equivalent
to lifted positivity computes the rescued count.  This separates the semantic
status checks from all quotient and cardinality reasoning. -/
theorem natCard_rescued_eq_length_status_of_reps
    (reps : List (P4c (ZMod 2))) (status : P4c (ZMod 2) → Bool)
    (hneg : ∀ α ∈ reps, ¬ IsFZPD4 α)
    (hstatus : ∀ α ∈ reps, status α = true ↔ IsFZPD4 (embedF2 (F := F) α))
    (hcover : ∀ y : Quotient (g4OrbitSetoidPaper (ZMod 2)),
      (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
        ¬ IsFZPD4 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup) :
    Nat.card (Rescued F) = (reps.filter status).length := by
  have hstatus' : ∀ α ∈ reps, status α = true ↔ RescuedRepresentative F α := by
    intro α hα
    constructor
    · intro hs
      have hnegα : ¬ IsFZPD4 α := hneg α hα
      have hposα : IsFZPD4 (embedF2 (F := F) α) := (hstatus α hα).mp hs
      exact ⟨hnegα, hposα⟩
    · intro hr
      exact (hstatus α hα).mpr hr.2
  exact natCard_rescued_eq_length_filter_of_reps reps status hstatus' hcover hnodup

/-- One finite representative certificate proves both remaining numerical
inputs of the corrected `thm:f4-lift`.  The hypotheses are precisely the
paper's binary negative census (467) and lifted-status census (35 rescued). -/
theorem paper_thm_f4_lift_of_representative_status_certificate
    (reps : List (P4c (ZMod 2))) (status : P4c (ZMod 2) → Bool)
    (hneg : ∀ α ∈ reps, ¬ IsFZPD4 α)
    (hstatus : ∀ α ∈ reps, status α = true ↔
      IsFZPD4 (embedF2 (F := GaloisField 2 2) α))
    (hcover : ∀ y : Quotient (g4OrbitSetoidPaper (ZMod 2)),
      (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
        ¬ IsFZPD4 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup)
    (hbinary : reps.length = 467)
    (hrescued : (reps.filter status).length = 35) :
    Statement_f4_lift_fixed := by
  have hbinaryCount : g4NegOrbitCountPaper (ZMod 2) = 467 := by
    calc
      g4NegOrbitCountPaper (ZMod 2) = reps.length :=
        g4NegOrbitCountPaper_eq_length_of_reps reps hneg hcover hnodup
      _ = 467 := hbinary
  have hrescuedCount : Nat.card (Rescued (GaloisField 2 2)) = 35 := by
    calc
      Nat.card (Rescued (GaloisField 2 2)) = (reps.filter status).length :=
        natCard_rescued_eq_length_status_of_reps reps status hneg hstatus hcover hnodup
      _ = 35 := hrescued
  exact paper_thm_f4_lift_of_censuses hbinaryCount hrescuedCount

/-! ## The already certified mask `0x000003` as a rescued class -/

/-- The binary representative used by the `F₄` positivity stack is exactly the
coefficient vector in the independently checked binary-negative table. -/
lemma binaryM3_eq_table0 : binaryM3 =
    Zpd.FZPDM2.Bits4.coeffOfBits4 (F := ZMod 2)
      Zpd.FZPDM2.F2NegCert.table0.coeff := by
  funext j
  fin_cases j <;> rfl

/-- Mask `0x000003` is binary negative. -/
theorem binaryM3_negative : ¬ IsFZPD4 binaryM3 := by
  rw [binaryM3_eq_table0]
  exact Zpd.FZPDM2.F2NegCert.table0_negative

/-- The binary negative orbit of mask `0x000003`. -/
def binaryM3NegativeOrbit : BinaryNegative :=
  ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) binaryM3,
    ⟨binaryM3, rfl, binaryM3_negative⟩⟩

/-- The mask `0x000003` rescued class over the ledger's `GaloisField 2 2`.
Both status proofs are kernel-checked canonical certificates. -/
def binaryM3RescuedGalois : Rescued (GaloisField 2 2) :=
  ⟨binaryM3NegativeOrbit,
    ⟨binaryM3, rfl, isFZPD4_embed_binaryM3_galois⟩⟩

/-- The rescued census is nonempty; no upper bound or exact count is claimed. -/
theorem one_le_natCard_rescued_galois :
    1 ≤ Nat.card (Rescued (GaloisField 2 2)) := by
  exact Nat.card_pos_iff.mpr ⟨⟨binaryM3RescuedGalois⟩, inferInstance⟩

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.natCard_quotient_subtype_eq_length_filter_of_reps
#print axioms Zpd.FzpdM2.F4LiftCount.RescuedRepresentative
#print axioms Zpd.FzpdM2.F4LiftCount.RescuedClass
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedRepresentative_of_eqvGen
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedEquivClass
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_rescued_eq_length_filter_of_reps
#print axioms Zpd.FzpdM2.F4LiftCount.natCard_rescued_eq_length_status_of_reps
#print axioms Zpd.FzpdM2.F4LiftCount.paper_thm_f4_lift_of_representative_status_certificate
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3_eq_table0
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3_negative
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3RescuedGalois
#print axioms Zpd.FzpdM2.F4LiftCount.one_le_natCard_rescued_galois
