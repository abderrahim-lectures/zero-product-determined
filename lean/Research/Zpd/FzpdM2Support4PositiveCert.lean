import Research.Zpd.Support4Points
import Research.Zpd.V0NegBlocks
import Research.Zpd.FzpdM2ExactCountCertificates
import Research.Zpd.FzpdM2CoreReduction

/-!
# Coded positivity certificates for sparse quartics over `F₃`

This module generalizes the example-specific triangular-zero proofs to an
arbitrary quartic coefficient vector. A certificate contains natural-number
codes for the coefficients, zero quadruples, and sparse test forms. Three
Boolean checks certify respectively that the quadruples are zeros, that each
test form has value one on its matching quadruple, and that earlier test forms
vanish on later quadruples. The existing semantic evaluation lemmas turn
these checks into linear independence of the evaluation functionals.

`Support4OrbitCoverage` and `CertifiedList` separate the two finite inputs
needed for the support-four classification: positivity certificates for a
list of representatives, and coverage of every non-scalar-blind support-four
vector by their corrected `G₄`-orbits. Neither input is asserted here.
-/

open scoped BigOperators
open Matrix
open Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Sparse4

/-- Natural codes for a family of zero quadruples and triangular test forms. -/
structure TriangularZeroCert (N : ℕ) where
  coeff : Fin 24 → Nat
  zeros : Fin N → Fin 4 → Vec3
  tests : Fin N → Terms

namespace TriangularZeroCert

variable {N : ℕ} (C : TriangularZeroCert N)

/-- The semantic quadruple represented by a coded quadruple. -/
def point (i : Fin N) : Fin 4 → M2 (ZMod 3) :=
  fun s => matOfVec (C.zeros i s)

/-- The semantic sparse test form at an index. -/
noncomputable def test (i : Fin N) : WGen (ZMod 3) 4 :=
  formOfTerms (C.tests i)

/-- Boolean verification that every supplied quadruple is a zero. -/
def zeroCheck : Bool :=
  allFin N fun i => decide (evalVec C.coeff (C.zeros i) = zeroVec)

/-- Boolean verification of the diagonal entries of the triangular pairing. -/
def diagCheck : Bool :=
  allFin N fun i => decide (evalTerms (C.tests i) (C.zeros i) = 1)

/-- Boolean verification of the strict lower-triangular zero entries. -/
def triCheck : Bool :=
  allFin N fun i => allFin N fun j =>
    if j < i then decide (evalTerms (C.tests j) (C.zeros i) = 0) else true

lemma zeroCheck_spec {C : TriangularZeroCert N} (h : C.zeroCheck = true)
    (i : Fin N) : evalVec C.coeff (C.zeros i) = zeroVec := by
  exact of_decide_eq_true (allFin_spec h i)

lemma diagCheck_spec {C : TriangularZeroCert N} (h : C.diagCheck = true)
    (i : Fin N) : evalTerms (C.tests i) (C.zeros i) = 1 := by
  exact of_decide_eq_true (allFin_spec h i)

lemma triCheck_spec {C : TriangularZeroCert N} (h : C.triCheck = true)
    {i j : Fin N} (hji : j < i) : evalTerms (C.tests j) (C.zeros i) = 0 := by
  have hij := allFin_spec (allFin_spec h i) j
  rw [ite_eq_left hji] at hij
  exact of_decide_eq_true hij

/-- A checked coded zero is a zero of the semantic quartic. -/
lemma eval4_point_eq_zero {α : P4c (ZMod 3)}
    (hac : ∀ j, (C.coeff j : ZMod 3) = α j) (hz : C.zeroCheck = true)
    (i : Fin N) : eval4 α (C.point i) = 0 := by
  have heval := matOfVec_evalVec C.coeff hac (C.zeros i)
  rw [zeroCheck_spec hz i] at heval
  change matOfVec zeroVec = eval4 α (C.point i) at heval
  rw [matOfVec_zero] at heval
  exact heval.symm

/-- Evaluation of a sparse test form is its natural-code evaluation. -/
lemma test_apply (i j : Fin N) :
    C.test i (C.point j) = (evalTerms (C.tests i) (C.zeros j) : ZMod 3) := by
  exact formOfTerms_apply_coded (C.tests i) (C.zeros j)

/-- The diagonal and triangular checks prove independence of zero evaluations. -/
lemma independent (hd : C.diagCheck = true) (ht : C.triCheck = true) :
    LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) := by
  apply linearIndependent_evAt_of_triangular C.point C.test
  · intro i
    rw [test_apply, diagCheck_spec hd i]
    exact rfl
  · intro i j hji
    rw [test_apply, triCheck_spec ht hji]
    exact rfl

end TriangularZeroCert

/-- A left-inverse pairing certifying that `r` selected coordinate forms in
`U_f` are linearly independent. -/
structure ImageRankWitness (r : ℕ) (α : P4c (ZMod 3)) where
  coord : Fin r → Fin 4
  points : Fin r → Fin 4 → M2 (ZMod 3)
  left : Matrix (Fin r) (Fin r) (ZMod 3)
  pair : left * evalMat (fun i => ufBasis α (coord i)) points = 1

namespace ImageRankWitness

variable {r : ℕ} {α : P4c (ZMod 3)} (R : ImageRankWitness r α)

/-- The selected coordinate forms are independent. -/
lemma independent : LinearIndependent (ZMod 3)
    (fun i => ufBasis α (R.coord i)) := by
  exact linearIndependent_of_evalMat_leftInverse _ _ R.left R.pair

include R in
/-- The supplied pairing is a lower bound on the image rank. -/
lemma rank_le : r ≤ rf (coeffP4 α) := by
  rw [rf_eq_finrank_Uf]
  have hspan : finrank (ZMod 3)
      (Submodule.span (ZMod 3) (Set.range (fun i => ufBasis α (R.coord i)))) = r := by
    rw [finrank_span_eq_card R.independent]
    exact Fintype.card_fin r
  have hle : Submodule.span (ZMod 3) (Set.range (fun i => ufBasis α (R.coord i))) ≤
      Uf (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ufBasis_mem_Uf α (R.coord i)
  calc
    r = finrank (ZMod 3)
        (Submodule.span (ZMod 3) (Set.range (fun i => ufBasis α (R.coord i)))) := hspan.symm
    _ ≤ finrank (ZMod 3) (Uf (coeffP4 α)) := Submodule.finrank_mono hle

end ImageRankWitness

/-- A fully checked positivity certificate. Besides the triangular zeros, an
image-rank witness supplies `r ≤ r_f`; the sole arithmetic side condition is
`N+r=4^4`. No value of `r_f` is assumed. -/
def CertifiedPositive (α : P4c (ZMod 3)) : Prop :=
  ∃ (r N : ℕ) (C : TriangularZeroCert N) (_R : ImageRankWitness r α),
    (∀ j, (C.coeff j : ZMod 3) = α j) ∧
    C.zeroCheck = true ∧ C.diagCheck = true ∧ C.triCheck = true ∧
    N + r = 4 ^ 4

/-- Checked triangular zeros and an image-rank lower bound prove `f`-zpd. -/
theorem isFZPD4_of_certifiedPositive {α : P4c (ZMod 3)}
    (h : CertifiedPositive α) : IsFZPD4 α := by
  obtain ⟨r, N, C, R, hac, hz, hd, ht, hNr⟩ := h
  have hzero : ∀ i, evalMap (coeffP4 α) (C.point i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    exact C.eval4_point_eq_zero hac hz i
  have hli : LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) :=
    C.independent hd ht
  have hlower := ExamplesF3.V0Negative.finrank_Ef_ge_of_independent'
    α C.point hzero hli
  rw [Fintype.card_fin] at hlower
  have htarget : 4 ^ 4 - rf (coeffP4 α) ≤ N := by
    calc
      4 ^ 4 - rf (coeffP4 α) ≤ 4 ^ 4 - r :=
        Nat.sub_le_sub_left R.rank_le (4 ^ 4)
      _ = N := (Nat.eq_sub_of_add_eq hNr).symm
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply ExamplesF3.V0Negative.isFZPDGen_of_finrank_ge
  exact le_trans htarget hlower

/-- A 252-row checked zero certificate proves positivity when the coefficient
sum is nonzero. The existing scalar lemma supplies the image-rank side. -/
theorem isFZPD4_of_sum4_ne_of_triangularZeroCert {α : P4c (ZMod 3)}
    (hS : sum4 α ≠ 0) (C : TriangularZeroCert 252)
    (hac : ∀ j, (C.coeff j : ZMod 3) = α j)
    (hz : C.zeroCheck = true) (hd : C.diagCheck = true)
    (ht : C.triCheck = true) : IsFZPD4 α := by
  have hsumGen : sumGen (coeffP4 α) ≠ 0 := by
    rw [sumGen_coeffP4]
    exact hS
  have hrf : rf (coeffP4 α) = 4 :=
    paper_lem_deg4_rf4 (F := ZMod 3) (m := 4) (Or.inr rfl) (coeffP4 α) hsumGen
  have htarget : 4 ^ 4 - rf (coeffP4 α) = 252 := by
    rw [hrf]
    exact of_decide_eq_true rfl
  have hzero : ∀ i, evalMap (coeffP4 α) (C.point i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    exact C.eval4_point_eq_zero hac hz i
  have hli : LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) :=
    C.independent hd ht
  have hlower := ExamplesF3.V0Negative.finrank_Ef_ge_of_independent'
    α C.point hzero hli
  rw [Fintype.card_fin, ← htarget] at hlower
  exact (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
    (ExamplesF3.V0Negative.isFZPDGen_of_finrank_ge (coeffP4 α) hlower)

/-- Every vector in a supplied representative list has a checked certificate. -/
def CertifiedList (reps : List (P4c (ZMod 3))) : Prop :=
  ∀ β ∈ reps, CertifiedPositive β

/-- Every non-scalar-blind support-four vector lies in the corrected orbit of
one of the supplied representatives. -/
def Support4OrbitCoverage (reps : List (P4c (ZMod 3))) : Prop :=
  ∀ α : P4c (ZMod 3), supportSize4 α = 4 → ¬ MemV0 (ZMod 3) α →
    ∃ β ∈ reps, Relation.EqvGen (g4StepPaper (ZMod 3)) α β

/-- Certified representatives and orbit coverage give positivity outside `V₀`. -/
theorem isFZPD4_of_orbitCertificate {reps : List (P4c (ZMod 3))}
    (hpos : CertifiedList reps) (hcover : Support4OrbitCoverage reps)
    {α : P4c (ZMod 3)} (hs : supportSize4 α = 4) (hV : ¬ MemV0 (ZMod 3) α) :
    IsFZPD4 α := by
  obtain ⟨β, hβ, hrel⟩ := hcover α hs hV
  have hβpos : IsFZPD4 β := isFZPD4_of_certifiedPositive (hpos β hβ)
  exact (ExactCountCertificate.isFZPD4_iff_of_eqvGen hrel).mp hβpos

/-- Contrapositive form: negativity forces scalar-blindness once the finite
representative certificate and coverage inputs are supplied. -/
theorem memV0_of_support4_negative_of_orbitCertificate
    {reps : List (P4c (ZMod 3))}
    (hpos : CertifiedList reps) (hcover : Support4OrbitCoverage reps)
    {α : P4c (ZMod 3)} (hs : supportSize4 α = 4) (hneg : ¬ IsFZPD4 α) :
    MemV0 (ZMod 3) α := by
  by_contra hV
  exact hneg (isFZPD4_of_orbitCertificate hpos hcover hs hV)

/-- The complete support-four paper statement, reduced to checked positive
representatives and corrected-orbit coverage. -/
theorem statement_support4_f3_of_orbitCertificate
    {reps : List (P4c (ZMod 3))}
    (hpos : CertifiedList reps) (hcover : Support4OrbitCoverage reps) :
    Statement_support4_f3 := by
  apply Support4.statement_support4_f3_of_memV0
  intro α hs hneg
  exact memV0_of_support4_negative_of_orbitCertificate hpos hcover hs hneg

/-- The concrete finite list of every non-scalar-blind support-four vector,
without attempting orbit compression. -/
noncomputable def nonV0Support4Reps : List (P4c (ZMod 3)) := by
  classical
  exact (Finset.univ : Finset {α : P4c (ZMod 3) //
    supportSize4 α = 4 ∧ ¬ MemV0 (ZMod 3) α}).toList.map Subtype.val

lemma mem_nonV0Support4Reps {α : P4c (ZMod 3)}
    (hs : supportSize4 α = 4) (hV : ¬ MemV0 (ZMod 3) α) :
    α ∈ nonV0Support4Reps := by
  classical
  rw [nonV0Support4Reps, List.mem_map]
  refine ⟨⟨α, hs, hV⟩, ?_, rfl⟩
  exact Finset.mem_toList.mpr (Finset.mem_univ _)

/-- The exhaustive non-`V₀` list needs no orbit argument: its representative
for a vector is the vector itself. -/
lemma support4OrbitCoverage_nonV0Support4Reps :
    Support4OrbitCoverage nonV0Support4Reps := by
  intro α hs hV
  exact ⟨α, mem_nonV0Support4Reps hs hV, Relation.EqvGen.refl α⟩

/-- Full support-four statement using only positivity certificates for the
concrete exhaustive finite non-`V₀` list. -/
theorem statement_support4_f3_of_nonV0Support4Certificates
    (hpos : CertifiedList nonV0Support4Reps) : Statement_support4_f3 := by
  exact statement_support4_f3_of_orbitCertificate hpos
    support4OrbitCoverage_nonV0Support4Reps

end Zpd.FzpdM2.Sparse4

#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.point
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.test
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.zeroCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.diagCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.triCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.zeroCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.diagCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.triCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.eval4_point_eq_zero
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.test_apply
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.independent
#print axioms Zpd.FzpdM2.Sparse4.ImageRankWitness
#print axioms Zpd.FzpdM2.Sparse4.ImageRankWitness.independent
#print axioms Zpd.FzpdM2.Sparse4.ImageRankWitness.rank_le
#print axioms Zpd.FzpdM2.Sparse4.CertifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_certifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_sum4_ne_of_triangularZeroCert
#print axioms Zpd.FzpdM2.Sparse4.CertifiedList
#print axioms Zpd.FzpdM2.Sparse4.Support4OrbitCoverage
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_orbitCertificate
#print axioms Zpd.FzpdM2.Sparse4.memV0_of_support4_negative_of_orbitCertificate
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_orbitCertificate
#print axioms Zpd.FzpdM2.Sparse4.nonV0Support4Reps
#print axioms Zpd.FzpdM2.Sparse4.mem_nonV0Support4Reps
#print axioms Zpd.FzpdM2.Sparse4.support4OrbitCoverage_nonV0Support4Reps
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_nonV0Support4Certificates
