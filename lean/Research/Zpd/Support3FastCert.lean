import Research.Zpd.FzpdM2Support4PositiveCert
import M11EvalFast
import M11AllFinFast

/-!
# Kernel-feasible coded positivity certificates for sparse quartics

The canonical `Sparse4.TriangularZeroCert` semantics is retained.  The new
Boolean checks enumerate indices with `List.finRange` and use the proved
short-circuiting sparse-term evaluator.  Their specification lemmas feed the
same zero-locus and triangular-independence arguments as the slower checks.
No orbit census or representative positivity is asserted in this module.
-/

open scoped BigOperators
open Matrix
open Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Sparse4

namespace TriangularZeroCert

variable {N : ℕ} (C : TriangularZeroCert N)

/-- Row-linear Boolean verification that every coded quadruple is a zero. -/
def fastZeroCheck : Bool :=
  allFinFast N fun i => allFinFast 4 fun r =>
    decide (evalVec C.coeff (C.zeros i) r = 0)

/-- Row-linear Boolean verification of the diagonal dual pairing. -/
def fastDiagCheck : Bool :=
  allFinFast N fun i =>
    decide (evalDTermsFast (toDTerms (C.tests i)) (C.zeros i) = 1)

/-- Boolean verification of one row of the strict lower-triangular pairing. -/
def fastTriRowCheck (i : Fin N) : Bool :=
  allFinFast N fun j =>
    if j < i then
      decide (evalDTermsFast (toDTerms (C.tests j)) (C.zeros i) = 0)
    else true

/-- Row-linear Boolean verification of the strict lower-triangular pairing. -/
def fastTriCheck : Bool :=
  allFinFast N C.fastTriRowCheck

/-- A block-limited triangular check, leaving all rows outside the block trivial. -/
def fastTriBlockCheck (lo hi : ℕ) : Bool :=
  allFinFast N fun i =>
    if lo ≤ i.val ∧ i.val < hi then C.fastTriRowCheck i else true

/-- Extract one checked row from a true block check. -/
lemma fastTriRowCheck_of_block {C : TriangularZeroCert N} {lo hi : ℕ}
    (hb : C.fastTriBlockCheck lo hi = true) {i : Fin N}
    (hlo : lo ≤ i.val) (hhi : i.val < hi) : C.fastTriRowCheck i = true := by
  have h := allFinFast_spec hb i
  rw [if_pos ⟨hlo, hhi⟩] at h
  exact h

/-- Assemble the full triangular check from independently checked rows. -/
lemma fastTriCheck_of_fastTriRowCheck {C : TriangularZeroCert N}
    (hrows : ∀ i, C.fastTriRowCheck i = true) : C.fastTriCheck = true := by
  rw [fastTriCheck, allFinFast, List.all_eq_true]
  intro i _hi
  exact hrows i

/-- A true fast zero check gives the original coded zero equation. -/
lemma fastZeroCheck_spec {C : TriangularZeroCert N}
    (hz : C.fastZeroCheck = true) (i : Fin N) :
    evalVec C.coeff (C.zeros i) = zeroVec := by
  funext r
  have hi := allFinFast_spec hz i
  have hr : evalVec C.coeff (C.zeros i) r = 0 :=
    of_decide_eq_true (allFinFast_spec hi r)
  have hzr : zeroVec r = 0 := by
    fin_cases r <;> rfl
  rw [hzr]
  exact hr

/-- A fast diagonal check gives a diagonal entry in the original evaluator. -/
lemma fastDiagCheck_spec {C : TriangularZeroCert N}
    (hd : C.fastDiagCheck = true) (i : Fin N) :
    evalTerms (C.tests i) (C.zeros i) = 1 := by
  have hi : evalDTermsFast (toDTerms (C.tests i)) (C.zeros i) = 1 :=
    of_decide_eq_true (allFinFast_spec hd i)
  rw [evalDTermsFast_eq, evalDTerms_toDTerms] at hi
  exact hi

/-- A fast triangular check gives an off-diagonal zero in the original evaluator. -/
lemma fastTriCheck_spec {C : TriangularZeroCert N}
    (ht : C.fastTriCheck = true) {i j : Fin N} (hji : j < i) :
    evalTerms (C.tests j) (C.zeros i) = 0 := by
  have hij := allFinFast_spec (allFinFast_spec ht i) j
  rw [ite_eq_left hji] at hij
  have hval : evalDTermsFast (toDTerms (C.tests j)) (C.zeros i) = 0 :=
    of_decide_eq_true hij
  rw [evalDTermsFast_eq, evalDTerms_toDTerms] at hval
  exact hval

/-- The fast zero check certifies a zero of the semantic quartic. -/
lemma eval4_point_eq_zero_fast {α : P4c (ZMod 3)}
    (hac : ∀ j, (C.coeff j : ZMod 3) = α j)
    (hz : C.fastZeroCheck = true) (i : Fin N) :
    eval4 α (C.point i) = 0 := by
  have heval := matOfVec_evalVec C.coeff hac (C.zeros i)
  rw [fastZeroCheck_spec hz i] at heval
  change matOfVec zeroVec = eval4 α (C.point i) at heval
  rw [matOfVec_zero] at heval
  exact heval.symm

/-- The fast diagonal and triangular checks prove independence of zero evaluations. -/
lemma independent_fast (hd : C.fastDiagCheck = true)
    (ht : C.fastTriCheck = true) :
    LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) := by
  apply linearIndependent_evAt_of_triangular C.point C.test
  · intro i
    rw [C.test_apply, fastDiagCheck_spec hd i]
    exact rfl
  · intro i j hji
    rw [C.test_apply, fastTriCheck_spec ht hji]
    exact rfl

end TriangularZeroCert

/-- A checked fast certificate with `N + r = 256` proves positivity. -/
theorem isFZPD4_of_fastCertificate {α : P4c (ZMod 3)} {r N : ℕ}
    (C : TriangularZeroCert N) (R : ImageRankWitness r α)
    (hac : ∀ j, (C.coeff j : ZMod 3) = α j)
    (hz : C.fastZeroCheck = true) (hd : C.fastDiagCheck = true)
    (ht : C.fastTriCheck = true) (hNr : N + r = 4 ^ 4) :
    IsFZPD4 α := by
  have hzero : ∀ i, evalMap (coeffP4 α) (C.point i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    exact C.eval4_point_eq_zero_fast hac hz i
  have hli : LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) :=
    C.independent_fast hd ht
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

/-- A 252-row fast zero certificate proves positivity when the coefficient sum is nonzero. -/
theorem isFZPD4_of_sum4_ne_of_fastCertificate {α : P4c (ZMod 3)}
    (hS : sum4 α ≠ 0) (C : TriangularZeroCert 252)
    (hac : ∀ j, (C.coeff j : ZMod 3) = α j)
    (hz : C.fastZeroCheck = true) (hd : C.fastDiagCheck = true)
    (ht : C.fastTriCheck = true) : IsFZPD4 α := by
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
    exact C.eval4_point_eq_zero_fast hac hz i
  have hli : LinearIndependent (ZMod 3) (fun i => evAt (C.point i)) :=
    C.independent_fast hd ht
  have hlower := ExamplesF3.V0Negative.finrank_Ef_ge_of_independent'
    α C.point hzero hli
  rw [Fintype.card_fin, ← htarget] at hlower
  exact (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
    (ExamplesF3.V0Negative.isFZPDGen_of_finrank_ge (coeffP4 α) hlower)

end Zpd.FzpdM2.Sparse4

#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastZeroCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastDiagCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriRowCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriBlockCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriRowCheck_of_block
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriCheck_of_fastTriRowCheck
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastZeroCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastDiagCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.fastTriCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.eval4_point_eq_zero_fast
#print axioms Zpd.FzpdM2.Sparse4.TriangularZeroCert.independent_fast
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_fastCertificate
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_sum4_ne_of_fastCertificate
