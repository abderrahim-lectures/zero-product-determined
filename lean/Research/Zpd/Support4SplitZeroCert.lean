import Research.Zpd.Support4CanonicalOrbit
import Research.Zpd.FzpdM2ExamplesF3Fast

/-!
# Block-triangular zero certificates for support-four quartics

A zero of every word in a support `S` is a zero of every quartic whose support
is `S`.  Such common zeros can therefore be certified once and reused for all
coefficient choices on `S`.  Usually they do not span enough of `E_f`, so this
module adds a smaller coefficient-specific residual block.

The residual tests come first in the joined triangular system.  They vanish on
all common zeros, while the two diagonal blocks are triangular in the usual
sense.  Consequently the joined zero evaluations are linearly independent.
An image-rank lower bound then proves semantic positivity.  No positivity,
orbit coverage, or numerical census is assumed.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- Conjunction over the explicit `List.finRange` enumeration.  Unlike the
recursive `allFin`, this does not build nested `Fin.castSucc` terms. -/
def allFinFast (n : ℕ) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

/-- Soundness of the linear-list conjunction. -/
lemma allFinFast_spec {n : ℕ} {p : Fin n → Bool}
    (h : allFinFast n p = true) : ∀ i : Fin n, p i = true := by
  rw [allFinFast, List.all_eq_true] at h
  intro i
  exact h i (List.mem_finRange i)

/-- Introduction rule for the project's original recursive `allFin`. -/
lemma allFin_intro {n : ℕ} {p : Fin n → Bool} (h : ∀ i, p i = true) :
    allFin n p = true := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
      rw [allFin, ih (p := fun i => p i.castSucc) (fun i => h i.castSucc),
        h (Fin.last n)]
      rfl

/-- Linear-list version of the coded zero check. -/
def zeroCheckFast {N : ℕ} (C : TriangularZeroCert N) : Bool :=
  allFinFast N fun i => decide (evalVec C.coeff (C.zeros i) = zeroVec)

/-- The fast zero check has the same pointwise specification as `zeroCheck`. -/
lemma zeroCheckFast_spec {N : ℕ} {C : TriangularZeroCert N}
    (h : zeroCheckFast C = true) (i : Fin N) :
    evalVec C.coeff (C.zeros i) = zeroVec := by
  exact of_decide_eq_true (allFinFast_spec h i)

/-- A fast check discharges the original zero-check field. -/
lemma zeroCheck_of_fast {N : ℕ} {C : TriangularZeroCert N}
    (h : zeroCheckFast C = true) : C.zeroCheck = true := by
  apply allFin_intro
  intro i
  exact decide_eq_true (zeroCheckFast_spec h i)

/-- Linear-list diagonal check using zero-factor-aware test evaluation. -/
def diagCheckFast {N : ℕ} (C : TriangularZeroCert N) : Bool :=
  allFinFast N fun i => decide (evalTermsFast (C.tests i) (C.zeros i) = 1)

/-- Pointwise specification of the fast diagonal check. -/
lemma diagCheckFast_spec {N : ℕ} {C : TriangularZeroCert N}
    (h : diagCheckFast C = true) (i : Fin N) :
    evalTerms (C.tests i) (C.zeros i) = 1 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec h i)

/-- A fast diagonal check discharges the original diagonal-check field. -/
lemma diagCheck_of_fast {N : ℕ} {C : TriangularZeroCert N}
    (h : diagCheckFast C = true) : C.diagCheck = true := by
  apply allFin_intro
  intro i
  exact decide_eq_true (diagCheckFast_spec h i)

/-- Linear-list triangular check using zero-factor-aware test evaluation. -/
def triCheckFast {N : ℕ} (C : TriangularZeroCert N) : Bool :=
  allFinFast N fun i => allFinFast N fun j =>
    if j < i then decide (evalTermsFast (C.tests j) (C.zeros i) = 0) else true

/-- Pointwise specification of the fast triangular check. -/
lemma triCheckFast_spec {N : ℕ} {C : TriangularZeroCert N}
    (h : triCheckFast C = true) {i j : Fin N} (hji : j < i) :
    evalTerms (C.tests j) (C.zeros i) = 0 := by
  have hij := allFinFast_spec (allFinFast_spec h i) j
  rw [ite_eq_left hji] at hij
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true hij

/-- A fast triangular check discharges the original triangular-check field. -/
lemma triCheck_of_fast {N : ℕ} {C : TriangularZeroCert N}
    (h : triCheckFast C = true) : C.triCheck = true := by
  apply allFin_intro
  intro i
  apply allFin_intro
  intro j
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    exact decide_eq_true (triCheckFast_spec h hji)
  · rw [ite_eq_right hji]

/-- Check that a coded quadruple is separately a zero of every word in `S`.
This is stronger than vanishing of one linear combination of those words. -/
def commonZeroCheck {N : ℕ} (S : Finset (Fin 24))
    (C : TriangularZeroCert N) : Bool :=
  allFin N fun i => decide (∀ j ∈ S, wordVec j (C.zeros i) = zeroVec)

/-- The Boolean common-zero check gives all of its semantic word equations. -/
lemma commonZeroCheck_spec {N : ℕ} {S : Finset (Fin 24)}
    {C : TriangularZeroCert N} (h : commonZeroCheck S C = true)
    (i : Fin N) : ∀ j ∈ S, wordVec j (C.zeros i) = zeroVec := by
  exact of_decide_eq_true (allFin_spec h i)

/-- Linear-list common-zero check. -/
def commonZeroCheckFast {N : ℕ} (S : Finset (Fin 24))
    (C : TriangularZeroCert N) : Bool :=
  allFinFast N fun i => decide (∀ j ∈ S, wordVec j (C.zeros i) = zeroVec)

/-- Pointwise specification of the fast common-zero check. -/
lemma commonZeroCheckFast_spec {N : ℕ} {S : Finset (Fin 24)}
    {C : TriangularZeroCert N} (h : commonZeroCheckFast S C = true)
    (i : Fin N) : ∀ j ∈ S, wordVec j (C.zeros i) = zeroVec := by
  exact of_decide_eq_true (allFinFast_spec h i)

/-- A fast common-zero check discharges the original common-zero check. -/
lemma commonZeroCheck_of_fast {N : ℕ} {S : Finset (Fin 24)}
    {C : TriangularZeroCert N} (h : commonZeroCheckFast S C = true) :
    commonZeroCheck S C = true := by
  apply allFin_intro
  intro i
  exact decide_eq_true (commonZeroCheckFast_spec h i)

/-- Check that every residual test vanishes on every common zero.  These are
exactly the off-diagonal equations needed to join the two triangular blocks. -/
def crossCheck {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1) : Bool :=
  allFin N1 fun i => allFin N0 fun k =>
    decide (evalTerms (residual.tests i) (common.zeros k) = 0)

/-- The Boolean cross-check gives the coded off-diagonal equations. -/
lemma crossCheck_spec {N0 N1 : ℕ} {common : TriangularZeroCert N0}
    {residual : TriangularZeroCert N1} (h : crossCheck common residual = true)
    (i : Fin N1) (k : Fin N0) :
    evalTerms (residual.tests i) (common.zeros k) = 0 := by
  exact of_decide_eq_true (allFin_spec (allFin_spec h i) k)

/-- Linear-list cross-check using zero-factor-aware test evaluation. -/
def crossCheckFast {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1) : Bool :=
  allFinFast N1 fun i => allFinFast N0 fun k =>
    decide (evalTermsFast (residual.tests i) (common.zeros k) = 0)

/-- Pointwise specification of the fast cross-check. -/
lemma crossCheckFast_spec {N0 N1 : ℕ} {common : TriangularZeroCert N0}
    {residual : TriangularZeroCert N1} (h : crossCheckFast common residual = true)
    (i : Fin N1) (k : Fin N0) :
    evalTerms (residual.tests i) (common.zeros k) = 0 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec (allFinFast_spec h i) k)

/-- A fast cross-check discharges the original cross-check. -/
lemma crossCheck_of_fast {N0 N1 : ℕ} {common : TriangularZeroCert N0}
    {residual : TriangularZeroCert N1} (h : crossCheckFast common residual = true) :
    crossCheck common residual = true := by
  apply allFin_intro
  intro i
  apply allFin_intro
  intro k
  exact decide_eq_true (crossCheckFast_spec h i k)

/-- Evaluate a coded test on a coded quadruple from a different block. -/
lemma test_apply_coded {N : ℕ} (C : TriangularZeroCert N)
    (i : Fin N) (x : Fin 4 → Vec3) :
    C.test i (fun s => matOfVec (x s)) = (evalTerms (C.tests i) x : F3) := by
  exact formOfTerms_apply_coded (C.tests i) x

/-- If every supported word vanishes on a coded point, then every quartic with
that support vanishes on the decoded point. -/
lemma eval4_point_eq_zero_of_common {α : P4c F3} {S : Finset (Fin 24)}
    (hs : S = SupportF3.support4 α) {N : ℕ} (C : TriangularZeroCert N)
    (hz : commonZeroCheck S C = true) (i : Fin N) :
    eval4 α (C.point i) = 0 := by
  rw [eval4, Zpd.M2Deg4.evalP4]
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hj : j ∈ S
  · have hw : wordVec j (C.zeros i) = zeroVec :=
      commonZeroCheck_spec hz i j hj
    have hm : Zpd.M2Deg4.word4 j (C.point i) = 0 := by
      change Zpd.M2Deg4.word4 j (fun s => matOfVec (C.zeros i s)) = 0
      rw [← matOfVec_wordVec, hw]
      exact matOfVec_zero
    rw [hm, smul_zero]
  · have hnot : j ∉ SupportF3.support4 α := by
      rw [← hs]
      exact hj
    have hcoef : α j = 0 := by
      by_contra hne
      exact hnot ((SupportF3.mem_support4 α j).mpr hne)
    rw [hcoef, zero_smul]

/-- The joined points: residual points precede common points. -/
def joinPoint {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1) : Fin (N1 + N0) → Fin 4 → M2 F3 :=
  Fin.addCases residual.point common.point

/-- The joined tests, in the same residual-then-common order as the points. -/
noncomputable def joinTest {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1) : Fin (N1 + N0) → WGen F3 4 :=
  Fin.addCases residual.test common.test

/-- Every diagonal entry of the joined pairing is one. -/
lemma join_diag {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1)
    (hd0 : common.diagCheck = true) (hd1 : residual.diagCheck = true)
    (i : Fin (N1 + N0)) : joinTest common residual i (joinPoint common residual i) = 1 := by
  refine Fin.addCases (motive := fun i =>
    joinTest common residual i (joinPoint common residual i) = 1) ?_ ?_ i
  · intro k
    simp only [joinTest, joinPoint, Fin.addCases_left]
    rw [residual.test_apply, TriangularZeroCert.diagCheck_spec hd1 k]
    exact rfl
  · intro k
    simp only [joinTest, joinPoint, Fin.addCases_right]
    rw [common.test_apply, TriangularZeroCert.diagCheck_spec hd0 k]
    exact rfl

/-- Every strict lower-triangular entry of the joined pairing vanishes.  The
mixed case is precisely `crossCheck`; the reverse mixed case is impossible by
the residual-then-common ordering. -/
lemma join_tri {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1)
    (ht0 : common.triCheck = true) (ht1 : residual.triCheck = true)
    (hx : crossCheck common residual = true)
    (i j : Fin (N1 + N0)) (hji : j < i) :
    joinTest common residual j (joinPoint common residual i) = 0 := by
  revert j
  refine Fin.addCases (motive := fun i => ∀ j : Fin (N1 + N0), j < i →
    joinTest common residual j (joinPoint common residual i) = 0) ?_ ?_ i
  · intro k j hjk
    refine Fin.addCases (motive := fun j => j < Fin.castAdd N0 k →
      joinTest common residual j
        (joinPoint common residual (Fin.castAdd N0 k)) = 0) ?_ ?_ j hjk
    · intro l hlk
      have hlt : l < k := by
        exact hlk
      simp only [joinTest, joinPoint, Fin.addCases_left]
      rw [residual.test_apply, TriangularZeroCert.triCheck_spec ht1 hlt]
      exact rfl
    · intro l hlk
      have hcontra : N1 + l.val < N1 := by
        exact Nat.lt_trans hlk k.isLt
      have hge : N1 ≤ N1 + l.val := Nat.le_add_right N1 l.val
      exact (Nat.not_lt_of_ge hge hcontra).elim
  · intro k j hjk
    refine Fin.addCases (motive := fun j => j < Fin.natAdd N1 k →
      joinTest common residual j
        (joinPoint common residual (Fin.natAdd N1 k)) = 0) ?_ ?_ j hjk
    · intro l hlk
      simp only [joinTest, joinPoint, Fin.addCases_right, Fin.addCases_left]
      change residual.test l (fun s => matOfVec (common.zeros k s)) = 0
      rw [test_apply_coded, crossCheck_spec hx l k]
      exact rfl
    · intro l hlk
      have hlt : l < k := by
        exact Nat.add_lt_add_iff_left.mp hlk
      simp only [joinTest, joinPoint, Fin.addCases_right]
      rw [common.test_apply, TriangularZeroCert.triCheck_spec ht0 hlt]
      exact rfl

/-- The joined zero evaluations are linearly independent. -/
lemma join_independent {N0 N1 : ℕ} (common : TriangularZeroCert N0)
    (residual : TriangularZeroCert N1)
    (hd0 : common.diagCheck = true) (ht0 : common.triCheck = true)
    (hd1 : residual.diagCheck = true) (ht1 : residual.triCheck = true)
    (hx : crossCheck common residual = true) :
    LinearIndependent F3 (fun i => evAt (joinPoint common residual i)) := by
  apply linearIndependent_evAt_of_triangular
  · exact join_diag common residual hd0 hd1
  · exact join_tri common residual ht0 ht1 hx

/-- Every joined point is a zero of the semantic quartic. -/
lemma evalMap_joinPoint_eq_zero {α : P4c F3} {S : Finset (Fin 24)}
    (hs : S = SupportF3.support4 α) {N0 N1 : ℕ}
    (common : TriangularZeroCert N0) (residual : TriangularZeroCert N1)
    (hac : ∀ j, (residual.coeff j : F3) = α j)
    (hz0 : commonZeroCheck S common = true) (hz1 : residual.zeroCheck = true)
    (i : Fin (N1 + N0)) : evalMap (coeffP4 α) (joinPoint common residual i) = 0 := by
  rw [evalMap_coeffP4_apply]
  refine Fin.addCases (motive := fun i =>
    eval4 α (joinPoint common residual i) = 0) ?_ ?_ i
  · intro k
    rw [joinPoint, Fin.addCases_left]
    exact residual.eval4_point_eq_zero hac hz1 k
  · intro k
    rw [joinPoint, Fin.addCases_right]
    exact eval4_point_eq_zero_of_common hs common hz0 k

/-- A reusable common block and a coefficient-specific residual block, together
with an image-rank witness, form a complete coded positivity certificate. -/
def SupportSplitCertifiedPositive (α : P4c F3) : Prop :=
  ∃ (r N0 N1 : ℕ) (S : Finset (Fin 24))
    (common : TriangularZeroCert N0) (residual : TriangularZeroCert N1)
    (_R : ImageRankWitness r α),
    S = SupportF3.support4 α ∧
    (∀ j, (residual.coeff j : F3) = α j) ∧
    commonZeroCheck S common = true ∧
    common.diagCheck = true ∧ common.triCheck = true ∧
    residual.zeroCheck = true ∧ residual.diagCheck = true ∧
    residual.triCheck = true ∧ crossCheck common residual = true ∧
    N0 + N1 + r = 4 ^ 4

/-- Checked block-triangular common and residual zeros prove `f`-zpd. -/
theorem isFZPD4_of_supportSplitCertifiedPositive {α : P4c F3}
    (h : SupportSplitCertifiedPositive α) : IsFZPD4 α := by
  obtain ⟨r, N0, N1, S, common, residual, R, hs, hac,
    hz0, hd0, ht0, hz1, hd1, ht1, hx, hNr⟩ := h
  have hzero : ∀ i, evalMap (coeffP4 α) (joinPoint common residual i) = 0 :=
    evalMap_joinPoint_eq_zero hs common residual hac hz0 hz1
  have hli : LinearIndependent F3 (fun i => evAt (joinPoint common residual i)) :=
    join_independent common residual hd0 ht0 hd1 ht1 hx
  have hlower := ExamplesF3.V0Negative.finrank_Ef_ge_of_independent'
    α (joinPoint common residual) hzero hli
  rw [Fintype.card_fin] at hlower
  have hsum : N1 + N0 + r = 4 ^ 4 := by
    calc
      N1 + N0 + r = N0 + N1 + r := by rw [Nat.add_comm N1 N0]
      _ = 4 ^ 4 := hNr
  have hEq : N1 + N0 = 4 ^ 4 - r := Nat.eq_sub_of_add_eq hsum
  have htarget : 4 ^ 4 - rf (coeffP4 α) ≤ N1 + N0 := by
    calc
      4 ^ 4 - rf (coeffP4 α) ≤ 4 ^ 4 - r :=
        Nat.sub_le_sub_left R.rank_le (4 ^ 4)
      _ = N1 + N0 := hEq.symm
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply ExamplesF3.V0Negative.isFZPDGen_of_finrank_ge
  exact le_trans htarget hlower

/-- The special case of a split certificate with `252` joined zeros and no
separate image-rank witness.  It applies whenever the coefficient sum is
nonzero, since then the image rank is four. -/
def SupportSplit252CertifiedPositive (α : P4c F3) : Prop :=
  ∃ (N0 N1 : ℕ) (S : Finset (Fin 24))
    (common : TriangularZeroCert N0) (residual : TriangularZeroCert N1),
    S = SupportF3.support4 α ∧
    (∀ j, (residual.coeff j : F3) = α j) ∧
    commonZeroCheck S common = true ∧
    common.diagCheck = true ∧ common.triCheck = true ∧
    residual.zeroCheck = true ∧ residual.diagCheck = true ∧
    residual.triCheck = true ∧ crossCheck common residual = true ∧
    N0 + N1 = 252

/-- On the nonzero-sum stratum, `252` checked block-triangular zeros prove
positivity without any additional image-rank data. -/
theorem isFZPD4_of_sum4_ne_of_supportSplit252CertifiedPositive {α : P4c F3}
    (hS : sum4 α ≠ 0) (h : SupportSplit252CertifiedPositive α) : IsFZPD4 α := by
  obtain ⟨N0, N1, S, common, residual, hs, hac,
    hz0, hd0, ht0, hz1, hd1, ht1, hx, hN⟩ := h
  have hzero : ∀ i, evalMap (coeffP4 α) (joinPoint common residual i) = 0 :=
    evalMap_joinPoint_eq_zero hs common residual hac hz0 hz1
  have hli : LinearIndependent F3 (fun i => evAt (joinPoint common residual i)) :=
    join_independent common residual hd0 ht0 hd1 ht1 hx
  have hlower := ExamplesF3.V0Negative.finrank_Ef_ge_of_independent'
    α (joinPoint common residual) hzero hli
  rw [Fintype.card_fin] at hlower
  have hsumGen : sumGen (coeffP4 α) ≠ 0 := by
    rw [sumGen_coeffP4]
    exact hS
  have hrf : rf (coeffP4 α) = 4 :=
    paper_lem_deg4_rf4 (F := F3) (m := 4) (Or.inr rfl) (coeffP4 α) hsumGen
  have hjoined : N1 + N0 = 252 := by
    rw [Nat.add_comm]
    exact hN
  have htarget : 4 ^ 4 - rf (coeffP4 α) = N1 + N0 := by
    rw [hrf, hjoined]
    exact of_decide_eq_true rfl
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply ExamplesF3.V0Negative.isFZPDGen_of_finrank_ge
  rw [htarget]
  exact hlower

/-- Block certificates for every member of an explicit representative list. -/
def SupportSplitCertifiedList (reps : List (P4c F3)) : Prop :=
  ∀ β ∈ reps, SupportSplitCertifiedPositive β

/-- The complete support-four statement follows from block certificates and a
separately proved corrected-orbit coverage theorem for an explicit list. -/
theorem statement_support4_f3_of_orbitSupportSplitCertificate
    {reps : List (P4c F3)} (hpos : SupportSplitCertifiedList reps)
    (hcover : Support4OrbitCoverage reps) : Statement_support4_f3 := by
  apply Support4.statement_support4_f3_of_memV0
  intro α hs hneg
  by_contra hV
  obtain ⟨β, hβ, hrel⟩ := hcover α hs hV
  have hβpos : IsFZPD4 β :=
    isFZPD4_of_supportSplitCertifiedPositive (hpos β hβ)
  exact hneg ((ExactCountCertificate.isFZPD4_iff_of_eqvGen hrel).mp hβpos)

/-- The same reduction stated directly on the canonical restricted transversal.
This version is useful for a semantic proof that does not need computable reps. -/
theorem statement_support4_f3_of_canonicalRepSupportSplit
    (hpos : ∀ x : NonV0Orbit, SupportSplitCertifiedPositive (canonicalRep x)) :
    Statement_support4_f3 := by
  apply statement_support4_f3_of_positiveList_canonicalReps
  intro β hβ
  rw [canonicalReps, List.mem_map] at hβ
  obtain ⟨x, _hx, rfl⟩ := hβ
  exact isFZPD4_of_supportSplitCertifiedPositive (hpos x)



#print axioms Zpd.FzpdM2.Sparse4.allFinFast
#print axioms Zpd.FzpdM2.Sparse4.allFinFast_spec
#print axioms Zpd.FzpdM2.Sparse4.allFin_intro
#print axioms Zpd.FzpdM2.Sparse4.zeroCheckFast
#print axioms Zpd.FzpdM2.Sparse4.zeroCheckFast_spec
#print axioms Zpd.FzpdM2.Sparse4.zeroCheck_of_fast
#print axioms Zpd.FzpdM2.Sparse4.diagCheckFast
#print axioms Zpd.FzpdM2.Sparse4.diagCheckFast_spec
#print axioms Zpd.FzpdM2.Sparse4.diagCheck_of_fast
#print axioms Zpd.FzpdM2.Sparse4.triCheckFast
#print axioms Zpd.FzpdM2.Sparse4.triCheckFast_spec
#print axioms Zpd.FzpdM2.Sparse4.triCheck_of_fast
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheckFast
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheckFast_spec
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheck_of_fast
#print axioms Zpd.FzpdM2.Sparse4.crossCheckFast
#print axioms Zpd.FzpdM2.Sparse4.crossCheckFast_spec
#print axioms Zpd.FzpdM2.Sparse4.crossCheck_of_fast
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheck
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.crossCheck
#print axioms Zpd.FzpdM2.Sparse4.crossCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.test_apply_coded
#print axioms Zpd.FzpdM2.Sparse4.eval4_point_eq_zero_of_common
#print axioms Zpd.FzpdM2.Sparse4.joinPoint
#print axioms Zpd.FzpdM2.Sparse4.joinTest
#print axioms Zpd.FzpdM2.Sparse4.join_diag
#print axioms Zpd.FzpdM2.Sparse4.join_tri
#print axioms Zpd.FzpdM2.Sparse4.join_independent
#print axioms Zpd.FzpdM2.Sparse4.evalMap_joinPoint_eq_zero
#print axioms Zpd.FzpdM2.Sparse4.SupportSplitCertifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_supportSplitCertifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.SupportSplit252CertifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_of_sum4_ne_of_supportSplit252CertifiedPositive
#print axioms Zpd.FzpdM2.Sparse4.SupportSplitCertifiedList
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_orbitSupportSplitCertificate
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_canonicalRepSupportSplit


end Zpd.FzpdM2.Sparse4
