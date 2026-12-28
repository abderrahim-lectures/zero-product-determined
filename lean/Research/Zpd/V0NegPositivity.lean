import Research.Zpd.V0NegBlocks

/-! # General-size and coded restricted positivity certificates -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Build a restricted rank certificate from its packed monomial pairing. -/
def mkRestrictedRankCert {N : ℕ} (Z : RestrictedZeros N)
    (pivot : Fin N → Fin 81) (L : Matrix (Fin N) (Fin N) F3)
    (pair : L * (fun i j => (wCoordCode (pivot j) (Z.code i) : F3))ᵀ = 1) :
    RestrictedRankCert N where
  Z := Z
  pivot := pivot
  L := L
  pair := by
    change L * (fun i j => wCoordForm (pivot j) (fun s => bmat (Z.code i s)))ᵀ = 1
    apply Matrix.ext
    intro i j
    have h := congrFun (congrFun pair i) j
    simpa only [Matrix.mul_apply, Matrix.transpose, RestrictedZeros.Z,
      wCoordForm_bmat] using h

/-- A restricted rank certificate of size `N = 81 - r_f` proves positivity. -/
theorem isFZPD4_of_restrictedRank {N : ℕ} {α : P4c F3} (hα : MemV0 F3 α)
    (C : RestrictedRankCert N) (hzero : ∀ i, eval4 α (C.Z.Z i) = 0)
    (hcard : 175 + N = 4 ^ 4 - rf (coeffP4 α)) : IsFZPD4 α := by
  have hfullzero : ∀ i, evalMap (coeffP4 α) (fullZ C i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    rcases i with q | j
    · exact universalZ_zero hα q
    · exact hzero j
  have hlower := finrank_Ef_ge_of_independent' α (fullZ C) hfullzero (fullZ_independent C)
  have hcard' : Fintype.card (UniversalIdx ⊕ Fin N) = 4 ^ 4 - rf (coeffP4 α) := by
    rw [Fintype.card_sum, universalIdx_card, Fintype.card_fin]
    exact hcard
  rw [hcard'] at hlower
  exact (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
    (isFZPDGen_of_finrank_ge (coeffP4 α) hlower)

/-- Decode a coded zero-tuple identity into the semantic `eval4` statement. -/
lemma eval4_bmat_eq_zero_of_evalVec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) {x : Fin 4 → Vec3}
    (hx : evalVec ac (fun s => stdOfB (x s)) = zeroVec) :
    eval4 α (fun s => bmat (x s)) = 0 := by
  have h := matOfVec_evalVec ac hac (fun s => stdOfB (x s))
  rw [hx] at h
  change matOfVec zeroVec = eval4 α (fun s => bmat (x s)) at h
  rw [matOfVec_zero] at h
  exact h.symm

/-- Monomial coordinate point in the three nonidentity coordinates. -/
def monomialPoint (q : Fin 81) : Fin 4 → M2 F3 :=
  fun s => bmat (basisVec (digit3 q s).succ)

/-- Packed form of `monomialPoint`. -/
def monomialPointCode (q : Fin 81) : Fin 4 → Vec3 :=
  fun s => basisVec (digit3 q s).succ

/-- `monomialPoint` is the decode of its packed representation. -/
lemma monomialPoint_eq (q : Fin 81) :
    monomialPoint q = fun s => bmat (monomialPointCode q s) := rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative


namespace Zpd.FzpdM2.ExamplesF3.V0Negative

/-- Boolean equality of one matrix row, used to bound kernel reduction in
large certificate matrices. -/
def rowEqBool (q : ℕ) [Fact q.Prime] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (ZMod q)) (i : Fin m) : Bool :=
  (List.finRange n).all (fun j => if A i j = B i j then true else false)

/-- Soundness of the one-row equality checker. -/
lemma rowEqBool_spec {q : ℕ} [Fact q.Prime] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) (ZMod q)} {i : Fin m}
    (h : rowEqBool q A B i = true) : A i = B i := by
  funext j
  have hj := (List.all_eq_true.mp h) j (List.mem_finRange j)
  by_cases hij : A i j = B i j
  · exact hij
  · simp [hij] at hj

end Zpd.FzpdM2.ExamplesF3.V0Negative


namespace Zpd.FzpdM2.ExamplesF3.V0Negative

/-- Boolean check of one row of `L * Bᵀ`, computed without first constructing
the full matrix product. -/
def mulTransposeRowEqBool (q : ℕ) [Fact q.Prime] {n : ℕ}
    (L B : Matrix (Fin n) (Fin n) (ZMod q)) (i : Fin n) : Bool :=
  (List.finRange n).all (fun j =>
    if (∑ k, L i k * B j k) = (1 : Matrix (Fin n) (Fin n) (ZMod q)) i j
    then true else false)

/-- Soundness of the direct row product checker. -/
lemma mulTransposeRowEqBool_spec {q : ℕ} [Fact q.Prime] {n : ℕ}
    {L B : Matrix (Fin n) (Fin n) (ZMod q)} {i : Fin n}
    (h : mulTransposeRowEqBool q L B i = true) :
    (L * Bᵀ) i = (1 : Matrix (Fin n) (Fin n) (ZMod q)) i := by
  funext j
  have hj := (List.all_eq_true.mp h) j (List.mem_finRange j)
  by_cases hij : (∑ k, L i k * B j k) =
      (1 : Matrix (Fin n) (Fin n) (ZMod q)) i j
  · exact hij
  · simp [hij] at hj

end Zpd.FzpdM2.ExamplesF3.V0Negative
