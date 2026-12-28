import Research.Zpd.FzpdM2Deg3F2Cert
import Research.Zpd.FzpdM2OrbitInfrastructure

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Zpd.FzpdM2.Deg3F2

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.PaperBits Zpd.FZPDM2.LieBoundary
open Zpd.FZPDM2.ExtensionCert Zpd.FZPDM2.PaperDeg3 Zpd.FZPDM2.OrbitDeg3

variable {F : Type*} [Field F]



/-! ## Field-cardinality-two extraction of Boolean coefficients -/

lemma eq_zero_or_one_of_card_two (h : Nat.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  have hfin : Finite F := (Nat.card_ne_zero.mp (by omega)).2
  haveI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact h
  classical
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (Or.inl h0)
  have hx1 : x ≠ 1 := fun h1 => hx (Or.inr h1)
  have h0 : (0 : F) ≠ 1 := zero_ne_one
  have hcard3 : ({0, 1, x} : Finset F).card = 3 := by
    have hnot0 : (0 : F) ∉ ({1, x} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0, Ne.symm hx0⟩
    have hnot1 : (1 : F) ∉ ({x} : Finset F) := by
      simp only [Finset.mem_singleton]
      exact Ne.symm hx1
    rw [show ({0, 1, x} : Finset F) = insert 0 (insert 1 {x}) from rfl]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1]
    simp only [Finset.card_singleton]
  have hle : ({0, 1, x} : Finset F).card ≤ Fintype.card F := Finset.card_le_univ _
  rw [hcard] at hle
  rw [hcard3] at hle
  exact absurd hle (by decide)

lemma bitF_eq_zero_iff (b : Bool) : bitF (F := F) b = 0 ↔ b = false := by
  cases b <;> simp [bitF]

lemma matBits_eq_zero_iff {b : BitMat} :
    matBits (F := F) b = 0 ↔ b = zeroBit := by
  constructor
  · intro h
    funext i j
    have hij : bitF (F := F) (b i j) = 0 := by
      have := congr_fun (congr_fun h i) j
      simpa [matBits] using this
    exact (bitF_eq_zero_iff (F := F) (b i j)).mp hij
  · intro h; subst h; exact matBits_zeroBit

noncomputable def bitsOfM2 (h : Nat.card F = 2) (m : Zpd.M2 F) : BitMat :=
  fun i j => @decide (m i j = 1) (Classical.propDecidable _)

lemma matBits_bitsOfM2 (h : Nat.card F = 2) (m : Zpd.M2 F) :
    matBits (F := F) (bitsOfM2 h m) = m := by
  classical
  ext i j
  have hb : bitsOfM2 h m i j = decide (m i j = 1) := rfl
  simp only [matBits, hb]
  by_cases h1 : m i j = 1
  · simp [h1, bitF]
  · have hz := eq_zero_or_one_of_card_two h (m i j)
    rcases hz with h0 | h1'
    · simp [h0, h1, bitF]
    · exact absurd h1' h1

def codeOfMatNat (X : BitMat) : Nat :=
  (if X 0 0 then 1 else 0) + (if X 0 1 then 2 else 0) +
  (if X 1 0 then 4 else 0) + (if X 1 1 then 8 else 0)

lemma codeOfMatNat_lt (X : BitMat) : codeOfMatNat X < 16 := by
  unfold codeOfMatNat
  split_ifs <;> omega

def codeOfMat (X : BitMat) : Fin 16 := ⟨codeOfMatNat X, codeOfMatNat_lt X⟩

lemma matOfCode_codeOfMat (X : BitMat) : matOfCode (codeOfMat X).val = X := by
  cases h00 : X 0 0 <;> cases h01 : X 0 1 <;>
  cases h10 : X 1 0 <;> cases h11 : X 1 1 <;>
  funext i j <;> fin_cases i <;> fin_cases j <;>
  simp [codeOfMat, codeOfMatNat, matOfCode, h00, h01, h10, h11]

lemma ZOfCodes_codeOfMat (X : Fin 3 → BitMat) :
    ZOfCodes (codeOfMat (X 0)).val (codeOfMat (X 1)).val (codeOfMat (X 2)).val = X := by
  funext k
  fin_cases k
  · dsimp [ZOfCodes]; exact matOfCode_codeOfMat (X 0)
  · dsimp [ZOfCodes]; exact matOfCode_codeOfMat (X 1)
  · dsimp [ZOfCodes]; exact matOfCode_codeOfMat (X 2)

noncomputable def alphaBits (h : Nat.card F = 2) (α : Zpd.FzpdM2.P3c F) :
    Fin 6 → Bool :=
  fun i => @decide (α i = 1) (Classical.propDecidable _)

lemma coeffOfBits_alphaBits (h : Nat.card F = 2) (α : Zpd.FzpdM2.P3c F) :
    coeffOfBits (F := F) (alphaBits h α) = α := by
  classical
  funext i
  have hb : alphaBits h α i = decide (α i = 1) := rfl
  simp only [coeffOfBits, hb]
  by_cases h1 : α i = 1
  · simp [h1, bitF]
  · have hz := eq_zero_or_one_of_card_two h (α i)
    rcases hz with h0 | h1'
    · simp [h0, h1, bitF]
    · exact absurd h1' h1

/-! ## Negative witnesses for the two exceptional representatives -/

def impCheckA : Bool :=
  allFin 16 fun a => allFin 16 fun b => allFin 16 fun c =>
    (! bitMatEq (evalBit3 coeffA (ZOfCodes a.val b.val c.val)) zeroBit) ||
      boolEq (phiABit (ZOfCodes a.val b.val c.val)) false

lemma impCheckA_true : impCheckA = true := by rfl

lemma impCheckA_spec {X : Fin 3 → BitMat}
    (hX : evalBit3 coeffA X = zeroBit) : phiABit X = false := by
  have h := allFin_spec (allFin_spec (allFin_spec impCheckA_true
      (codeOfMat (X 0))) (codeOfMat (X 1))) (codeOfMat (X 2))
  rw [ZOfCodes_codeOfMat X, hX] at h
  have hz : bitMatEq zeroBit zeroBit = true := by simp [bitMatEq, boolEq]
  rw [hz] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact boolEq_true h

lemma phiA_zero_of_eval_repA_zero [CharP F 2] (hcard : Nat.card F = 2)
    (x : Fin 3 → Zpd.M2 F) (hx : eval3 (repA3 F) x = 0) :
    phiA (F := F) x = 0 := by
  let X : Fin 3 → BitMat := fun k => bitsOfM2 hcard (x k)
  have hX : (fun k => matBits (F := F) (X k)) = x := by
    funext k; exact matBits_bitsOfM2 hcard (x k)
  have heval : eval3 (coeffOfBits (F := F) coeffA)
      (fun k => matBits (F := F) (X k)) = 0 := by
    rw [hX, coeffOfBits_coeffA (F := F)]
    exact hx
  have hbits : evalBit3 coeffA X = zeroBit := by
    have h := eval3_coeffOfBits (F := F) coeffA X
    rw [heval] at h
    exact (matBits_eq_zero_iff (F := F)).mp h.symm
  have hphi := phiA_apply_matBits (F := F) X
  rw [← hX, hphi, impCheckA_spec hbits]
  rfl

def impCheckB : Bool :=
  allFin 16 fun a => allFin 16 fun b => allFin 16 fun c =>
    (! bitMatEq (evalBit3 coeffB (ZOfCodes a.val b.val c.val)) zeroBit) ||
      boolEq (phiBBit (ZOfCodes a.val b.val c.val)) false

lemma impCheckB_true : impCheckB = true := by rfl

lemma impCheckB_spec {X : Fin 3 → BitMat}
    (hX : evalBit3 coeffB X = zeroBit) : phiBBit X = false := by
  have h := allFin_spec (allFin_spec (allFin_spec impCheckB_true
      (codeOfMat (X 0))) (codeOfMat (X 1))) (codeOfMat (X 2))
  rw [ZOfCodes_codeOfMat X, hX] at h
  have hz : bitMatEq zeroBit zeroBit = true := by simp [bitMatEq, boolEq]
  rw [hz] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact boolEq_true h

lemma phiB_zero_of_eval_repB_zero [CharP F 2] (hcard : Nat.card F = 2)
    (x : Fin 3 → Zpd.M2 F) (hx : eval3 (repB3 F) x = 0) :
    phiB (F := F) x = 0 := by
  let X : Fin 3 → BitMat := fun k => bitsOfM2 hcard (x k)
  have hX : (fun k => matBits (F := F) (X k)) = x := by
    funext k; exact matBits_bitsOfM2 hcard (x k)
  have heval : eval3 (coeffOfBits (F := F) coeffB)
      (fun k => matBits (F := F) (X k)) = 0 := by
    rw [hX, coeffOfBits_coeffB (F := F)]
    exact hx
  have hbits : evalBit3 coeffB X = zeroBit := by
    have h := eval3_coeffOfBits (F := F) coeffB X
    rw [heval] at h
    exact (matBits_eq_zero_iff (F := F)).mp h.symm
  have hphi := phiB_apply_matBits (F := F) X
  rw [← hX, hphi, impCheckB_spec hbits]
  rfl

lemma matBits_code_one : matBits (F := F) (matOfCode 1) = Zpd.E 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBits, matOfCode, bitF, Zpd.E]
lemma matBits_code_two : matBits (F := F) (matOfCode 2) = Zpd.E 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBits, matOfCode, bitF, Zpd.E]
lemma matBits_code_four : matBits (F := F) (matOfCode 4) = Zpd.E 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBits, matOfCode, bitF, Zpd.E]

lemma phiA_trip_formula (a b c : Zpd.M2 F) :
    phiA (F := F) (trip3 a b c) =
      (a 0 0 + a 0 1) * (b 0 1 * c 1 0 + b 1 0 * c 0 1) := by
  simp [phiA, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two,
    bitAt, fin2OfBool, trip3_zero, trip3_one, trip3_two]
  ring

lemma phiA_E_values [CharP F 2] :
    phiA (F := F) (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0)) = 1 ∧
    phiA (F := F) (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 0 0) (Zpd.E 1 0)) = 0 := by
  constructor
  · rw [phiA_trip_formula]; simp [Zpd.E]
  · rw [phiA_trip_formula]; simp [Zpd.E]

lemma phiB_E_values [CharP F 2] :
    phiB (F := F) (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0)) = 0 ∧
    phiB (F := F) (trip3 (Zpd.E 1 0 : Zpd.M2 F) (Zpd.E 0 0) (Zpd.E 0 1)) = 1 := by
  constructor
  · have h := phiB_apply_matBits (F := F) (x := ZOfCodes 2 4 1)
    have hfun : (fun k => matBits (F := F) (ZOfCodes 2 4 1 k)) =
        trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0) := by
      funext k; fin_cases k
      · dsimp [ZOfCodes]; exact matBits_code_two
      · dsimp [ZOfCodes]; exact matBits_code_four
      · dsimp [ZOfCodes]; exact matBits_code_one
    rw [hfun] at h
    rw [h]; rfl
  · have h := phiB_apply_matBits (F := F) (x := ZOfCodes 4 1 2)
    have hfun : (fun k => matBits (F := F) (ZOfCodes 4 1 2 k)) =
        trip3 (Zpd.E 1 0 : Zpd.M2 F) (Zpd.E 0 0) (Zpd.E 0 1) := by
      funext k; fin_cases k
      · dsimp [ZOfCodes]; exact matBits_code_four
      · dsimp [ZOfCodes]; exact matBits_code_one
      · dsimp [ZOfCodes]; exact matBits_code_two
    rw [hfun] at h
    rw [h]; rfl

lemma evalA_pair [CharP F 2] :
    eval3 (repA3 F) (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0)) =
    eval3 (repA3 F) (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 0 0) (Zpd.E 1 0)) := by
  rw [eval3_repA_trip, eval3_repA_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two]

lemma evalB_pair [CharP F 2] :
    eval3 (repB3 F) (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0)) =
    eval3 (repB3 F) (trip3 (Zpd.E 1 0 : Zpd.M2 F) (Zpd.E 0 0) (Zpd.E 0 1)) := by
  rw [eval3_repB_trip, eval3_repB_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two]

lemma not_isFZPD3_repA [CharP F 2] (hcard : Nat.card F = 2) :
    ¬ Zpd.FzpdM2.IsFZPD3 (repA3 F) := by
  intro h
  have hf := h
  change Zpd.IsFZPD 3 (Zpd.FZPDM2.toML3
    (Zpd.FzpdM2.coeffP3 (repA3 F))) at hf
  obtain ⟨τ, hτ⟩ := hf (phiA (F := F)) (by
    intro z hz0
    rw [Zpd.FZPDM2.toML3_apply] at hz0
    exact phiA_zero_of_eval_repA_zero hcard z hz0)
  let x : Fin 3 → Zpd.M2 F := trip3 (Zpd.E 0 0) (Zpd.E 0 1) (Zpd.E 1 0)
  let y : Fin 3 → Zpd.M2 F := trip3 (Zpd.E 0 1) (Zpd.E 0 0) (Zpd.E 1 0)
  have hx := hτ x
  have hy := hτ y
  rw [Zpd.FZPDM2.toML3_apply] at hx hy
  change phiA (F := F) x = τ (eval3 (repA3 F) x) at hx
  change phiA (F := F) y = τ (eval3 (repA3 F) y) at hy
  have heq : phiA (F := F) x = phiA (F := F) y := by
    rw [hx, hy, evalA_pair (F := F)]
  rw [(phiA_E_values (F := F)).1, (phiA_E_values (F := F)).2] at heq
  exact one_ne_zero heq

lemma not_isFZPD3_repB [CharP F 2] (hcard : Nat.card F = 2) :
    ¬ Zpd.FzpdM2.IsFZPD3 (repB3 F) := by
  intro h
  have hf := h
  change Zpd.IsFZPD 3 (Zpd.FZPDM2.toML3
    (Zpd.FzpdM2.coeffP3 (repB3 F))) at hf
  obtain ⟨τ, hτ⟩ := hf (phiB (F := F)) (by
    intro z hz0
    rw [Zpd.FZPDM2.toML3_apply] at hz0
    exact phiB_zero_of_eval_repB_zero hcard z hz0)
  let x : Fin 3 → Zpd.M2 F := trip3 (Zpd.E 0 1) (Zpd.E 1 0) (Zpd.E 0 0)
  let y : Fin 3 → Zpd.M2 F := trip3 (Zpd.E 1 0) (Zpd.E 0 0) (Zpd.E 0 1)
  have hx := hτ x
  have hy := hτ y
  rw [Zpd.FZPDM2.toML3_apply] at hx hy
  change phiB (F := F) x = τ (eval3 (repB3 F) x) at hx
  change phiB (F := F) y = τ (eval3 (repB3 F) y) at hy
  have heq : phiB (F := F) x = phiB (F := F) y := by
    rw [hx, hy, evalB_pair (F := F)]
  rw [(phiB_E_values (F := F)).1, (phiB_E_values (F := F)).2] at heq
  exact zero_ne_one heq

/-! ## The twelve corrected `G₃`-orbit roots and their coverage -/

def pIdx : Fin 12 → Fin 6 → Fin 6
  | ⟨0, _⟩, i => ![0, 1, 2, 3, 4, 5] i
  | ⟨1, _⟩, i => ![5, 3, 4, 1, 2, 0] i
  | ⟨2, _⟩, i => ![1, 0, 4, 5, 2, 3] i
  | ⟨3, _⟩, i => ![3, 5, 2, 0, 4, 1] i
  | ⟨4, _⟩, i => ![3, 2, 5, 4, 0, 1] i
  | ⟨5, _⟩, i => ![1, 4, 0, 2, 5, 3] i
  | ⟨6, _⟩, i => ![5, 4, 3, 2, 1, 0] i
  | ⟨7, _⟩, i => ![0, 2, 1, 4, 3, 5] i
  | ⟨8, _⟩, i => ![4, 5, 1, 0, 3, 2] i
  | ⟨9, _⟩, i => ![2, 0, 3, 5, 1, 4] i
  | ⟨10, _⟩, i => ![2, 3, 0, 1, 5, 4] i
  | ⟨11, _⟩, i => ![4, 1, 5, 3, 0, 2] i
  | _, _ => 0

lemma pIdx_formula (k : Fin 12) (i : Fin 6) :
    lexPos3 (permIndex3 ((g3OfIndex k).1⁻¹ * Zpd.permOf (lexInv3 i) *
      (revPow3 (g3OfIndex k).2)⁻¹)) = pIdx k i := by
  change (g3IdxComp (g3OfIndex k)).invFun i = pIdx k i
  fin_cases k <;> fin_cases i <;>
    dsimp [g3IdxComp, g3OfIndex, Zpd.permOf, Zpd.pv1, Zpd.pv2, Zpd.pv3,
      Zpd.pv4, Zpd.pv5, Zpd.pv6, revPow3, permIndex3, lexPos3, lexInv3, pIdx] <;> rfl

lemma actG3_coeffOfBits_pIdx (k : Fin 12) (b : Fin 6 → Bool) :
    actG3 (g3OfIndex k) (coeffOfBits (F := F) b) =
      coeffOfBits (F := F) (fun i => b (pIdx k i)) := by
  rw [← actG3Comp_eq (g := g3OfIndex k) (v := coeffOfBits (F := F) b)]
  ext i
  change bitF (b (lexPos3 (permIndex3 ((g3OfIndex k).1⁻¹ *
    Zpd.permOf (lexInv3 i) * (revPow3 (g3OfIndex k).2)⁻¹)))) =
    bitF (b (pIdx k i))
  rw [pIdx_formula]

def roots : Fin 12 → Fin 6 → Bool
  | 0 => coeffA
  | 1 => coeffB
  | 2 => R0Bits
  | 3 => R1Bits
  | 4 => R2Bits
  | 5 => R3Bits
  | 6 => R4Bits
  | 7 => R5Bits
  | 8 => R6Bits
  | 9 => R7Bits
  | 10 => R8Bits
  | 11 => R9Bits

def orbitFinset (r : Fin 6 → Bool) : Finset (Fin 6 → Bool) :=
  Finset.univ.image (fun k : Fin 12 => fun i => r (pIdx k i))

def rootsFinset : Finset (Fin 6 → Bool) :=
  Finset.univ.biUnion (fun k : Fin 12 => orbitFinset (roots k))

lemma cover_all :
    (Finset.univ.filter (fun b : Fin 6 → Bool => b ≠ 0)) ⊆ rootsFinset := by
  exact of_decide_eq_true rfl

lemma isFZPD3_roots [CharP F 2] (k : Fin 12) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) (roots k)) := by
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  · exact isFZPD3_R0 (F := F)
  · exact isFZPD3_R1 (F := F)
  · exact isFZPD3_R2 (F := F)
  · exact isFZPD3_R3 (F := F)
  · exact isFZPD3_R4 (F := F)
  · exact isFZPD3_R5 (F := F)
  · exact isFZPD3_R6 (F := F)
  · exact isFZPD3_R7 (F := F)
  · exact isFZPD3_R8 (F := F)
  · exact isFZPD3_R9 (F := F)

/-! ## `thm:f2-deg3` in corrected form -/

theorem paper_thm_f2_deg3 : Statement_f2_deg3_fixed := by
  intro K _K _charK hcard α hα
  classical
  let b : Fin 6 → Bool := alphaBits (F := K) hcard α
  have hb_eq : coeffOfBits (F := K) b = α :=
    coeffOfBits_alphaBits hcard α
  have hbne : b ≠ 0 := by
    intro hb0
    apply hα
    rw [← hb_eq, hb0]
    funext i
    simp [coeffOfBits, bitF]
  have hcov : b ∈ rootsFinset :=
    cover_all (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbne⟩)
  rw [rootsFinset] at hcov
  rcases Finset.mem_biUnion.mp hcov with ⟨k, _hk, hbroot⟩
  rcases Finset.mem_image.mp hbroot with ⟨k', _hk', hk'eq⟩
  have hs : SameG3OrbitPaper (coeffOfBits (F := K) b)
      (coeffOfBits (F := K) (roots k)) := by
    have h := eqvGen_actG3 (g := g3OfIndex k')
      (v := coeffOfBits (F := K) (roots k))
    rw [actG3_coeffOfBits_pIdx] at h
    rw [hk'eq] at h
    exact h
  constructor
  · intro hnot
    by_cases hk0 : k = 0
    · left
      rw [hk0] at hs
      have hroot0 : coeffOfBits (F := K) (roots 0) = repA3 K := by
        change coeffOfBits (F := K) coeffA = repA3 K
        exact coeffOfBits_coeffA
      rw [hroot0] at hs
      rw [hb_eq] at hs
      exact hs
    · by_cases hk1 : k = 1
      · right
        rw [hk1] at hs
        have hroot1 : coeffOfBits (F := K) (roots 1) = repB3 K := by
          change coeffOfBits (F := K) coeffB = repB3 K
          exact coeffOfBits_coeffB
        rw [hroot1] at hs
        rw [hb_eq] at hs
        exact hs
      · exfalso
        have hpos : Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := K) b) :=
          (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hs).mpr
            (isFZPD3_roots (F := K) k hk0 hk1)
        rw [hb_eq] at hpos
        exact hnot hpos
  · intro horbit hpos
    have hnotA : ¬ Zpd.FzpdM2.IsFZPD3 (repA3 K) :=
      not_isFZPD3_repA (F := K) hcard
    have hnotB : ¬ Zpd.FzpdM2.IsFZPD3 (repB3 K) :=
      not_isFZPD3_repB (F := K) hcard
    rcases horbit with hA | hB
    · apply hnotA
      exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hA).mp hpos
    · apply hnotB
      exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hB).mp hpos



/-! ## Axiom audit commands -/
#print axioms paper_thm_f2_deg3
#print axioms isFZPD3_R0
#print axioms isFZPD3_R1
#print axioms isFZPD3_R2
#print axioms isFZPD3_R3
#print axioms isFZPD3_R4
#print axioms isFZPD3_R5
#print axioms isFZPD3_R6
#print axioms isFZPD3_R7
#print axioms isFZPD3_R8
#print axioms isFZPD3_R9
#print axioms not_isFZPD3_repA
#print axioms not_isFZPD3_repB
#print axioms cover_all
#print axioms pIdx_formula
#print axioms impCheckA_true
#print axioms impCheckB_true

end Zpd.FzpdM2.Deg3F2
