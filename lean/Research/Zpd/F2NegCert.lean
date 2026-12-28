import Research.Zpd.FzpdM2F2Deg4Orbits
import Research.Zpd.FzpdM2LieBoundary
import Research.Zpd.FzpdM2Cert4
import Research.Zpd.FzpdM2Deg4Squarefree

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

local notation "F2" => ZMod 2

lemma zmod2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Boolean entries of a binary matrix. -/
noncomputable def bitsOfM2F2 (m : M2 F2) : BitMat :=
  fun i j => @decide (m i j = 1) (Classical.propDecidable _)

lemma matBits_bitsOfM2F2 (m : M2 F2) :
    matBits (F := F2) (bitsOfM2F2 m) = m := by
  classical
  ext i j
  simp only [matBits, bitsOfM2F2]
  by_cases h1 : m i j = 1
  · simp [h1, bitF] <;> rfl
  · rcases zmod2_eq_zero_or_one (m i j) with h0 | h1'
    · simp [h0, h1, bitF] <;> rfl
    · exact absurd h1' h1

def codeOfMatNatF2 (X : BitMat) : Nat :=
  (if X 0 0 then 1 else 0) + (if X 0 1 then 2 else 0) +
    (if X 1 0 then 4 else 0) + (if X 1 1 then 8 else 0)

lemma codeOfMatNatF2_lt (X : BitMat) : codeOfMatNatF2 X < 16 := by
  unfold codeOfMatNatF2
  split_ifs <;> omega <;> rfl

def codeOfMatF2 (X : BitMat) : Fin 16 := ⟨codeOfMatNatF2 X, codeOfMatNatF2_lt X⟩

lemma matOfCode_codeOfMatF2 (X : BitMat) :
    matOfCode (codeOfMatF2 X).val = X := by
  change Zpd.FZPDM2.LieBoundary.matOfCode (codeOfMatF2 X).val = X
  cases h00 : X 0 0 <;> cases h01 : X 0 1 <;>
    cases h10 : X 1 0 <;> cases h11 : X 1 1 <;>
    funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [codeOfMatF2, codeOfMatNatF2, Zpd.FZPDM2.LieBoundary.matOfCode,
      h00, h01, h10, h11] <;> first | assumption | rfl

noncomputable def rawLM : Fin 4 → (M2 F2 →ₗ[F2] F2) :=
  ![Zpd.M2Paper.entryCoord F2 0 0, Zpd.M2Paper.entryCoord F2 0 1,
    Zpd.M2Paper.entryCoord F2 1 0, Zpd.M2Paper.entryCoord F2 1 1]

def rawDigit (q : Fin 256) (s : Fin 4) : Fin 4 :=
  ⟨(q.val / 4 ^ (3 - s.val)) % 4, Nat.mod_lt _ (by exact Nat.zero_lt_succ 3)⟩

noncomputable def rawMon (q : Fin 256) : WGen F2 4 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin 4) F2).compLinearMap
    (fun s => rawLM (rawDigit q s))

def rawMonBit (q : Fin 256) (z : Fin 4 → Nat) : Bool :=
  bitAt (z 0) (rawDigit q 0) && bitAt (z 1) (rawDigit q 1) &&
    bitAt (z 2) (rawDigit q 2) && bitAt (z 3) (rawDigit q 3)

lemma rawLM_matBits (r : Fin 4) (n : Nat) :
    rawLM r (matBits (F := F2) (matOfCode n)) = bitF (F := F2) (bitAt n r) := by
  fin_cases r <;> rfl

lemma rawMon_apply_coded (q : Fin 256) (z : Fin 4 → Nat) :
    rawMon q (fun s => matBits (F := F2) (matOfCode (z s))) =
      bitF (F := F2) (rawMonBit q z) := by
  rw [rawMon, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  rw [rawLM_matBits, rawLM_matBits, rawLM_matBits, rawLM_matBits]
  simp only [rawMonBit, bitF_mul] <;> rfl

noncomputable def rawForm : List (Fin 256) → WGen F2 4
  | [] => 0
  | q :: qs => rawMon q + rawForm qs

def rawFormBit (supp : List (Fin 256)) (z : Fin 4 → Nat) : Bool :=
  (supp.map fun q => rawMonBit q z).foldr Bool.xor false

lemma rawForm_apply_coded (supp : List (Fin 256)) (z : Fin 4 → Nat) :
    rawForm supp (fun s => matBits (F := F2) (matOfCode (z s))) =
      bitF (F := F2) (rawFormBit supp z) := by
  induction supp with
  | nil => rfl
  | cons q qs ih =>
      rw [rawForm, add_apply, rawMon_apply_coded, ih, bitF_add]
      rfl

def decodeCode (n : Nat) : M2 F2 := matBits (F := F2) (matOfCode n)

def codeUnit : Fin 4 → Nat := ![1, 2, 4, 8]

lemma decodeCode_codeUnit (s : Fin 4) : decodeCode (codeUnit s) = basisMat4 s := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

def codedM4 (c : Fin 24 → Bool) (a b d : Nat) : Matrix (Fin 4) (Fin 4) Bool :=
  fun r s => evalBit4 c (Z4 a b d (codeUnit s)) (row4 r) (col4 r)

lemma bitF_codedM4 (c : Fin 24 → Bool) (a b d : Nat) (r s : Fin 4) :
    bitF (F := F2) (codedM4 c a b d r s) =
      M4 (coeffOfBits4 (F := F2) c) (decodeCode a) (decodeCode b) (decodeCode d) r s := by
  have hvec : (fun t => matBits (F := F2)
      ((Z4 a b d (codeUnit s)) t)) =
      Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d) (basisMat4 s) := by
    funext t
    fin_cases t
    · rfl
    · rfl
    · rfl
    · exact decodeCode_codeUnit s
  have he := evalP4_coeffOfBits4 (F := F2) c (Z4 a b d (codeUnit s))
  rw [hvec] at he
  have he' := congrFun (congrFun he (row4 r)) (col4 r)
  rw [M4, coord4_eq_entry]
  exact he'.symm

def ellBits (supp : List (Fin 256)) (a b d : Nat) : Fin 4 → Bool :=
  fun s => rawFormBit supp ![a, b, d, codeUnit s]

lemma bitF_ellBits (supp : List (Fin 256)) (a b d : Nat) (s : Fin 4) :
    bitF (F := F2) (ellBits supp a b d s) =
      ellVec (rawForm supp) (decodeCode a) (decodeCode b) (decodeCode d) s := by
  have hvec : (fun t => matBits (F := F2)
      (matOfCode ((![a, b, d, codeUnit s] : Fin 4 → Nat) t))) =
      Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d) (basisMat4 s) := by
    funext t
    fin_cases t
    · change decodeCode a = decodeCode a
      rfl
    · change decodeCode b = decodeCode b
      rfl
    · change decodeCode d = decodeCode d
      rfl
    · change decodeCode (codeUnit s) = basisMat4 s
      exact decodeCode_codeUnit s
  rw [ellVec, ← hvec, ellBits]
  exact (rawForm_apply_coded supp ![a, b, d, codeUnit s]).symm

def rowCombB (u : Fin 4 → Bool) (M : Matrix (Fin 4) (Fin 4) Bool)
    (r : Fin 4) : Bool := xorFin 4 fun s => u s && M s r

lemma bitF_rowCombB (u : Fin 4 → Bool) (M : Matrix (Fin 4) (Fin 4) Bool)
    (r : Fin 4) :
    bitF (F := F2) (rowCombB u M r) =
      ∑ s : Fin 4, bitF (F := F2) (u s) * bitF (F := F2) (M s r) := by
  rw [rowCombB, bitF_xorFin]
  apply Finset.sum_congr rfl
  intro s _
  exact (bitF_mul (F := F2) _ _).symm

def col5 (col : Fin 4) : Fin 5 := ⟨col.val, Nat.lt_succ_of_lt col.isLt⟩

def scaleRowB (s : Bool) (A : Matrix (Fin 4) (Fin 5) Bool) (r : Fin 4) :
    Matrix (Fin 4) (Fin 5) Bool :=
  fun i j => if i = r then s && A i j else A i j

def addRowB (s : Bool) (A : Matrix (Fin 4) (Fin 5) Bool) (r target : Fin 4) :
    Matrix (Fin 4) (Fin 5) Bool :=
  fun i j => if i = target then Bool.xor (A i j) (s && A r j) else A i j

def pivotStepB (A : Matrix (Fin 4) (Fin 5) Bool) (col : Fin 4) :
    Matrix (Fin 4) (Fin 5) Bool :=
  let rows := (List.finRange 4).filter (fun r => col.val ≤ r.val && A r (col5 col))
  match rows.head? with
  | none => A
  | some p =>
      let A1 := if p = col then A else fun i j =>
        A (if i = col then p else if i = p then col else i) j
      let A2 := scaleRowB (A1 col (col5 col)) A1 col
      (List.finRange 4).foldl
        (fun B r => if r = col then B else addRowB (B r (col5 col)) B col r) A2

def augmentB (M : Matrix (Fin 4) (Fin 4) Bool) (ell : Fin 4 → Bool) :
    Matrix (Fin 4) (Fin 5) Bool :=
  fun i j => if h : j.val < 4 then M ⟨j.val, h⟩ i else ell i

def solveB (M : Matrix (Fin 4) (Fin 4) Bool) (ell : Fin 4 → Bool) : Fin 4 → Bool :=
  let A := pivotStepB (pivotStepB (pivotStepB (pivotStepB (augmentB M ell) 0) 1) 2) 3
  fun r => A r 4

def checkB (M : Matrix (Fin 4) (Fin 4) Bool) (ell : Fin 4 → Bool)
    (u : Fin 4 → Bool) : Bool :=
  allFin 4 fun r => decide (rowCombB u M r = ell r)

def factorCheck (c : Fin 24 → Bool) (supp : List (Fin 256)) : Bool :=
  allFin 16 fun a => allFin 16 fun b => allFin 16 fun d =>
    let M := codedM4 c a.val b.val d.val
    let ell := ellBits supp a.val b.val d.val
    checkB M ell (solveB M ell)

lemma factorCheck_spec {c : Fin 24 → Bool} {supp : List (Fin 256)}
    (h : factorCheck c supp = true) (a b d : Fin 16) (r : Fin 4) :
    rowCombB (solveB (codedM4 c a.val b.val d.val) (ellBits supp a.val b.val d.val))
      (codedM4 c a.val b.val d.val) r = ellBits supp a.val b.val d.val r := by
  exact of_decide_eq_true
    (allFin_spec (allFin_spec (allFin_spec (allFin_spec h a) b) d) r)

lemma zero_of_rowFactor (c : Fin 24 → Bool) (supp : List (Fin 256))
    (a b d0 : Nat) (d : M2 F2) (u : Fin 4 → Bool)
    (hf : eval4 (coeffOfBits4 (F := F2) c)
      (Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d0) d) = 0)
    (hfactor : ∀ r, rowCombB u (codedM4 c a b d0) r = ellBits supp a b d0 r) :
    rawForm supp (Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d0) d) = 0 := by
  let v : Fin 4 → F2 := fun s => coord4 d s
  have hd : d = ∑ s : Fin 4, v s • basisMat4 (R := F2) s := basis4_decomp d
  rw [hd, eval4_slot3_sum] at hf
  have hMv : ∀ r : Fin 4, ∑ s : Fin 4,
      M4 (coeffOfBits4 (F := F2) c) (decodeCode a) (decodeCode b) (decodeCode d0) r s * v s = 0 := by
    intro r
    have hr := congrArg (fun X : M2 F2 => coord4 X r) hf
    change (∑ s : Fin 4, v s * coord4 (eval4 (coeffOfBits4 (F := F2) c)
      (Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d0)
        (basisMat4 (R := F2) s))) r) = 0 at hr
    change (∑ s : Fin 4, M4 (coeffOfBits4 (F := F2) c)
      (decodeCode a) (decodeCode b) (decodeCode d0) r s * v s) = 0
    rw [← hr]
    apply Finset.sum_congr rfl
    intro s _
    exact mul_comm _ _
  have hfactor' : ∀ r : Fin 4,
      ellVec (rawForm supp) (decodeCode a) (decodeCode b) (decodeCode d0) r =
        ∑ s : Fin 4, bitF (F := F2) (u s) *
          M4 (coeffOfBits4 (F := F2) c) (decodeCode a) (decodeCode b) (decodeCode d0) s r := by
    intro r
    have h := hfactor r
    have h' := congrArg (bitF (F := F2)) h
    rw [bitF_rowCombB, bitF_ellBits] at h'
    simp only [bitF_codedM4] at h'
    exact h'.symm
  rw [phi_slot3_decomp]
  calc
    (∑ s : Fin 4, coord4 d s * rawForm supp
      (Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d0)
        (basisMat4 (R := F2) s))) =
        ∑ r : Fin 4, v r * ellVec (rawForm supp)
          (decodeCode a) (decodeCode b) (decodeCode d0) r := by
      apply Finset.sum_congr rfl
      intro r _
      rfl
    _ = ∑ r : Fin 4, v r * ∑ s : Fin 4, bitF (F := F2) (u s) *
          M4 (coeffOfBits4 (F := F2) c) (decodeCode a) (decodeCode b) (decodeCode d0) s r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hfactor' r]
    _ = ∑ s : Fin 4, bitF (F := F2) (u s) * ∑ r : Fin 4,
          M4 (coeffOfBits4 (F := F2) c) (decodeCode a) (decodeCode b) (decodeCode d0) s r * v r := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [hMv s, mul_zero]

lemma rawForm_zero_of_factorCheck {c : Fin 24 → Bool} {supp : List (Fin 256)}
    (hcheck : factorCheck c supp = true) (x : Fin 4 → M2 F2)
    (hx : eval4 (coeffOfBits4 (F := F2) c) x = 0) : rawForm supp x = 0 := by
  let X : Fin 4 → BitMat := fun s => bitsOfM2F2 (x s)
  let codes : Fin 4 → Fin 16 := fun s => codeOfMatF2 (X s)
  have hdecode (s : Fin 4) : decodeCode (codes s).val = x s := by
    change matBits (F := F2) (matOfCode (codes s).val) = x s
    rw [matOfCode_codeOfMatF2]
    exact matBits_bitsOfM2F2 (x s)
  let y : Fin 4 → M2 F2 := Zpd.M2Deg4.tr4
    (decodeCode (codes 0).val) (decodeCode (codes 1).val) (decodeCode (codes 2).val) (x 3)
  have hxy : y = x := by
    funext s
    fin_cases s
    · exact hdecode 0
    · exact hdecode 1
    · exact hdecode 2
    · rfl
  have hy : eval4 (coeffOfBits4 (F := F2) c) y = 0 := by
    rw [hxy]
    exact hx
  have hz := zero_of_rowFactor c supp (codes 0).val (codes 1).val (codes 2).val (x 3)
    (solveB (codedM4 c (codes 0).val (codes 1).val (codes 2).val)
      (ellBits supp (codes 0).val (codes 1).val (codes 2).val)) hy
    (factorCheck_spec hcheck (codes 0) (codes 1) (codes 2))
  change rawForm supp y = 0 at hz
  rw [hxy] at hz
  exact hz

def combBits (C : Fin 4 → Bool) (m : Fin 4 → BitMat) : BitMat :=
  fun i j => xorFin 4 fun k => C k && m k i j

lemma matBits_combBits (C : Fin 4 → Bool) (m : Fin 4 → BitMat) (i j : Fin 2) :
    bitF (F := F2) (combBits C m i j) =
      ∑ k : Fin 4, bitF (F := F2) (C k) * bitF (F := F2) (m k i j) := by
  rw [combBits, bitF_xorFin]
  apply Finset.sum_congr rfl
  intro k _
  exact (bitF_mul (F := F2) _ _).symm

structure NegData where
  coeff : Fin 24 → Bool
  supp : List (Fin 256)
  X : Fin 4 → Fin 4 → Nat
  Y : Fin 4 → Nat
  C : Fin 4 → Bool

def testCheck (d : NegData) : Bool :=
  (allFin 4 (fun i => Zpd.FZPDM2.LieBoundary.boolEq (rawFormBit d.supp (d.X i)) false) &&
    rawFormBit d.supp d.Y) &&
  Zpd.FZPDM2.LieBoundary.bitMatEq (evalBit4 d.coeff (fun s => matOfCode (d.Y s)))
    (combBits d.C (fun i => evalBit4 d.coeff (fun s => matOfCode (d.X i s))))

lemma eval4_relation (d : NegData)
    (hrel : evalBit4 d.coeff (fun s => matOfCode (d.Y s)) =
      combBits d.C (fun i => evalBit4 d.coeff (fun s => matOfCode (d.X i s)))) :
    eval4 (coeffOfBits4 (F := F2) d.coeff) (fun s => decodeCode (d.Y s)) =
      ∑ i : Fin 4, bitF (F := F2) (d.C i) •
        eval4 (coeffOfBits4 (F := F2) d.coeff) (fun s => decodeCode (d.X i s)) := by
  calc
    eval4 (coeffOfBits4 (F := F2) d.coeff) (fun s => decodeCode (d.Y s)) =
        matBits (F := F2) (evalBit4 d.coeff (fun s => matOfCode (d.Y s))) :=
      evalP4_coeffOfBits4 _ _
    _ = matBits (F := F2) (combBits d.C
        (fun i => evalBit4 d.coeff (fun s => matOfCode (d.X i s)))) :=
      congrArg _ hrel
    _ = ∑ i : Fin 4, bitF (F := F2) (d.C i) •
        eval4 (coeffOfBits4 (F := F2) d.coeff) (fun s => decodeCode (d.X i s)) := by
      apply Matrix.ext
      intro r s
      change bitF (F := F2) (combBits d.C
        (fun i => evalBit4 d.coeff (fun s => matOfCode (d.X i s))) r s) = _
      rw [matBits_combBits]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      have he := evalP4_coeffOfBits4 (F := F2) d.coeff (fun s => matOfCode (d.X k s))
      have he' := congrFun (congrFun he r) s
      exact congrArg (fun z => bitF (F := F2) (d.C k) * z) he'.symm

lemma not_isFZPD4_of_witness_relation (α : P4c F2) (φ : WGen F2 4)
    (X : Fin 4 → Fin 4 → M2 F2) (C : Fin 4 → F2) (Y : Fin 4 → M2 F2)
    (hzero : ∀ x, eval4 α x = 0 → φ x = 0)
    (hX : ∀ i, φ (X i) = 0)
    (hrel : eval4 α Y = ∑ i : Fin 4, C i • eval4 α (X i))
    (hY : φ Y = 1) : ¬ IsFZPD4 α := by
  intro hf
  obtain ⟨τ, hτ⟩ := hf φ hzero
  have hφY0 : φ Y = 0 := by
    calc
      φ Y = τ (eval4 α Y) := hτ Y
      _ = τ (∑ i : Fin 4, C i • eval4 α (X i)) := congrArg τ hrel
      _ = ∑ i : Fin 4, C i * τ (eval4 α (X i)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul]
      _ = ∑ i : Fin 4, C i * φ (X i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hτ (X i)]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hX i, mul_zero]
  rw [hY] at hφY0
  exact one_ne_zero hφY0

theorem not_isFZPD4_of_checks (d : NegData)
    (hfactor : factorCheck d.coeff d.supp = true) (htest : testCheck d = true) :
    ¬ IsFZPD4 (coeffOfBits4 (F := F2) d.coeff) := by
  have hparts := Zpd.FZPDM2.LieBoundary.bool_and_true htest
  have hleft := Zpd.FZPDM2.LieBoundary.bool_and_true hparts.1
  have hXbit (i : Fin 4) : rawFormBit d.supp (d.X i) = false :=
    Zpd.FZPDM2.LieBoundary.boolEq_true (allFin_spec hleft.1 i)
  have hYbit : rawFormBit d.supp d.Y = true := hleft.2
  have hrelbit := Zpd.FZPDM2.LieBoundary.bitMatEq_true hparts.2
  have hzero : ∀ x, eval4 (coeffOfBits4 (F := F2) d.coeff) x = 0 →
      rawForm d.supp x = 0 := rawForm_zero_of_factorCheck hfactor
  have hX : ∀ i, rawForm d.supp (fun s => decodeCode (d.X i s)) = 0 := by
    intro i
    change rawForm d.supp (fun s => matBits (F := F2) (matOfCode (d.X i s))) = 0
    rw [rawForm_apply_coded, hXbit i]
    rfl
  have hY : rawForm d.supp (fun s => decodeCode (d.Y s)) = 1 := by
    change rawForm d.supp (fun s => matBits (F := F2) (matOfCode (d.Y s))) = 1
    rw [rawForm_apply_coded, hYbit]
    rfl
  exact not_isFZPD4_of_witness_relation _ _ _ _ _ hzero hX
    (eval4_relation d hrelbit) hY

end Zpd.FZPDM2.F2NegCert
