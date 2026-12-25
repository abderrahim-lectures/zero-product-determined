import Research.Zpd.AffineRankN11S2PairCoverSemantics

/-!
# Slice certificates and six-bit vector codes

This module extracts the column, row, and joint witnesses from the finite
pair-cover tables, and proves that coding a vector in `F₂⁶` by six bits is
injective, bounded, and turns addition into bitwise XOR.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace N11
namespace S2PairCover

open N11PairCover

/-- A complete certificate for one nonzero functional on the three-dimensional
space spanned by `A₁₄`, `A₃₄`, and `A₄₅`. -/
structure SliceCert where
  coeff : Nat
  codes : List Nat
  colMasks : List Nat
  rowMasks : List Nat
  certs : List MatCert
  certs_codes : certs.map MatCert.code = codes
  data_ok : checkSliceData coeff certs = true
  masks_ok : checkMaskTables codes colMasks rowMasks = true
  col_ok : checkColMasks colMasks = true
  row_ok : checkRowMasks rowMasks = true
  joint_ok : checkJointMasks colMasks rowMasks = true

/-- The default rank certificate used only for out-of-range list lookups. -/
def defaultMatCert : MatCert := ⟨0, 0, 0, 0, 0, 0⟩

lemma getD_map_code (cs : List MatCert) (i : Nat) :
    (cs.map MatCert.code).getD i 0 = (cs.getD i defaultMatCert).code := by
  induction cs generalizing i with
  | nil => cases i <;> rfl
  | cons c cs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

lemma cert_code_at (s : SliceCert) {i : Nat} (hi : i < 9) :
    (s.certs.getD i defaultMatCert).code = s.codes.getD i 0 := by
  have h := congrArg (fun l : List Nat => l.getD i 0) s.certs_codes
  rw [getD_map_code] at h
  exact h

lemma cert_data_at (s : SliceCert) {i : Nat} (hi : i < 9) :
    phiAt s.coeff (s.codes.getD i 0) = true ∧
      certCheck (s.codes.getD i 0)
        (s.certs.getD i defaultMatCert).p (s.certs.getD i defaultMatCert).q
        (s.certs.getD i defaultMatCert).c1 (s.certs.getD i defaultMatCert).c2
        (s.certs.getD i defaultMatCert).coefs = true := by
  have hd := s.data_ok
  simp only [checkSliceData, Bool.and_eq_true_iff] at hd
  have hiok := List.all_eq_true.mp hd.2 i (List.mem_range.mpr hi)
  have hcode := cert_code_at s hi
  rw [← hcode]
  exact (Bool.and_eq_true_iff).mp hiok

lemma rank_two_at (s : SliceCert) {i : Nat} (hi : i < 9) :
    (matOfCode (s.codes.getD i 0)).rank = 2 := by
  exact rank_two_of_certCheck (cert_data_at s hi).2

lemma mask_col_at (s : SliceCert) {i u : Nat} (hi : i < 9) (hu : u < 64)
    (hbit : (s.colMasks.getD i 0).testBit u = true) :
    rowCombNZ (s.codes.getD i 0) u = true := by
  have hm := s.masks_ok
  simp only [checkMaskTables, Bool.and_eq_true_iff] at hm
  have hiok := List.all_eq_true.mp hm.2 i (List.mem_range.mpr hi)
  have hc := (Bool.and_eq_true_iff.mp hiok).1
  have huok := List.all_eq_true.mp hc u (List.mem_range.mpr hu)
  simp only [maskOkCol, hbit, Bool.not_true, Bool.false_or] at huok
  exact huok

lemma mask_row_at (s : SliceCert) {i v : Nat} (hi : i < 9) (hv : v < 64)
    (hbit : (s.rowMasks.getD i 0).testBit v = true) :
    mulVecNZ (s.codes.getD i 0) v = true := by
  have hm := s.masks_ok
  simp only [checkMaskTables, Bool.and_eq_true_iff] at hm
  have hiok := List.all_eq_true.mp hm.2 i (List.mem_range.mpr hi)
  have hr := (Bool.and_eq_true_iff.mp hiok).2
  have hvok := List.all_eq_true.mp hr v (List.mem_range.mpr hv)
  simp only [maskOkRow, hbit, Bool.not_true, Bool.false_or] at hvok
  exact hvok

lemma pred_range63_of_pos_lt64 {u : Nat} (hu0 : u ≠ 0) (hu : u < 64) :
    u - 1 ∈ List.range 63 ∧ u - 1 + 1 = u := by
  have hpos : 0 < u := Nat.pos_of_ne_zero hu0
  have hsub : u - 1 < u := Nat.sub_lt hpos (Nat.zero_lt_succ 0)
  have hle : u ≤ 63 := Nat.le_of_lt_succ hu
  exact ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le hsub hle), Nat.sub_add_cancel hpos⟩

/-- The column table produces a matrix on which all three nonzero vectors of a
given two-dimensional space have nonzero left product. -/
lemma exists_col_witness (s : SliceCert) {u v : Nat}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hne : u ≠ v) (hu : u < 64) (hv : v < 64) :
    ∃ i : Nat, i < 9 ∧
      rowCombNZ (s.codes.getD i 0) u = true ∧
      rowCombNZ (s.codes.getD i 0) v = true ∧
      rowCombNZ (s.codes.getD i 0) (u ^^^ v) = true := by
  obtain ⟨ha, hua⟩ := pred_range63_of_pos_lt64 hu0 hu
  obtain ⟨hb, hvb⟩ := pred_range63_of_pos_lt64 hv0 hv
  have hc := s.col_ok
  unfold checkColMasks at hc
  have hca := List.all_eq_true.mp hc (u - 1) ha
  have hcb := List.all_eq_true.mp hca (v - 1) hb
  have hbeq : (u == v) = false := beq_eq_false_iff_ne.mpr hne
  simp only [hua, hvb, hbeq, if_false] at hcb
  rcases List.any_eq_true.mp hcb with ⟨i, hi, hbits⟩
  have hi9 : i < 9 := List.mem_range.mp hi
  simp only [Bool.and_eq_true_iff] at hbits
  have hxor : u ^^^ v < 64 := Nat.xor_lt_two_pow (n := 6) hu hv
  exact ⟨i, hi9, mask_col_at s hi9 hu hbits.1.1,
    mask_col_at s hi9 hv hbits.1.2, mask_col_at s hi9 hxor hbits.2⟩

/-- The row table produces a matrix on which all three nonzero vectors of a
given two-dimensional space have nonzero right product. -/
lemma exists_row_witness (s : SliceCert) {u v : Nat}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hne : u ≠ v) (hu : u < 64) (hv : v < 64) :
    ∃ i : Nat, i < 9 ∧
      mulVecNZ (s.codes.getD i 0) u = true ∧
      mulVecNZ (s.codes.getD i 0) v = true ∧
      mulVecNZ (s.codes.getD i 0) (u ^^^ v) = true := by
  obtain ⟨ha, hua⟩ := pred_range63_of_pos_lt64 hu0 hu
  obtain ⟨hb, hvb⟩ := pred_range63_of_pos_lt64 hv0 hv
  have hr := s.row_ok
  unfold checkRowMasks at hr
  have hra := List.all_eq_true.mp hr (u - 1) ha
  have hrb := List.all_eq_true.mp hra (v - 1) hb
  have hbeq : (u == v) = false := beq_eq_false_iff_ne.mpr hne
  simp only [hua, hvb, hbeq, if_false] at hrb
  rcases List.any_eq_true.mp hrb with ⟨i, hi, hbits⟩
  have hi9 : i < 9 := List.mem_range.mp hi
  simp only [Bool.and_eq_true_iff] at hbits
  have hxor : u ^^^ v < 64 := Nat.xor_lt_two_pow (n := 6) hu hv
  exact ⟨i, hi9, mask_row_at s hi9 hu hbits.1.1,
    mask_row_at s hi9 hv hbits.1.2, mask_row_at s hi9 hxor hbits.2⟩

/-- The joint table produces a matrix with both prescribed products nonzero. -/
lemma exists_joint_witness (s : SliceCert) {u v : Nat}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : u < 64) (hv : v < 64) :
    ∃ i : Nat, i < 9 ∧
      rowCombNZ (s.codes.getD i 0) u = true ∧
      mulVecNZ (s.codes.getD i 0) v = true := by
  obtain ⟨ha, hua⟩ := pred_range63_of_pos_lt64 hu0 hu
  obtain ⟨hb, hvb⟩ := pred_range63_of_pos_lt64 hv0 hv
  have hj := s.joint_ok
  unfold checkJointMasks at hj
  have hja := List.all_eq_true.mp hj (u - 1) ha
  have hjb := List.all_eq_true.mp hja (v - 1) hb
  simp only [hua, hvb] at hjb
  rcases List.any_eq_true.mp hjb with ⟨i, hi, hbits⟩
  have hi9 : i < 9 := List.mem_range.mp hi
  simp only [Bool.and_eq_true_iff] at hbits
  exact ⟨i, hi9, mask_col_at s hi9 hu hbits.1, mask_row_at s hi9 hv hbits.2⟩

/-- The Boolean value of an element of `F₂`. -/
def bitF2 (a : F2) : Bool := if a = 1 then true else false

lemma boolF2_bitF2 (a : F2) : boolF2 (bitF2 a) = a := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Code a vector by its six bits, with the `i`-th bit of weight `2^i`. -/
def maskOfVec (u : Fin 6 → F2) : Nat :=
  (if bitF2 (u 0) then 1 else 0) |||
  (if bitF2 (u 1) then 2 else 0) |||
  (if bitF2 (u 2) then 4 else 0) |||
  (if bitF2 (u 3) then 8 else 0) |||
  (if bitF2 (u 4) then 16 else 0) |||
  (if bitF2 (u 5) then 32 else 0)

lemma vecOfMask_maskOfVec (u : Fin 6 → F2) :
    vecOfMask (maskOfVec u) = u := by
  funext j
  fin_cases j <;>
    simp only [vecOfMask, maskOfVec, Nat.testBit_or, testBit_ite,
      Bool.false_and, Bool.true_and, boolF2_bitF2] <;>
    norm_num [Nat.testBit] <;>
    exact boolF2_bitF2 _

lemma maskOfVec_lt64 (u : Fin 6 → F2) : maskOfVec u < 64 := by
  change maskOfVec u < 2 ^ 6
  have h0 : (if bitF2 (u 0) then 1 else 0) < 2 ^ 6 := by split <;> norm_num
  have h1 : (if bitF2 (u 1) then 2 else 0) < 2 ^ 6 := by split <;> norm_num
  have h2 : (if bitF2 (u 2) then 4 else 0) < 2 ^ 6 := by split <;> norm_num
  have h3 : (if bitF2 (u 3) then 8 else 0) < 2 ^ 6 := by split <;> norm_num
  have h4 : (if bitF2 (u 4) then 16 else 0) < 2 ^ 6 := by split <;> norm_num
  have h5 : (if bitF2 (u 5) then 32 else 0) < 2 ^ 6 := by split <;> norm_num
  unfold maskOfVec
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3) h4) h5

lemma vecOfMask_zero : vecOfMask 0 = 0 := by
  funext i
  simp only [vecOfMask, Nat.zero_testBit, boolF2, Bool.false_eq_true, ite_false,
    Pi.zero_apply]

lemma maskOfVec_ne_zero {u : Fin 6 → F2} (hu : u ≠ 0) : maskOfVec u ≠ 0 := by
  intro hm
  apply hu
  rw [← vecOfMask_maskOfVec u, hm, vecOfMask_zero]

lemma boolF2_injective : Function.Injective boolF2 := by
  intro a b h
  cases a <;> cases b
  · rfl
  · change (0 : F2) = 1 at h
    exact absurd h zero_ne_one
  · change (1 : F2) = 0 at h
    exact absurd h one_ne_zero_f2
  · rfl

lemma mask_eq_of_vecOfMask_eq {x y : Nat} (hx : x < 64) (hy : y < 64)
    (h : vecOfMask x = vecOfMask y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 6
  · exact boolF2_injective (congrFun h ⟨j, hj⟩)
  · have hj6 : 6 ≤ j := Nat.le_of_not_lt hj
    have hpow : 64 ≤ 2 ^ j := by
      have hp := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hj6
      norm_num at hp
      exact hp
    have hxj : x < 2 ^ j := Nat.lt_of_lt_of_le hx hpow
    have hyj : y < 2 ^ j := Nat.lt_of_lt_of_le hy hpow
    rw [Nat.testBit_lt_two_pow hxj, Nat.testBit_lt_two_pow hyj]

lemma vecOfMask_xor (x y : Nat) :
    vecOfMask (x ^^^ y) = vecOfMask x + vecOfMask y := by
  funext i
  simp only [vecOfMask, Nat.testBit_xor, boolF2_xor, Pi.add_apply]

lemma maskOfVec_add (u v : Fin 6 → F2) :
    maskOfVec (u + v) = maskOfVec u ^^^ maskOfVec v := by
  apply mask_eq_of_vecOfMask_eq (maskOfVec_lt64 (u + v))
    (Nat.xor_lt_two_pow (n := 6) (maskOfVec_lt64 u) (maskOfVec_lt64 v))
  rw [vecOfMask_xor, vecOfMask_maskOfVec, vecOfMask_maskOfVec, vecOfMask_maskOfVec]

end S2PairCover
end N11
end ZpdAffineRank
