import Research.Zpd.AffineRankN11CoverSemantic
import Mathlib.Data.Nat.Bitwise
import Research.Zpd.AffineRankN11MaskTree

/-! ## Section copied from AffineRankN11CoverBits.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- The mask with a single set bit at `j`. -/
def litBit (j : Nat) : Nat := (1 : Nat) <<< j

/-- Single-bit mask tests true at its own index. -/
theorem litBit_testBit_self (j : Nat) : (litBit j).testBit j = true := by
  unfold litBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_self

/-- Single-bit mask tests false away from its index. -/
theorem litBit_testBit_ne {j l : Nat} (h : l ≠ j) : (litBit j).testBit l = false := by
  unfold litBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_of_ne (fun hjl => h hjl.symm)

/-- Shifting a single-bit mask right drops its index by one. -/
theorem litBit_succ_div_two (k : Nat) : litBit (k + 1) >>> 1 = litBit k := by
  unfold litBit
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm 1 l]
  by_cases h : k = l
  · subst h
    rw [Nat.testBit_two_pow_self, Nat.testBit_two_pow_self]
  · have hne : k + 1 ≠ l + 1 := fun hh => h (Nat.succ.inj hh)
    rw [Nat.testBit_two_pow_of_ne hne, Nat.testBit_two_pow_of_ne h]

/-- XOR over bits of zero is false. -/
theorem xorBits_zero (n : Nat) : xorBits 0 n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change xor ((0 : Nat).testBit 0) (xorBits ((0 : Nat) >>> 1) n) = false
      rw [Nat.zero_testBit]
      have hsh : (0 : Nat) >>> 1 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
      rw [hsh, ih]
      rfl

/-- XOR of single-bit masks tests true at their index below the width. -/
theorem xorBits_litBit (j n : Nat) (hj : j < n) : xorBits (litBit j) n = true := by
  induction n generalizing j with
  | zero => exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
      change xor ((litBit j).testBit 0) (xorBits (litBit j >>> 1) n) = true
      by_cases hj0 : j = 0
      · subst j
        have hsh : litBit 0 >>> 1 = 0 := by
          unfold litBit
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          rfl
        rw [litBit_testBit_self, hsh, xorBits_zero]
        rfl
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        let k := j - 1
        have hkj : k + 1 = j := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
        have hk : k < n := by
          apply Nat.lt_of_succ_lt_succ
          change k + 1 < n + 1
          rw [hkj]
          exact hj
        have hbit : (litBit j).testBit 0 = false := by
          apply litBit_testBit_ne
          intro h0
          exact hj0 h0.symm
        have hsh : litBit j >>> 1 = litBit k := by
          rw [← hkj]
          exact litBit_succ_div_two k
        rw [hbit, hsh, ih k hk]
        rfl

/-- Boolean xor distributes over `bxor` in the required pairing. -/
theorem bool_xor_bxor (a b c d : Bool) :
    xor (xor a b) (bxor c d) = bxor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `xorBits` is additive with respect to bitwise XOR of the mask. -/
theorem xorBits_xor (a b : Nat) (n : Nat) :
    xorBits (a ^^^ b) n = bxor (xorBits a n) (xorBits b n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      change xor ((a ^^^ b).testBit 0) (xorBits ((a ^^^ b) >>> 1) n) =
        bxor (xor (a.testBit 0) (xorBits (a >>> 1) n))
          (xor (b.testBit 0) (xorBits (b >>> 1) n))
      rw [Nat.testBit_xor, Nat.shiftRight_xor_distrib, ih (a >>> 1) (b >>> 1)]
      exact bool_xor_bxor (a.testBit 0) (b.testBit 0)
        (xorBits (a >>> 1) n) (xorBits (b >>> 1) n)

/-- XOR of a single-bit mask intersected with a code equals the code bit. -/
theorem xorBits_litBit_and (j C : Nat) (hj : j < 31) :
    xorBits (litBit j &&& C) 31 = C.testBit j := by
  by_cases h : C.testBit j = true
  · have hand : litBit j &&& C = litBit j := by
      apply Nat.eq_of_testBit_eq
      intro l
      rw [Nat.testBit_and]
      by_cases hl : l = j
      · subst l
        rw [litBit_testBit_self, h]
        rfl
      · rw [litBit_testBit_ne hl]
        rfl
    rw [hand, xorBits_litBit j 31 hj, h]
  · have hf : C.testBit j = false := by
      cases hc : C.testBit j with
      | false => rfl
      | true => exact (h hc).elim
    have hand : litBit j &&& C = 0 := by
      apply Nat.eq_of_testBit_eq
      intro l
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hl : l = j
      · subst l
        rw [litBit_testBit_self, hf]
        rfl
      · rw [litBit_testBit_ne hl]
        rfl
    rw [hand, xorBits_zero, hf]

end CoverBridge

/-! ## Section copied from AffineRankN11CoverParity.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- Validity and corner-role check for an input literal code `p` of a parity gate. -/
def parInputOK (p cr : Nat) : Bool :=
  (Nat.ble 1 p && Nat.ble p 93 && Nat.beq ((p - 1) / 31) cr) ||
  (Nat.ble 95 p && Nat.ble p 155 && Nat.beq ((p - 95) % 2) 0 && Nat.beq cr 3) ||
  (Nat.ble 1067 p && Nat.ble p 4056 &&
    Nat.beq (((getChunk parRoleChunks (p - 1067)) % 1024) / 256) cr)

/-- The 31-bit mask of an input literal code `p` of a parity gate. -/
def parInputMask (p : Nat) : Nat :=
  if _ : 1 ≤ p ∧ p ≤ 93 then litBit ((p - 1) % 31)
  else if _ : 95 ≤ p ∧ p ≤ 155 ∧ (p - 95) % 2 = 0 then litBit ((p - 95) / 2)
  else if _ : 1067 ≤ p ∧ p ≤ 4056 then getChunk parMaskChunks (p - 1067)
  else 0

/-- Role accessors for parity gates. -/
def parRoleAt (idx : Nat) : Nat := getChunk parRoleChunks idx
def parK (idx : Nat) : Nat := parRoleAt idx / 1024
def parCr (idx : Nat) : Nat := (parRoleAt idx % 1024) / 256
def parIn1 (idx : Nat) : Nat := getChunk parIn1Chunks idx
def parIn2 (idx : Nat) : Nat := getChunk parIn2Chunks idx
def parMask (idx : Nat) : Nat := getChunk parMaskChunks idx

/-- Kernel-checkable local validation of one parity gate. -/
def parOK (idx : Nat) : Bool :=
  Nat.ble (parK idx) 159 && Nat.ble (parCr idx) 3 &&
    parInputOK (parIn1 idx) (parCr idx) && parInputOK (parIn2 idx) (parCr idx) &&
    Nat.beq (parInputMask (parIn1 idx) ^^^ parInputMask (parIn2 idx)) (parMask idx)

/-- Kernel check over all 2990 parity gates of the compact encoding. -/
theorem par_all_check :
    (List.range 2990).all parOK = true := rfl

theorem parOK_of_lt {idx : Nat} (h : idx < 2990) : parOK idx = true :=
  List.all_eq_true.mp par_all_check idx (List.mem_range.mpr h)

theorem parOK_parts {idx : Nat} (h : parOK idx = true) :
    parK idx ≤ 159 ∧ parCr idx ≤ 3 ∧
      parInputOK (parIn1 idx) (parCr idx) = true ∧
      parInputOK (parIn2 idx) (parCr idx) = true ∧
      (parInputMask (parIn1 idx) ^^^ parInputMask (parIn2 idx)) = parMask idx := by
  unfold parOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) (Nat.not_le.mpr h)

theorem nat_ble_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

/-- Value of an input literal code in the parity-gate valuation. -/
theorem valB_parInput {x y z w : Nat} {choice : Nat → Nat} {cr p : Nat}
    (hp : parInputOK p cr = true) :
    valB x y z w choice (p - 1) =
      xorBits (parInputMask p &&& cornerCode x y z w cr) 31 := by
  unfold parInputOK at hp
  rw [Bool.or_eq_true, Bool.or_eq_true] at hp
  rcases hp with (h12 | h3)
  · rcases h12 with h1 | h2
    · -- corner code variable in 1..93
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h1
      rcases h1 with ⟨⟨h1lo, h1hi⟩, hcr⟩
      have hpm : parInputMask p = litBit ((p - 1) % 31) := by
        unfold parInputMask
        rw [dif_pos ⟨h1lo, h1hi⟩]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel h1lo
      rw [hpm]
      simp only [valB, hp1, nat_ble_true_of_le h1hi, ite_true]
      rw [hcr]
      exact (xorBits_litBit_and ((p - 1) % 31) (cornerCode x y z w cr)
        (Nat.mod_lt _ (Nat.zero_lt_succ 30))).symm
    · -- w-coordinate literal in 95..155
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h2
      rcases h2 with ⟨⟨⟨hlo, hhi⟩, hmod⟩, hcr⟩
      let q := p - 95
      let j := q / 2
      have hqeq : 2 * j = q := by
        have hdm := Nat.div_add_mod q 2
        rw [hmod, Nat.add_zero] at hdm
        exact hdm
      have hp_eq : p = 95 + 2 * j := by
        have h := Nat.add_sub_of_le hlo
        calc
          p = 95 + q := h.symm
          _ = 95 + 2 * j := by rw [← hqeq]
      have hpminus : p - 1 = 94 + 2 * j := by
        rw [hp_eq]
        have h95 : 95 + 2 * j = (94 + 2 * j) + 1 := by
          rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
            Nat.add_comm 1 (2 * j), Nat.add_assoc]
        rw [h95, Nat.add_sub_cancel]
      have hpm94 : p - 94 = 1 + 2 * j := by
        rw [hp_eq]
        have h95 : 95 + 2 * j = (1 + 2 * j) + 94 := by
          rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
            Nat.add_comm 94 (1 + 2 * j)]
        rw [h95, Nat.add_sub_cancel]
      have hpm : parInputMask p = litBit ((p - 95) / 2) := by
        unfold parInputMask
        rw [dif_neg (fun hc => Nat.not_le.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 93)) hlo) hc.2)]
        rw [dif_pos ⟨hlo, hhi, hmod⟩]
      have hle1 : 1 ≤ p := Nat.le_trans (Nat.le_add_right 1 94) hlo
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hle1
      have h93 : Nat.ble p 93 = false :=
        nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 93)) hlo)
      have h155 : Nat.ble p 155 = true := nat_ble_true_of_le hhi
      have hmod2 : (p - 94) % 2 = 1 := by
        rw [hpm94]
        rw [Nat.add_mul_mod_self_left]
      have hbeq0 : ((p - 94) % 2 == 0) = false := by
        rw [hmod2]
        rfl
      have hdiv2 : (p - 94) / 2 = j := by
        rw [hpm94]
        rw [Nat.add_mul_div_left 1 j (Nat.zero_lt_succ 1)]
        rw [Nat.div_eq_of_lt (Nat.lt_succ_self 1), Nat.zero_add]
      have hq60 : q ≤ 60 := by
        exact Nat.sub_le_sub_right hhi 95
      have h2jle : 2 * j ≤ 2 * 30 := by
        rw [hqeq]
        exact hq60
      have hj31 : j < 31 := by
        apply Nat.lt_succ_iff.mpr
        exact Nat.le_of_mul_le_mul_left h2jle (Nat.zero_lt_succ 1)
      rw [hpm, hcr]
      simp only [valB, hp1, h93, h155, Bool.false_eq_true, ite_false, ite_true, hbeq0, hdiv2]
      exact (xorBits_litBit_and j (cornerCode x y z w 3) hj31).symm
  · -- parity auxiliary variable
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h3
      rcases h3 with ⟨⟨hlo, hhi⟩, hcr⟩
      have hpm : parInputMask p = getChunk parMaskChunks (p - 1067) := by
        unfold parInputMask
        rw [dif_neg (fun hc => Nat.not_le.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 93) (Nat.le_add_right 94 973)) hlo) hc.2)]
        rw [dif_neg (fun hc => Nat.not_le.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 155) (Nat.le_add_right 156 911)) hlo) hc.2.1)]
        rw [dif_pos ⟨hlo, hhi⟩]
      have hle1 : 1 ≤ p := Nat.le_trans (Nat.le_add_right 1 1066) hlo
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hle1
      have h93 : Nat.ble p 93 = false :=
        nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 93) (Nat.le_add_right 94 973)) hlo)
      have h155 : Nat.ble p 155 = false :=
        nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 155) (Nat.le_add_right 156 911)) hlo)
      have h795 : Nat.ble p 795 = false :=
        nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 795) (Nat.le_add_right 796 271)) hlo)
      have h1066 : Nat.ble p 1066 = false :=
        nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1066) hlo)
      rw [hpm]
      simp only [valB, hp1, h93, h155, h795, h1066, Bool.false_eq_true, ite_false, ite_true]
      rw [hcr]

end CoverBridge

/-! ## Section copied from AffineRankN11CoverVal.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- XOR over bits distributes over intersection with an exclusive union. -/
theorem xorBits_and_xor_and (m1 m2 C n : Nat) :
    xorBits ((m1 ^^^ m2) &&& C) n =
      bxor (xorBits (m1 &&& C) n) (xorBits (m2 &&& C) n) := by
  rw [Nat.and_xor_distrib_right, xorBits_xor]

/-- Bit of the fourth corner equals the iterated XOR of the first three. -/
theorem w_bit_eq_bxor (x y z w : Nat) (hw : w = x ^^^ y ^^^ z) (j : Nat) :
    w.testBit j = bxor (bxor (x.testBit j) (y.testBit j)) (z.testBit j) := by
  rw [hw, Nat.testBit_xor, Nat.testBit_xor]
  rw [bxor_eq_xor, bxor_eq_xor, Bool.xor_assoc]

/-- Value of a parity auxiliary variable in the compact valuation. -/
theorem valB_parVar (x y z w : Nat) (choice : Nat → Nat) (idx : Nat) :
    valB x y z w choice (1066 + idx) =
      xorBits (parMask idx &&& cornerCode x y z w (parCr idx)) 31 := by
  have hv : 1066 + idx + 1 = 1067 + idx := by
    rw [show (1067 : Nat) = 1066 + 1 from rfl, Nat.add_assoc, Nat.add_assoc,
      Nat.add_comm idx 1]
  have hge1067 : 1067 ≤ 1067 + idx := Nat.le_add_right 1067 idx
  have h93 : Nat.ble (1067 + idx) 93 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self 93) (Nat.le_add_right 94 973)) hge1067)
  have h155 : Nat.ble (1067 + idx) 155 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self 155) (Nat.le_add_right 156 911)) hge1067)
  have h795 : Nat.ble (1067 + idx) 795 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self 795) (Nat.le_add_right 796 271)) hge1067)
  have h1066 : Nat.ble (1067 + idx) 1066 = false :=
    nat_ble_false_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1066) hge1067)
  have hsub : 1067 + idx - 1067 = idx := Nat.add_sub_cancel_left 1067 idx
  simp only [valB, hv, h93, h155, h795, h1066, Bool.false_eq_true, ite_false,
    hsub, parMask, parRoleAt, parCr]

end CoverBridge

/-! ## Section copied from AffineRankN11CoverXor.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- Any clause accepted by `isXorClause` evaluates as an XOR relation. -/
theorem valB_xor_clause (x y z w : Nat) (choice : Nat → Nat)
    (hw : w = x ^^^ y ^^^ z)
    {a b d : Int} (hcl : isXorClause [a, b, d] = true) :
    valB x y z w choice (absI d - 1) =
      bxor (valB x y z w choice (absI a - 1))
        (valB x y z w choice (absI b - 1)) := by
  unfold isXorClause at hcl
  dsimp only at hcl
  let sg := (ineg a && ineg b && ineg d) || (ipos a && ipos b && ineg d) ||
    (ipos a && ineg b && ipos d) || (ineg a && ipos b && ipos d)
  by_cases hneg : (!sg) = true
  · rw [if_pos hneg] at hcl
    exact Bool.noConfusion hcl
  · rw [if_neg hneg] at hcl
    by_cases hcorner : (Nat.ble 94 (absI d) && Nat.ble (absI d) 155) = true
    · rw [if_pos hcorner] at hcl
      have hb := (Bool.and_eq_true _ _).mp hcorner
      have hlo : 94 ≤ absI d := Nat.ble_eq.mp hb.1
      have hhi : absI d ≤ 155 := Nat.ble_eq.mp hb.2
      let dd := absI d - 94
      let j := dd / 2
      have hdd_le : dd ≤ 61 := Nat.sub_le_sub_right hhi 94
      by_cases heven : (dd % 2 == 0) = true
      · rw [if_pos heven] at hcl
        have hboth := (Bool.and_eq_true _ _).mp hcl
        have ha : absI a = 1 + j := beq_iff_eq.mp hboth.1
        have hb' : absI b = 32 + j := beq_iff_eq.mp hboth.2
        have hmod : dd % 2 = 0 := beq_iff_eq.mp heven
        have hq : 2 * j = dd := by
          have hdm := Nat.div_add_mod dd 2
          rw [hmod, Nat.add_zero] at hdm
          exact hdm
        have hd_eq : absI d = 94 + 2 * j := by
          have h := Nat.add_sub_of_le hlo
          calc absI d = 94 + dd := h.symm
            _ = 94 + 2 * j := by rw [← hq]
        have hj31 : j < 31 := by
          apply Nat.lt_of_not_ge
          intro hge
          have h62 : 62 ≤ 2 * j := by
            have h := Nat.mul_le_mul_left 2 hge
            exact h
          have hle : 2 * j ≤ 61 := by
            rw [hq]
            exact hdd_le
          exact (Nat.not_le_of_gt (Nat.lt_succ_self 61)) (Nat.le_trans h62 hle)
        have hdvar : absI d - 1 = 93 + 2 * j := by
          rw [hd_eq]
          have h94 : 94 + 2 * j = (93 + 2 * j) + 1 := by
            rw [show (94 : Nat) = 93 + 1 from rfl, Nat.add_assoc,
              Nat.add_comm 1 (2 * j), Nat.add_assoc]
          rw [h94, Nat.add_sub_cancel]
        have havar : absI a - 1 = j := by
          rw [ha, Nat.add_comm 1 j, Nat.add_sub_cancel]
        have hbvar : absI b - 1 = 31 + j := by
          rw [hb']
          have h32 : 32 + j = (31 + j) + 1 := by
            rw [show (32 : Nat) = 31 + 1 from rfl, Nat.add_assoc,
              Nat.add_comm 1 j, Nat.add_assoc]
          rw [h32, Nat.add_sub_cancel]
        rw [hdvar, havar, hbvar, valB_sumAB_bit x y z w choice hj31,
          valB_x_bit x y z w choice hj31, valB_y_bit x y z w choice hj31]
      · rw [if_neg heven] at hcl
        have hboth := (Bool.and_eq_true _ _).mp hcl
        have ha : absI a = 94 + 2 * j := beq_iff_eq.mp hboth.1
        have hb' : absI b = 63 + j := beq_iff_eq.mp hboth.2
        have hmod0 : dd % 2 = 0 ∨ dd % 2 = 1 := Nat.mod_two_eq_zero_or_one dd
        have hmod : dd % 2 = 1 := by
          rcases hmod0 with h0 | h1
          · exfalso
            apply heven
            rw [h0]
            rfl
          · exact h1
        have hq : 2 * j + 1 = dd := by
          have hdm := Nat.div_add_mod dd 2
          rw [hmod] at hdm
          exact hdm
        have hd_eq : absI d = 95 + 2 * j := by
          have h := Nat.add_sub_of_le hlo
          calc absI d = 94 + dd := h.symm
            _ = 94 + (2 * j + 1) := by rw [← hq]
            _ = 95 + 2 * j := by
              rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
                Nat.add_comm (2 * j) 1]
        have hj31 : j < 31 := by
          have h2j : 2 * j ≤ 2 * 30 := by
            have hle : 2 * j + 1 ≤ 61 := by
              rw [hq]
              exact hdd_le
            have hle' : 2 * j ≤ 60 := Nat.le_of_succ_le_succ hle
            exact hle'
          exact Nat.lt_succ_iff.mpr
            (Nat.le_of_mul_le_mul_left h2j (Nat.zero_lt_succ 1))
        have hdvar : absI d - 1 = 94 + 2 * j := by
          rw [hd_eq]
          have h95 : 95 + 2 * j = (94 + 2 * j) + 1 := by
            rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
              Nat.add_comm 1 (2 * j), Nat.add_assoc]
          rw [h95, Nat.add_sub_cancel]
        have havar : absI a - 1 = 93 + 2 * j := by
          rw [ha]
          have h94 : 94 + 2 * j = (93 + 2 * j) + 1 := by
            rw [show (94 : Nat) = 93 + 1 from rfl, Nat.add_assoc,
              Nat.add_comm 1 (2 * j), Nat.add_assoc]
          rw [h94, Nat.add_sub_cancel]
        have hbvar : absI b - 1 = 62 + j := by
          rw [hb']
          have h63 : 63 + j = (62 + j) + 1 := by
            rw [show (63 : Nat) = 62 + 1 from rfl, Nat.add_assoc,
              Nat.add_comm 1 j, Nat.add_assoc]
          rw [h63, Nat.add_sub_cancel]
        rw [hdvar, havar, hbvar, valB_w_bit x y z w choice hj31,
          valB_sumAB_bit x y z w choice hj31, valB_z_bit x y z w choice hj31]
        exact w_bit_eq_bxor x y z w hw j
    · rw [if_neg hcorner] at hcl
      by_cases hpar : isParVar (absI d) = true
      · rw [if_pos hpar] at hcl
        have hparb := (Bool.and_eq_true _ _).mp hpar
        have hlo : 1067 ≤ absI d := Nat.ble_eq.mp hparb.1
        have hhi : absI d ≤ 4056 := Nat.ble_eq.mp hparb.2
        let idx := absI d - 1067
        have hboth := (Bool.and_eq_true _ _).mp hcl
        have ha : absI a = parIn1 idx := beq_iff_eq.mp hboth.1
        have hb' : absI b = parIn2 idx := beq_iff_eq.mp hboth.2
        have hidx : idx < 2990 := by
          have hle : idx ≤ 2989 := Nat.sub_le_sub_right hhi 1067
          exact Nat.lt_succ_iff.mpr hle
        have hok := parOK_parts (parOK_of_lt hidx)
        have hmask := hok.2.2.2.2
        have hok1 := hok.2.2.1
        have hok2 := hok.2.2.2.1
        have h1 := valB_parInput (x := x) (y := y) (z := z) (w := w)
          (choice := choice) (cr := parCr idx) (p := parIn1 idx) hok1
        have h2 := valB_parInput (x := x) (y := y) (z := z) (w := w)
          (choice := choice) (cr := parCr idx) (p := parIn2 idx) hok2
        have hd := valB_parVar x y z w choice idx
        have hzvar : absI d - 1 = 1066 + idx := by
          have h := Nat.add_sub_of_le hlo
          have hz : absI d = 1067 + idx := h.symm
          rw [hz]
          have h1067 : 1067 + idx = (1066 + idx) + 1 := by
            rw [show (1067 : Nat) = 1066 + 1 from rfl, Nat.add_assoc, Nat.add_assoc,
              Nat.add_comm idx 1]
          rw [h1067, Nat.add_sub_cancel]
        have havar : absI a - 1 = parIn1 idx - 1 := by rw [ha]
        have hbvar : absI b - 1 = parIn2 idx - 1 := by rw [hb']
        rw [hzvar, havar, hbvar, hd, h1, h2]
        rw [← hmask, xorBits_and_xor_and]
      · rw [if_neg hpar] at hcl
        exact Bool.noConfusion hcl

end CoverBridge

namespace CoverBridge

theorem eq_lp_of_ipos {l : Int} (h : ipos l = true) : l = lp (absI l - 1) := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => cases h
      | succ n => rfl
  | negSucc n => cases h

theorem eq_ln_of_ineg {l : Int} (h : ineg l = true) : l = ln (absI l - 1) := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => cases h
      | succ n => cases h
  | negSucc n => rfl

/-- The sign pattern tested by `isXorClause`. -/
def xorSignOk (a b d : Int) : Bool :=
  (ineg a && ineg b && ineg d) || (ipos a && ipos b && ineg d) ||
  (ipos a && ineg b && ipos d) || (ineg a && ipos b && ipos d)

theorem isXorClause_sign {a b d : Int}
    (h : isXorClause [a, b, d] = true) : xorSignOk a b d = true := by
  unfold isXorClause at h
  dsimp only at h
  let sg := (ineg a && ineg b && ineg d) || (ipos a && ipos b && ineg d) ||
    (ipos a && ineg b && ipos d) || (ineg a && ipos b && ipos d)
  by_cases hneg : (!sg) = true
  · rw [if_pos hneg] at h
    exact Bool.noConfusion h
  · have hs : sg = true := by
      cases hb : sg with
      | true => rfl
      | false =>
          exfalso
          apply hneg
          rw [hb]
          rfl
    exact hs

/-- Every XOR clause accepted by `isXorClause` is satisfied by `valB`. -/
theorem satB_xor_clause (x y z w : Nat) (choice : Nat → Nat)
    (hw : w = x ^^^ y ^^^ z) {a b d : Int}
    (hcl : isXorClause [a, b, d] = true) :
    satB (valB x y z w choice) [a, b, d] = true := by
  have hval := valB_xor_clause x y z w choice hw hcl
  have hsg := isXorClause_sign hcl
  unfold xorSignOk at hsg
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hsg
  rcases hsg with (h123 | h4)
  · rcases h123 with (h12 | h3)
    · rcases h12 with (h1 | h2)
      · -- (-a,-b,-d)
        rw [Bool.and_eq_true, Bool.and_eq_true] at h1
        rcases h1 with ⟨⟨ha, hb⟩, hd⟩
        rw [eq_ln_of_ineg ha, eq_ln_of_ineg hb, eq_ln_of_ineg hd]
        exact satB_xor_nnn (valB x y z w choice) (absI a - 1)
          (absI b - 1) (absI d - 1) hval
      · -- (a,b,-d)
        rw [Bool.and_eq_true, Bool.and_eq_true] at h2
        rcases h2 with ⟨⟨ha, hb⟩, hd⟩
        rw [eq_lp_of_ipos ha, eq_lp_of_ipos hb, eq_ln_of_ineg hd]
        exact satB_xor_ppn (valB x y z w choice) (absI a - 1)
          (absI b - 1) (absI d - 1) hval
    · -- (a,-b,d)
      rw [Bool.and_eq_true, Bool.and_eq_true] at h3
      rcases h3 with ⟨⟨ha, hb⟩, hd⟩
      rw [eq_lp_of_ipos ha, eq_ln_of_ineg hb, eq_lp_of_ipos hd]
      exact satB_xor_pnp (valB x y z w choice) (absI a - 1)
        (absI b - 1) (absI d - 1) hval
  · -- (-a,b,d)
    rw [Bool.and_eq_true, Bool.and_eq_true] at h4
    rcases h4 with ⟨⟨ha, hb⟩, hd⟩
    rw [eq_ln_of_ineg ha, eq_lp_of_ipos hb, eq_lp_of_ipos hd]
    exact satB_xor_npp (valB x y z w choice) (absI a - 1)
      (absI b - 1) (absI d - 1) hval

end CoverBridge

/-! ## Section copied from AffineRankN11CoverKill.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- Extracting the choice condition from `Good`. -/
theorem Good.choice_spec {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) {k : Nat} (hk : k < 160) :
    choice k < 4 ∧
      ∀ m ∈ lvAt k, xorBits (m &&& cornerCode x y z w (choice k)) 31 = false := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hchoice⟩
  exact hchoice k hk

/-- A single-bit parity evaluation tests the corresponding corner bit. -/
theorem xorBits_litBit_and_false_iff {bit C : Nat} (hbit : bit < 31) :
    xorBits (litBit bit &&& C) 31 = false ↔ C.testBit bit = false := by
  rw [xorBits_litBit_and bit C hbit]

/-- Moving a subtraction by one past an addition. -/
theorem add_sub_one_comm {a q : Nat} (ha : 1 ≤ a) : a + q - 1 = (a - 1) + q := by
  rw [Nat.add_comm a q, Nat.add_sub_assoc ha, Nat.add_comm q (a - 1)]

/-- Value of a corner-bit literal selected by `cornerDec`. -/
theorem valB_cornerDec (x y zc w : Nat) (choice : Nat → Nat) {zd cr bit : Nat}
    (hcd : cornerDec zd = some (cr, bit)) :
    valB x y zc w choice (zd - 1) = (cornerCode x y zc w cr).testBit bit := by
  unfold cornerDec at hcd
  by_cases h1 : (Nat.ble 1 zd && Nat.ble zd 31) = true
  · rw [if_pos h1] at hcd
    have hz := (Bool.and_eq_true _ _).mp h1
    have hlo : 1 ≤ zd := Nat.ble_eq.mp hz.1
    have hhi : zd ≤ 31 := Nat.ble_eq.mp hz.2
    simp only [Option.some.injEq, Prod.mk.injEq] at hcd
    rcases hcd with ⟨rfl, rfl⟩
    have hbit : zd - 1 < 31 :=
      Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hhi 1) (Nat.lt_succ_self 30)
    rw [valB_x_bit x y zc w choice hbit,
      show cornerCode x y zc w 0 = x from rfl]
  · rw [if_neg h1] at hcd
    by_cases h2 : (Nat.ble 32 zd && Nat.ble zd 62) = true
    · rw [if_pos h2] at hcd
      have hz := (Bool.and_eq_true _ _).mp h2
      have hlo : 32 ≤ zd := Nat.ble_eq.mp hz.1
      have hhi : zd ≤ 62 := Nat.ble_eq.mp hz.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hcd
      rcases hcd with ⟨rfl, rfl⟩
      have hbit : zd - 32 < 31 :=
        Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right hhi 32)
      have hzvar : zd - 1 = 31 + (zd - 32) := by
        have hz32 : zd = 32 + (zd - 32) := (Nat.add_sub_of_le hlo).symm
        calc zd - 1 = (32 + (zd - 32)) - 1 := congrArg (fun t => t - 1) hz32
          _ = 31 + (zd - 32) := by
            rw [add_sub_one_comm (a := 32) (q := zd - 32) (Nat.le_add_right 1 31)]
      rw [hzvar, valB_y_bit x y zc w choice hbit,
        show cornerCode x y zc w 1 = y from rfl]
    · rw [if_neg h2] at hcd
      by_cases h3 : (Nat.ble 63 zd && Nat.ble zd 93) = true
      · rw [if_pos h3] at hcd
        have hz := (Bool.and_eq_true _ _).mp h3
        have hlo : 63 ≤ zd := Nat.ble_eq.mp hz.1
        have hhi : zd ≤ 93 := Nat.ble_eq.mp hz.2
        simp only [Option.some.injEq, Prod.mk.injEq] at hcd
        rcases hcd with ⟨rfl, rfl⟩
        have hbit : zd - 63 < 31 :=
          Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right hhi 63)
        have hzvar : zd - 1 = 62 + (zd - 63) := by
          have hz63 : zd = 63 + (zd - 63) := (Nat.add_sub_of_le hlo).symm
          calc zd - 1 = (63 + (zd - 63)) - 1 := congrArg (fun t => t - 1) hz63
            _ = 62 + (zd - 63) := by
              rw [add_sub_one_comm (a := 63) (q := zd - 63) (Nat.le_add_right 1 62)]
        rw [hzvar, valB_z_bit x y zc w choice hbit,
          show cornerCode x y zc w 2 = zc from rfl]
      · rw [if_neg h3] at hcd
        by_cases h4 : (Nat.ble 95 zd && Nat.ble zd 155 && ((zd - 95) % 2 == 0)) = true
        · rw [if_pos h4] at hcd
          have hza := (Bool.and_eq_true _ _).mp h4
          have hz := (Bool.and_eq_true _ _).mp hza.1
          have hlo : 95 ≤ zd := Nat.ble_eq.mp hz.1
          have hhi : zd ≤ 155 := Nat.ble_eq.mp hz.2
          have hmod : (zd - 95) % 2 = 0 := beq_iff_eq.mp hza.2
          simp only [Option.some.injEq, Prod.mk.injEq] at hcd
          rcases hcd with ⟨rfl, rfl⟩
          let q := zd - 95
          let j := q / 2
          have hq : 2 * j = q := by
            have hdm := Nat.div_add_mod q 2
            rw [hmod, Nat.add_zero] at hdm
            exact hdm
          have hz_eq : zd = 95 + 2 * j := by
            have h := Nat.add_sub_of_le hlo
            calc zd = 95 + q := h.symm
              _ = 95 + 2 * j := by rw [← hq]
          have hj31 : j < 31 := by
            have hq60 : q ≤ 60 := Nat.sub_le_sub_right hhi 95
            have h2j : 2 * j ≤ 2 * 30 := by
              rw [hq]
              exact hq60
            exact Nat.lt_succ_iff.mpr
              (Nat.le_of_mul_le_mul_left h2j (Nat.zero_lt_succ 1))
          have hzvar : zd - 1 = 94 + 2 * j := by
            rw [hz_eq]
            have h95 : 95 + 2 * j = (94 + 2 * j) + 1 := by
              rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
                Nat.add_comm 1 (2 * j), Nat.add_assoc]
            rw [h95, Nat.add_sub_cancel]
          rw [hzvar, valB_w_bit x y zc w choice hj31,
            show cornerCode x y zc w 3 = w from rfl]
        · rw [if_neg h4] at hcd
          cases hcd

/-- Every index returned by `cornerDec` is a bit below 31. -/
theorem cornerDec_bit_lt {z cr bit : Nat}
    (hcd : cornerDec z = some (cr, bit)) : bit < 31 := by
  unfold cornerDec at hcd
  by_cases h1 : (Nat.ble 1 z && Nat.ble z 31) = true
  · rw [if_pos h1] at hcd
    have hz := (Bool.and_eq_true _ _).mp h1
    have hhi : z ≤ 31 := Nat.ble_eq.mp hz.2
    simp only [Option.some.injEq, Prod.mk.injEq] at hcd
    rcases hcd with ⟨_, rfl⟩
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hhi 1) (Nat.lt_succ_self 30)
  · rw [if_neg h1] at hcd
    by_cases h2 : (Nat.ble 32 z && Nat.ble z 62) = true
    · rw [if_pos h2] at hcd
      have hz := (Bool.and_eq_true _ _).mp h2
      have hhi : z ≤ 62 := Nat.ble_eq.mp hz.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hcd
      rcases hcd with ⟨_, rfl⟩
      exact Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right hhi 32)
    · rw [if_neg h2] at hcd
      by_cases h3 : (Nat.ble 63 z && Nat.ble z 93) = true
      · rw [if_pos h3] at hcd
        have hz := (Bool.and_eq_true _ _).mp h3
        have hhi : z ≤ 93 := Nat.ble_eq.mp hz.2
        simp only [Option.some.injEq, Prod.mk.injEq] at hcd
        rcases hcd with ⟨_, rfl⟩
        exact Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right hhi 63)
      · rw [if_neg h3] at hcd
        by_cases h4 : (Nat.ble 95 z && Nat.ble z 155 && ((z - 95) % 2 == 0)) = true
        · rw [if_pos h4] at hcd
          have hza := (Bool.and_eq_true _ _).mp h4
          have hz := (Bool.and_eq_true _ _).mp hza.1
          have hhi : z ≤ 155 := Nat.ble_eq.mp hz.2
          have hmod : (z - 95) % 2 = 0 := beq_iff_eq.mp hza.2
          simp only [Option.some.injEq, Prod.mk.injEq] at hcd
          rcases hcd with ⟨_, rfl⟩
          let q := z - 95
          let j := q / 2
          have hq : 2 * j = q := by
            have hdm := Nat.div_add_mod q 2
            rw [hmod, Nat.add_zero] at hdm
            exact hdm
          have hq60 : q ≤ 60 := Nat.sub_le_sub_right hhi 95
          have h2j : 2 * j ≤ 2 * 30 := by
            rw [hq]
            exact hq60
          exact Nat.lt_succ_iff.mpr
            (Nat.le_of_mul_le_mul_left h2j (Nat.zero_lt_succ 1))
        · rw [if_neg h4] at hcd
          cases hcd

/-- Parameters of a selector variable: position and corner. -/
theorem kill_params {sa : Nat} (hlo : 156 ≤ sa) (hhi : sa ≤ 795) :
    let k := (sa - 156) / 4
    let cr := (sa - 156) % 4
    sa = 156 + 4 * k + cr ∧ k < 160 ∧ cr < 4 := by
  intro k cr
  let d := sa - 156
  have hd : 156 + d = sa := Nat.add_sub_of_le hlo
  have hdm : 4 * k + cr = d := Nat.div_add_mod d 4
  have hsa : sa = 156 + (4 * k + cr) := by
    calc sa = 156 + d := hd.symm
      _ = 156 + (4 * k + cr) := by rw [← hdm]
  have hcr : cr < 4 := Nat.mod_lt d (Nat.zero_lt_succ 3)
  have hdk : d ≤ 639 := by
    have := Nat.sub_le_sub_right hhi 156
    simpa only [show (795 : Nat) - 156 = 639 from rfl] using this
  have h4k : 4 * k ≤ d := by
    rw [← hdm]
    exact Nat.le_add_right (4 * k) cr
  have hk : k < 160 := by
    apply Nat.lt_of_not_ge
    intro hge
    have h640 : 640 ≤ 4 * k := Nat.mul_le_mul_left 4 hge
    have h639 : 4 * k ≤ 639 := Nat.le_trans h4k hdk
    exact (Nat.not_le_of_gt (Nat.lt_succ_self 639)) (Nat.le_trans h640 h639)
  refine ⟨?_, hk, hcr⟩
  rw [hsa, Nat.add_assoc]

/-- Membership in a list from a true `any` test of equality. -/
theorem exists_mem_of_any_beq {l : List Nat} {v : Nat}
    (h : l.any (fun m => m == v) = true) : ∃ m ∈ l, m = v := by
  rw [List.any_eq_true] at h
  rcases h with ⟨m, hm, hb⟩
  exact ⟨m, hm, beq_iff_eq.mp hb⟩

/-- The left literal of a two-literal negative clause is true. -/
theorem satB_two_ln_of_left {v : Nat → Bool} {n m : Nat}
    (h : v n = false) : satB v [ln n, ln m] = true := by
  simp only [satB, litB, ln, h, Bool.not_false, Bool.true_or]

/-- The right literal of a two-literal negative clause is true. -/
theorem satB_two_ln_of_right {v : Nat → Bool} {n m : Nat}
    (h : v m = false) : satB v [ln n, ln m] = true := by
  simp only [satB, litB, ln, h, Bool.not_false, Bool.true_or, Bool.or_true]

/-- Every kill clause accepted by `isKillClause` is satisfied by `valB`. -/
theorem satB_kill_clause (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {a b : Int}
    (hcl : isKillClause [a, b] = true) :
    satB (valB x y z w choice) [a, b] = true := by
  unfold isKillClause at hcl
  dsimp only at hcl
  have hb1 := (Bool.and_eq_true _ _).mp hcl
  have hb2 := (Bool.and_eq_true _ _).mp hb1.1
  have hb3 := (Bool.and_eq_true _ _).mp hb2.1
  have hb4 := (Bool.and_eq_true _ _).mp hb3.1
  have ha_neg : ineg a = true := hb4.1
  have hb_neg : ineg b = true := hb4.2
  have hsa_lo : 156 ≤ absI a := Nat.ble_eq.mp hb3.2
  have hsa_hi : absI a ≤ 795 := Nat.ble_eq.mp hb2.2
  have hE : (match cornerDec (absI b) with
      | some cd => cd.fst == (absI a - 156) % 4 &&
          (lvAt ((absI a - 156) / 4)).any (fun m => m == 1 <<< cd.snd)
      | none =>
        isParVar (absI b) &&
          (getChunk parRoleChunks (absI b - 1067) / 1024 == (absI a - 156) / 4 &&
                getChunk parRoleChunks (absI b - 1067) % 1024 / 256 == (absI a - 156) % 4 &&
              getChunk parMaskChunks (absI b - 1067) == getChunk parFullChunks (absI b - 1067) &&
            (lvAt ((absI a - 156) / 4)).any (fun m =>
              m == getChunk parFullChunks (absI b - 1067)))) = true := hb1.2
  let k := (absI a - 156) / 4
  let cr := (absI a - 156) % 4
  obtain ⟨hs_eq, hk160, hcr4⟩ := kill_params hsa_lo hsa_hi
  have hs_eq' : absI a = 156 + (4 * k + cr) := by
    dsimp only [k, cr]
    rw [← Nat.add_assoc]
    exact hs_eq
  have hsa_var : absI a - 1 = 155 + 4 * k + cr := by
    have h1 : absI a = (155 + 4 * k + cr) + 1 := by
      calc absI a = 156 + (4 * k + cr) := hs_eq'
        _ = (155 + 4 * k + cr) + 1 := by
          rw [show (156 : Nat) = 155 + 1 from rfl]
          ac_rfl
    rw [h1, Nat.add_sub_cancel]
  have hsval : valB x y z w choice (absI a - 1) = (choice k == cr) := by
    rw [hsa_var]
    exact valB_sel x y z w choice hk160 hcr4
  rw [eq_ln_of_ineg ha_neg, eq_ln_of_ineg hb_neg]
  by_cases hsel : (choice k == cr) = true
  · have hselcr : choice k = cr := beq_iff_eq.mp hsel
    have hsec : valB x y z w choice (absI b - 1) = false := by
      cases hcd : cornerDec (absI b) with
      | some cd =>
          rw [hcd] at hE
          have hEd := (Bool.and_eq_true _ _).mp hE
          have hcpair : cd.1 = cr := beq_iff_eq.mp hEd.1
          have hany : (lvAt ((absI a - 156) / 4)).any
              (fun m => m == (1 <<< cd.2)) = true := hEd.2
          obtain ⟨m, hm, hmv⟩ := exists_mem_of_any_beq hany
          have hmask : m = 1 <<< cd.2 := hmv
          have hgoodm := (Good.choice_spec hG hk160).2 m hm
          rw [hselcr] at hgoodm
          have hgood' : xorBits ((1 <<< cd.2) &&& cornerCode x y z w cr) 31 = false := by
            rw [← hmask]
            exact hgoodm
          have hbitlt := cornerDec_bit_lt hcd
          have hbitfalse : (cornerCode x y z w cr).testBit cd.2 = false := by
            rw [← xorBits_litBit_and_false_iff (bit := cd.2) (C := cornerCode x y z w cr) hbitlt]
            exact hgood'
          have hval := valB_cornerDec x y z w choice hcd
          rw [hval, hcpair]
          exact hbitfalse
      | none =>
          rw [hcd] at hE
          have hE1 := (Bool.and_eq_true _ _).mp hE
          have hpar := (Bool.and_eq_true _ _).mp hE1.1
          have hlo : 1067 ≤ absI b := Nat.ble_eq.mp hpar.1
          have hhi : absI b ≤ 4056 := Nat.ble_eq.mp hpar.2
          have hE2 := (Bool.and_eq_true _ _).mp hE1.2
          have hE3 := (Bool.and_eq_true _ _).mp hE2.1
          have hE4 := (Bool.and_eq_true _ _).mp hE3.1
          have hk2 : getChunk parRoleChunks (absI b - 1067) / 1024 =
              (absI a - 156) / 4 := beq_iff_eq.mp hE4.1
          have hc2 : getChunk parRoleChunks (absI b - 1067) % 1024 / 256 =
              (absI a - 156) % 4 := beq_iff_eq.mp hE4.2
          have hmaskeq : getChunk parMaskChunks (absI b - 1067) =
              getChunk parFullChunks (absI b - 1067) := beq_iff_eq.mp hE3.2
          have hany : (lvAt ((absI a - 156) / 4)).any
              (fun m => m == getChunk parFullChunks (absI b - 1067)) = true := hE2.2
          obtain ⟨m, hm, hmv⟩ := exists_mem_of_any_beq hany
          have hgoodm := (Good.choice_spec hG hk160).2 m hm
          rw [hselcr] at hgoodm
          let zb := absI b
          let idx := zb - 1067
          have hz_eq : zb = 1067 + idx := (Nat.add_sub_of_le hlo).symm
          have hzvar : zb - 1 = 1066 + idx := by
            rw [hz_eq]
            have h1067 : 1067 + idx = (1066 + idx) + 1 := by
              rw [show (1067 : Nat) = 1066 + 1 from rfl, Nat.add_assoc,
                Nat.add_assoc, Nat.add_comm idx 1]
            rw [h1067, Nat.add_sub_cancel]
          have hparval := valB_parVar x y z w choice idx
          have hparcr : parCr idx = cr := by
            unfold parCr parRoleAt
            rw [hc2]
          have hparmask : parMask idx = m := by
            unfold parMask
            rw [hmaskeq]
            exact hmv.symm
          rw [hzvar, hparval, hparmask, hparcr]
          exact hgoodm
    exact satB_two_ln_of_right (n := absI a - 1) (m := absI b - 1) hsec
  · have hselfalse : (choice k == cr) = false := by
      cases hb : (choice k == cr)
      · rfl
      · exact (hsel hb).elim
    have hfirst : valB x y z w choice (absI a - 1) = false := by
      rw [hsval, hselfalse]
    exact satB_two_ln_of_left (n := absI a - 1) (m := absI b - 1) hfirst

end CoverBridge

/-! ## Section copied from AffineRankN11CoverCmpAux.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- First compared corner for a component (`0 = x/y`, `1 = y/z`, `2 = z/w`). -/
def cmpU (x y z w comp : Nat) : Nat :=
  if comp == 0 then x else if comp == 1 then y else z

/-- Second compared corner for a component. -/
def cmpV (x y z w comp : Nat) : Nat :=
  if comp == 0 then y else if comp == 1 then z else w

/-- Semantic value of a comparison auxiliary from its kind and bit index. -/
def cmpVal (u vv kind bit : Nat) : Bool :=
  match kind with
  | 0 => true
  | 1 => (u.testBit bit == vv.testBit bit)
  | 2 => (u >>> (bit + 1) == vv >>> (bit + 1)) && !u.testBit bit && vv.testBit bit
  | 3 => u >>> bit == vv >>> bit
  | _ => Nat.blt u vv

/-- Value of a comparison variable in the compact valuation. -/
theorem valB_cmpVar (x y z w : Nat) (choice : Nat → Nat) {v : Nat}
    (hlo : 796 ≤ v) (hhi : v ≤ 1066) :
    valB x y z w choice (v - 1) =
      let code := getChunk cmpChunks (v - 796)
      let comp := code / 160
      let r := code % 160
      let kind := r / 32
      let bit := r % 32
      cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit := by
  have hv : v - 1 + 1 = v := Nat.sub_add_cancel (Nat.le_trans (show 1 ≤ 796 from Nat.le_add_right 1 795) hlo)
  have h93 : Nat.ble v 93 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 93) (Nat.le_add_right 94 702)) hlo)
  have h155 : Nat.ble v 155 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 155) (Nat.le_add_right 156 640)) hlo)
  have h795 : Nat.ble v 795 = false :=
    nat_ble_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 795) hlo)
  have h1066 : Nat.ble v 1066 = true := nat_ble_true_of_le hhi
  simp only [valB, hv, h93, h155, h795, h1066, Bool.false_eq_true, ite_false, ite_true,
    cmpVal, cmpU, cmpV]
  rfl

end CoverBridge


set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- Equal shifted values imply equality of bit `k`. -/
theorem testBit_eq_of_shift_eq {u vv k : Nat} (h : u >>> k = vv >>> k) :
    u.testBit k = vv.testBit k := by
  have hc := congrArg (fun n : Nat => n.testBit 0) h
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hc
  exact hc

/-- Equal shifted values at `k` imply equality at `k+1`. -/
theorem shift_succ_of_shift_eq {u vv k : Nat} (h : u >>> k = vv >>> k) :
    u >>> (k + 1) = vv >>> (k + 1) := by
  rw [Nat.shiftRight_add u k 1, Nat.shiftRight_add vv k 1, h]

/-- Equal upper prefix and equal bit `k` give equal shifted values at `k`. -/
theorem shift_eq_of_shift_succ_and_bit {u vv k : Nat}
    (hp : u >>> (k + 1) = vv >>> (k + 1))
    (he : u.testBit k = vv.testBit k) : u >>> k = vv >>> k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  cases j with
  | zero => simpa using he
  | succ j =>
      have h := congrArg (fun n : Nat => n.testBit j) hp
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight] at h
      have h1 : k + (j + 1) = (k + 1) + j := by ac_rfl
      rw [h1]
      exact h

/-- A first differing bit with `u_k = 0` and `vv_k = 1` implies `u < vv`. -/
theorem lt_of_prefix_bits {u vv k : Nat}
    (hp : u >>> (k + 1) = vv >>> (k + 1))
    (hu : u.testBit k = false) (hv : vv.testBit k = true) : u < vv := by
  apply Nat.lt_of_testBit k hu hv
  intro j hj
  have h := congrArg (fun n : Nat => n.testBit (j - (k + 1))) hp
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight] at h
  have hsub : k + 1 + (j - (k + 1)) = j :=
    Nat.add_sub_of_le (Nat.succ_le_of_lt hj)
  rw [hsub] at h
  exact h

/-- A strictly smaller pair of bounded numbers has a highest differing bit. -/
theorem exists_diff_bit_of_lt {u vv : Nat} (h : u < vv)
    (hu : u < 2 ^ 31) (hv : vv < 2 ^ 31) :
    ∃ k, k < 31 ∧ u.testBit k = false ∧ vv.testBit k = true ∧
      (∀ j, k < j → u.testBit j = vv.testBit j) ∧
      (u >>> (k + 1) = vv >>> (k + 1)) := by
  let d := u ^^^ vv
  have hd : d ≠ 0 := by
    intro h0
    apply Nat.ne_of_lt h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n : Nat => n.testBit i) h0
    change (u ^^^ vv).testBit i = (0 : Nat).testBit i at hi
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases a : u.testBit i <;> cases b : vv.testBit i
    · rfl
    · exfalso
      rw [a, b] at hi
      cases hi
    · exfalso
      rw [a, b] at hi
      cases hi
    · rfl
  let k := d.log2
  have hlog : 2 ^ k ≤ d ∧ d < 2 ^ (k + 1) := (Nat.log2_eq_iff hd).mp rfl
  have hd31 : d < 2 ^ 31 := Nat.xor_lt_two_pow hu hv
  have hk31 : k < 31 := by
    apply Nat.lt_of_not_ge
    intro hge
    have hpow : 2 ^ 31 ≤ 2 ^ k :=
      Nat.pow_le_pow_right (show 0 < 2 from Nat.zero_lt_succ 1) hge
    exact (Nat.not_le_of_gt hd31) (Nat.le_trans hpow hlog.1)
  have hkbit : d.testBit k = true := Nat.testBit_log2 hd
  have hhigher_d : ∀ j, k < j → d.testBit j = false := by
    intro j hj
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (show 0 < 2 from Nat.zero_lt_succ 1) (Nat.succ_le_of_lt hj)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlog.2 hpow)
  have hhigher : ∀ j, k < j → u.testBit j = vv.testBit j := by
    intro j hj
    have hxj := hhigher_d j hj
    change (u ^^^ vv).testBit j = false at hxj
    rw [Nat.testBit_xor] at hxj
    cases a : u.testBit j <;> cases b : vv.testBit j
    · rfl
    · exfalso
      rw [a, b] at hxj
      cases hxj
    · exfalso
      rw [a, b] at hxj
      cases hxj
    · rfl
  have hk_bit_xor : xor (u.testBit k) (vv.testBit k) = true := by
    change (u ^^^ vv).testBit k = true at hkbit
    rwa [Nat.testBit_xor] at hkbit
  have hbits : u.testBit k = false ∧ vv.testBit k = true := by
    cases a : u.testBit k <;> cases b : vv.testBit k
    · exfalso
      rw [a, b] at hk_bit_xor
      cases hk_bit_xor
    · exact ⟨rfl, rfl⟩
    · exfalso
      exact (Nat.not_lt_of_ge (Nat.le_of_lt h))
        (Nat.lt_of_testBit k b a (fun j hj => (hhigher j hj).symm))
    · exfalso
      rw [a, b] at hk_bit_xor
      cases hk_bit_xor
  have hpref : u >>> (k + 1) = vv >>> (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    have hj : k < (k + 1) + j :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j)
    exact hhigher ((k + 1) + j) hj
  exact ⟨k, hk31, hbits.1, hbits.2, hhigher, hpref⟩

end CoverBridge

/-! ## Section copied from AffineRankN11CoverCmp.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- Every natural less than three is one of 0, 1, 2. -/
theorem lt_three_cases {n : Nat} (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ a =>
    cases a with
    | zero => exact Or.inr (Or.inl rfl)
    | succ b =>
      cases b with
      | zero => exact Or.inr (Or.inr rfl)
      | succ c =>
        exfalso
        exact (Nat.not_lt_of_ge (Nat.le_add_left 3 c)) h

/-- A positive literal evaluates to its indexed variable. -/
theorem litB_pos_value {v : Nat → Bool} {l : Int} (h : ipos l = true) :
    litB v l = v (absI l - 1) := by
  rw [eq_lp_of_ipos h]
  rfl

/-- A literal with `ipos` false and nonzero absolute value is negative. -/
theorem ineg_of_not_ipos {l : Int} (h : ipos l = false) (hnz : absI l ≠ 0) :
    ineg l = true := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => exact absurd rfl hnz
      | succ n => cases h
  | negSucc n => rfl

/-- A negative literal evaluates to the negation of its indexed variable. -/
theorem litB_neg_value {v : Nat → Bool} {l : Int}
    (h : ipos l = false) (hnz : absI l ≠ 0) :
    litB v l = !(v (absI l - 1)) := by
  have hi := ineg_of_not_ipos h hnz
  rw [eq_ln_of_ineg hi]
  rfl

/-- Components of a corner-literal recognition check. -/
theorem litIs_spec {l : Int} {var : Nat} {pos : Bool}
    (h : litIs l var pos = true) : absI l = var ∧ ipos l = pos := by
  unfold litIs at h
  rw [Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩

/-- Components of a comparison-literal recognition check. -/
theorem litCmpIs_spec {l : Int} {comp kind bit : Nat} {pos : Bool}
    (h : litCmpIs l comp kind bit pos = true) :
    isCmpVar (absI l) = true ∧ cmpComp (absI l) = comp ∧
      cmpKind (absI l) = kind ∧ cmpBit (absI l) = bit ∧ ipos l = pos := by
  unfold litCmpIs at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hvar, hcomp⟩, hkind⟩, hbit⟩, hpos⟩ := h
  exact ⟨hvar, beq_iff_eq.mp hcomp, beq_iff_eq.mp hkind,
    beq_iff_eq.mp hbit, beq_iff_eq.mp hpos⟩

/-- The comparison variables recognized by `litCmpIs` lie in the table range. -/
theorem litCmpIs_bounds {l : Int} {comp kind bit : Nat} {pos : Bool}
    (h : litCmpIs l comp kind bit pos = true) :
    796 ≤ absI l ∧ absI l ≤ 1066 := by
  have hs := litCmpIs_spec h
  have hvar := hs.1
  unfold isCmpVar at hvar
  have hb := (Bool.and_eq_true _ _).mp hvar
  exact ⟨Nat.ble_eq.mp hb.1, Nat.ble_eq.mp hb.2⟩

/-- The `u`-corner variable has positive one-based index. -/
theorem uVar_ne_zero (comp k : Nat) : uVar comp k ≠ 0 := by
  unfold uVar
  by_cases h0 : (comp == 0) = true
  · rw [if_pos h0]
    exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 1 from Nat.zero_lt_succ 0) k)
  · rw [if_neg h0]
    by_cases h1 : (comp == 1) = true
    · rw [if_pos h1]
      exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 32 from Nat.zero_lt_succ 31) k)
    · rw [if_neg h1]
      exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 63 from Nat.zero_lt_succ 62) k)

/-- The `v`-corner variable has positive one-based index. -/
theorem vVar_ne_zero (comp k : Nat) : vVar comp k ≠ 0 := by
  unfold vVar
  by_cases h0 : (comp == 0) = true
  · rw [if_pos h0]
    exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 32 from Nat.zero_lt_succ 31) k)
  · rw [if_neg h0]
    by_cases h1 : (comp == 1) = true
    · rw [if_pos h1]
      exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 63 from Nat.zero_lt_succ 62) k)
    · rw [if_neg h1]
      exact Nat.ne_of_gt (Nat.add_pos_left (show 0 < 95 from Nat.zero_lt_succ 94) (2 * k))

/-- The `u`-mask is the bit `k` of the first compared corner. -/
theorem valB_uVar (x y z w : Nat) (choice : Nat → Nat) {comp k : Nat}
    (hc : comp < 3) (hk : k < 31) :
    valB x y z w choice (uVar comp k - 1) =
      (cmpU x y z w comp).testBit k := by
  rcases lt_three_cases hc with rfl | rfl | rfl
  · change valB x y z w choice (uVar 0 k - 1) = x.testBit k
    have hu : uVar 0 k = 1 + k := rfl
    rw [hu, Nat.add_comm 1 k, Nat.add_sub_cancel]
    exact valB_x_bit x y z w choice hk
  · change valB x y z w choice (uVar 1 k - 1) = y.testBit k
    have hu : uVar 1 k = 32 + k := rfl
    have h32 : 32 + k = (31 + k) + 1 := by
      rw [show (32 : Nat) = 31 + 1 from rfl, Nat.add_assoc,
        Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hu, h32, Nat.add_sub_cancel]
    exact valB_y_bit x y z w choice hk
  · change valB x y z w choice (uVar 2 k - 1) = z.testBit k
    have hu : uVar 2 k = 63 + k := rfl
    have h63 : 63 + k = (62 + k) + 1 := by
      rw [show (63 : Nat) = 62 + 1 from rfl, Nat.add_assoc,
        Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hu, h63, Nat.add_sub_cancel]
    exact valB_z_bit x y z w choice hk

/-- The `v`-mask is the bit `k` of the second compared corner. -/
theorem valB_vVar (x y z w : Nat) (choice : Nat → Nat) {comp k : Nat}
    (hc : comp < 3) (hk : k < 31) :
    valB x y z w choice (vVar comp k - 1) =
      (cmpV x y z w comp).testBit k := by
  rcases lt_three_cases hc with rfl | rfl | rfl
  · change valB x y z w choice (vVar 0 k - 1) = y.testBit k
    have hv : vVar 0 k = 32 + k := rfl
    have h32 : 32 + k = (31 + k) + 1 := by
      rw [show (32 : Nat) = 31 + 1 from rfl, Nat.add_assoc,
        Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hv, h32, Nat.add_sub_cancel]
    exact valB_y_bit x y z w choice hk
  · change valB x y z w choice (vVar 1 k - 1) = z.testBit k
    have hv : vVar 1 k = 63 + k := rfl
    have h63 : 63 + k = (62 + k) + 1 := by
      rw [show (63 : Nat) = 62 + 1 from rfl, Nat.add_assoc,
        Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hv, h63, Nat.add_sub_cancel]
    exact valB_z_bit x y z w choice hk
  · change valB x y z w choice (vVar 2 k - 1) = w.testBit k
    have hv : vVar 2 k = 95 + 2 * k := rfl
    have h95 : 95 + 2 * k = (94 + 2 * k) + 1 := by
      rw [show (95 : Nat) = 94 + 1 from rfl, Nat.add_assoc,
        Nat.add_comm 1 (2 * k), ← Nat.add_assoc]
    rw [hv, h95, Nat.add_sub_cancel]
    exact valB_w_bit x y z w choice hk

/-- Semantic value of a literal recognized as a corner bit. -/
theorem litB_litIs (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {var : Nat} {pos : Bool} (hvar : var ≠ 0)
    (h : litIs l var pos = true) :
    litB (valB x y z w choice) l =
      if pos then valB x y z w choice (var - 1)
      else !(valB x y z w choice (var - 1)) := by
  obtain ⟨habs, hip⟩ := litIs_spec h
  have hnz : absI l ≠ 0 := by rw [habs]; exact hvar
  cases pos with
  | true =>
      rw [litB_pos_value (by simpa only [hip] : ipos l = true), habs]
      rfl
  | false =>
      rw [litB_neg_value (by simpa only [hip] : ipos l = false) hnz, habs]
      rfl

/-- Semantic value of a literal recognized as a comparison auxiliary. -/
theorem litB_litCmpIs (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp kind bit : Nat} {pos : Bool}
    (h : litCmpIs l comp kind bit pos = true) :
    litB (valB x y z w choice) l =
      if pos then
        cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit
      else
        !(cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit) := by
  obtain ⟨hvar, hcomp, hkind, hbit, hip⟩ := litCmpIs_spec h
  unfold isCmpVar at hvar
  have hb := (Bool.and_eq_true _ _).mp hvar
  have hlo : 796 ≤ absI l := Nat.ble_eq.mp hb.1
  have hhi : absI l ≤ 1066 := Nat.ble_eq.mp hb.2
  have hnz : absI l ≠ 0 := by
    intro h0
    rw [h0] at hlo
    exact (Nat.not_le_of_gt (show 0 < 796 from Nat.zero_lt_succ 795)) hlo
  have hval := valB_cmpVar x y z w choice (v := absI l) hlo hhi
  have hcompRaw : getChunk cmpChunks (absI l - 796) / 160 = comp := by
    simpa only [cmpComp, cmpCodeAt] using hcomp
  have hkindRaw : (getChunk cmpChunks (absI l - 796) % 160) / 32 = kind := by
    simpa only [cmpKind, cmpCodeAt] using hkind
  have hbitRaw : getChunk cmpChunks (absI l - 796) % 32 = bit := by
    simpa only [cmpBit, cmpCodeAt] using hbit
  have hbit' : (getChunk cmpChunks (absI l - 796) % 160) % 32 = bit := by
    rw [show (160 : Nat) = 5 * 32 from rfl, Nat.mod_mul_left_mod]
    exact hbitRaw
  have hval' : valB x y z w choice (absI l - 1) =
      cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit := by
    rw [hval]
    dsimp only
    rw [hcompRaw, hkindRaw, hbit']
  cases pos with
  | true =>
      rw [litB_pos_value (by simpa only [hip] : ipos l = true), hval']
      rfl
  | false =>
      rw [litB_neg_value (by simpa only [hip] : ipos l = false) hnz, hval']
      rfl

/-- Semantic value of the prefix-equality literal `isEqpLit`. -/
theorem litB_eqpLit (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} {pos : Bool}
    (hk : k < 31)
    (hu : cmpU x y z w comp < 2 ^ 31)
    (hv : cmpV x y z w comp < 2 ^ 31)
    (h : isEqpLit l comp k pos = true) :
    litB (valB x y z w choice) l =
      if pos then
        (cmpU x y z w comp >>> (k + 1) == cmpV x y z w comp >>> (k + 1))
      else
        !(cmpU x y z w comp >>> (k + 1) == cmpV x y z w comp >>> (k + 1)) := by
  unfold isEqpLit at h
  by_cases h30 : (k == 30) = true
  · rw [if_pos h30] at h
    have hk30 : k = 30 := beq_iff_eq.mp h30
    subst hk30
    have hcmp := litB_litCmpIs x y z w choice h
    have hshift : (cmpU x y z w comp >>> 31 ==
        cmpV x y z w comp >>> 31) = true := by
      rw [beq_iff_eq, Nat.shiftRight_eq_zero _ 31 hu, Nat.shiftRight_eq_zero _ 31 hv]
    cases pos with
    | true =>
        rw [hcmp]
        simp only [cmpVal, if_true, hshift]
    | false =>
        rw [hcmp]
        simp only [cmpVal, if_false, hshift, Bool.not_true]
  · rw [if_neg h30] at h
    have hcmp := litB_litCmpIs x y z w choice h
    rw [hcmp]
    cases pos with
    | true => rfl
    | false => rfl

/-- Positive literal recognized as a comparison auxiliary. -/
theorem litB_cmp_pos (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp kind bit : Nat}
    (h : litCmpIs l comp kind bit true = true) :
    litB (valB x y z w choice) l =
      cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit := by
  rw [litB_litCmpIs x y z w choice h]
  rfl

/-- Negative literal recognized as a comparison auxiliary. -/
theorem litB_cmp_neg (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp kind bit : Nat}
    (h : litCmpIs l comp kind bit false = true) :
    litB (valB x y z w choice) l =
      !(cmpVal (cmpU x y z w comp) (cmpV x y z w comp) kind bit) := by
  rw [litB_litCmpIs x y z w choice h]
  rfl

/-- Positive `u`-corner literal. -/
theorem litB_uVar_pos (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hc : comp < 3) (hk : k < 31)
    (h : litIs l (uVar comp k) true = true) :
    litB (valB x y z w choice) l =
      (cmpU x y z w comp).testBit k := by
  rw [litB_litIs x y z w choice (uVar_ne_zero comp k) h]
  exact valB_uVar x y z w choice hc hk

/-- Negative `u`-corner literal. -/
theorem litB_uVar_neg (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hc : comp < 3) (hk : k < 31)
    (h : litIs l (uVar comp k) false = true) :
    litB (valB x y z w choice) l =
      !((cmpU x y z w comp).testBit k) := by
  rw [litB_litIs x y z w choice (uVar_ne_zero comp k) h]
  simp only [Bool.false_eq_true, ite_false]
  rw [valB_uVar x y z w choice hc hk]

/-- Positive `v`-corner literal. -/
theorem litB_vVar_pos (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hc : comp < 3) (hk : k < 31)
    (h : litIs l (vVar comp k) true = true) :
    litB (valB x y z w choice) l =
      (cmpV x y z w comp).testBit k := by
  rw [litB_litIs x y z w choice (vVar_ne_zero comp k) h]
  exact valB_vVar x y z w choice hc hk

/-- Negative `v`-corner literal. -/
theorem litB_vVar_neg (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hc : comp < 3) (hk : k < 31)
    (h : litIs l (vVar comp k) false = true) :
    litB (valB x y z w choice) l =
      !((cmpV x y z w comp).testBit k) := by
  rw [litB_litIs x y z w choice (vVar_ne_zero comp k) h]
  simp only [Bool.false_eq_true, ite_false]
  rw [valB_vVar x y z w choice hc hk]

/-- Positive prefix-equality literal. -/
theorem litB_eqpLit_pos (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hk : k < 31)
    (hu : cmpU x y z w comp < 2 ^ 31)
    (hv : cmpV x y z w comp < 2 ^ 31)
    (h : isEqpLit l comp k true = true) :
    litB (valB x y z w choice) l =
      (cmpU x y z w comp >>> (k + 1) == cmpV x y z w comp >>> (k + 1)) := by
  rw [litB_eqpLit x y z w choice hk hu hv h]
  rfl

/-- Negative prefix-equality literal. -/
theorem litB_eqpLit_neg (x y z w : Nat) (choice : Nat → Nat)
    {l : Int} {comp k : Nat} (hk : k < 31)
    (hu : cmpU x y z w comp < 2 ^ 31)
    (hv : cmpV x y z w comp < 2 ^ 31)
    (h : isEqpLit l comp k false = true) :
    litB (valB x y z w choice) l =
      !(cmpU x y z w comp >>> (k + 1) == cmpV x y z w comp >>> (k + 1)) := by
  rw [litB_eqpLit x y z w choice hk hu hv h]
  rfl

/-- Truth of a two-literal clause from either literal. -/
theorem satB_two_of {v : Nat → Bool} {a b : Int}
    (h : litB v a = true ∨ litB v b = true) : satB v [a, b] = true := by
  rcases h with h | h
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]

/-- Truth of a three-literal clause from one of its literals. -/
theorem satB_three_of {v : Nat → Bool} {a b d : Int}
    (h : litB v a = true ∨ litB v b = true ∨ litB v d = true) :
    satB v [a, b, d] = true := by
  rcases h with h | h | h
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]

/-- Truth of a four-literal clause from one of its literals. -/
theorem satB_four_of {v : Nat → Bool} {a b d e : Int}
    (h : litB v a = true ∨ litB v b = true ∨ litB v d = true ∨ litB v e = true) :
    satB v [a, b, d, e] = true := by
  rcases h with h | h | h | h
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]
  · simp only [satB, h, Bool.true_or, Bool.or_true]

/-- Boolean tautology behind the four `kind 1` three-clauses. -/
theorem taut_kind1_1 (u v : Bool) :
    ((!(u == v)) || ((!u) || v)) = true := by
  cases u <;> cases v <;> rfl

/-- Boolean tautology behind the second `kind 1` three-clause pattern. -/
theorem taut_kind1_2 (u v : Bool) :
    ((!(u == v)) || (u || (!v))) = true := by
  cases u <;> cases v <;> rfl

/-- Boolean tautology behind the third `kind 1` three-clause pattern. -/
theorem taut_kind1_3 (u v : Bool) :
    ((u == v) || ((!u) || (!v))) = true := by
  cases u <;> cases v <;> rfl

/-- Boolean tautology behind the fourth `kind 1` three-clause pattern. -/
theorem taut_kind1_4 (u v : Bool) :
    ((u == v) || (u || v)) = true := by
  cases u <;> cases v <;> rfl

/-- Boolean tautology behind the `kind 2` implication clauses. -/
theorem taut_kind2_pref (p u v : Bool) :
    ((!(p && (!u) && v)) || p) = true := by
  cases p <;> cases u <;> cases v <;> rfl

/-- Boolean tautology behind the `¬greater ∨ ¬u` clause. -/
theorem taut_kind2_not_u (p u v : Bool) :
    ((!(p && (!u) && v)) || (!u)) = true := by
  cases p <;> cases u <;> cases v <;> rfl

/-- Boolean tautology behind the `¬greater ∨ v` clause. -/
theorem taut_kind2_v (p u v : Bool) :
    ((!(p && (!u) && v)) || v) = true := by
  cases p <;> cases u <;> cases v <;> rfl

/-- Boolean tautology behind the four-literal `kind 2` clause. -/
theorem taut_kind2_four (p u v : Bool) :
    ((p && (!u) && v) || ((!p) || (u || (!v)))) = true := by
  cases p <;> cases u <;> cases v <;> rfl

/-- Every comparison variable has bit index below 31. -/
def cmpBitCheck : Bool :=
  (List.range 271).all (fun idx => Nat.ble (cmpBit (796 + idx)) 30)

/-- Kernel evaluation of the 271 comparison bit indices. -/
theorem cmpBitCheck_true : cmpBitCheck = true := rfl

/-- A recognized comparison variable has bit index below 31. -/
theorem cmpBit_lt31_of_isCmpVar {v : Nat} (h : isCmpVar v = true) : cmpBit v < 31 := by
  unfold isCmpVar at h
  have hb := (Bool.and_eq_true _ _).mp h
  have hlo : 796 ≤ v := Nat.ble_eq.mp hb.1
  have hhi : v ≤ 1066 := Nat.ble_eq.mp hb.2
  let idx := v - 796
  have hidx : idx < 271 := by
    have hle : idx ≤ 270 := Nat.sub_le_sub_right hhi 796
    exact Nat.lt_succ_iff.mpr hle
  have hmem : idx ∈ List.range 271 := List.mem_range.mpr hidx
  have hall : cmpBit (796 + idx) ≤ 30 :=
    Nat.ble_eq.mp ((List.all_eq_true.mp cmpBitCheck_true) idx hmem)
  have hv : 796 + idx = v := Nat.add_sub_of_le hlo
  rw [hv] at hall
  exact Nat.lt_succ_iff.mpr hall

/-- A recognized comparison literal has bit index below 31. -/
theorem litCmpIs_bit_lt31 {l : Int} {comp kind bit : Nat} {pos : Bool}
    (h : litCmpIs l comp kind bit pos = true) : bit < 31 := by
  have hs := litCmpIs_spec h
  have hbit := hs.2.2.2.1
  rw [← hbit]
  exact cmpBit_lt31_of_isCmpVar hs.1

/-- The first corner bound is part of `Good`. -/
theorem Good.x_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : x < 2 ^ 31 := by
  rcases h with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact hx

/-- The second corner bound is part of `Good`. -/
theorem Good.y_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : y < 2 ^ 31 := by
  rcases h with ⟨_, hy, _, _, _, _, _, _, _, _, _, _, _⟩
  exact hy

/-- The third corner bound is part of `Good`. -/
theorem Good.z_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : z < 2 ^ 31 := by
  rcases h with ⟨_, _, hz, _, _, _, _, _, _, _, _, _, _⟩
  exact hz

/-- The fourth corner bound is part of `Good`. -/
theorem Good.w_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : w < 2 ^ 31 := by
  rcases h with ⟨_, _, _, hw, _, _, _, _, _, _, _, _, _⟩
  exact hw

/-- The four corners are strictly increasing in `Good`. -/
theorem Good.order {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : x < y ∧ y < z ∧ z < w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hxy, hyz, hzw, _, _⟩
  exact ⟨hxy, hyz, hzw⟩


/-- The first corner is nonzero in `Good`. -/
theorem Good.x_ne {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : x ≠ 0 := by
  rcases h with ⟨_, _, _, _, hx, _, _, _, _, _, _, _, _⟩
  exact hx

/-- The second corner is nonzero in `Good`. -/
theorem Good.y_ne {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : y ≠ 0 := by
  rcases h with ⟨_, _, _, _, _, hy, _, _, _, _, _, _, _⟩
  exact hy

/-- The third corner is nonzero in `Good`. -/
theorem Good.z_ne {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : z ≠ 0 := by
  rcases h with ⟨_, _, _, _, _, _, hz, _, _, _, _, _, _⟩
  exact hz

/-- The fourth corner is nonzero in `Good`. -/
theorem Good.w_ne {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : w ≠ 0 := by
  rcases h with ⟨_, _, _, _, _, _, _, hw, _, _, _, _, _⟩
  exact hw

/-- The XOR relation among the four corners in `Good`. -/
theorem Good.w_xor {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) : w = x ^^^ y ^^^ z := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hw, _⟩
  exact hw

/-- Bounds for either compared corner of a valid component. -/
theorem Good.cmpU_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) {comp : Nat} (hc : comp < 3) :
    cmpU x y z w comp < 2 ^ 31 := by
  rcases lt_three_cases hc with rfl | rfl | rfl
  · change x < 2 ^ 31
    exact Good.x_lt h
  · change y < 2 ^ 31
    exact Good.y_lt h
  · change z < 2 ^ 31
    exact Good.z_lt h

/-- Bounds for the second compared corner of a valid component. -/
theorem Good.cmpV_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) {comp : Nat} (hc : comp < 3) :
    cmpV x y z w comp < 2 ^ 31 := by
  rcases lt_three_cases hc with rfl | rfl | rfl
  · change y < 2 ^ 31
    exact Good.y_lt h
  · change z < 2 ^ 31
    exact Good.z_lt h
  · change w < 2 ^ 31
    exact Good.w_lt h

/-- Strict ordering of the compared corners for a valid component. -/
theorem Good.cmp_lt {x y z w : Nat} {choice : Nat → Nat}
    (h : Good x y z w choice) {comp : Nat} (hc : comp < 3) :
    cmpU x y z w comp < cmpV x y z w comp := by
  obtain ⟨hxy, hyz, hzw⟩ := Good.order h
  rcases lt_three_cases hc with rfl | rfl | rfl
  · change x < y
    exact hxy
  · change y < z
    exact hyz
  · change z < w
    exact hzw

/-- Boolean equality is false exactly for unequal arguments. -/
theorem beq_false_iff_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (beq_iff_eq.mp hb) h

/-- Prefix equality propagates one bit upward. -/
theorem taut_prefix_two_succ {u vv k : Nat} :
    ((!(u >>> k == vv >>> k)) || (u >>> (k + 1) == vv >>> (k + 1))) = true := by
  by_cases hpk : u >>> k = vv >>> k
  · have hbeq : (u >>> k == vv >>> k) = true := beq_iff_eq.mpr hpk
    have hnext : u >>> (k + 1) = vv >>> (k + 1) := shift_succ_of_shift_eq hpk
    have hbeq2 : (u >>> (k + 1) == vv >>> (k + 1)) = true := beq_iff_eq.mpr hnext
    simp only [hbeq, hbeq2, Bool.not_true, Bool.false_or]
  · have hbeq : (u >>> k == vv >>> k) = false := beq_false_iff_ne hpk
    simp only [hbeq, Bool.not_false, Bool.true_or]

/-- Prefix equality forces equality of the next bit downward. -/
theorem taut_prefix_two_bit {u vv k : Nat} :
    ((!(u >>> k == vv >>> k)) || (u.testBit k == vv.testBit k)) = true := by
  by_cases hpk : u >>> k = vv >>> k
  · have hbeq : (u >>> k == vv >>> k) = true := beq_iff_eq.mpr hpk
    have hbit : u.testBit k = vv.testBit k := testBit_eq_of_shift_eq hpk
    have hbeq2 : (u.testBit k == vv.testBit k) = true := beq_iff_eq.mpr hbit
    simp only [hbeq, hbeq2, Bool.not_true, Bool.false_or]
  · have hbeq : (u >>> k == vv >>> k) = false := beq_false_iff_ne hpk
    simp only [hbeq, Bool.not_false, Bool.true_or]

/-- The prefix-consistency tautology behind the third `kind 3` clause. -/
theorem taut_prefix_three {u vv k : Nat} :
    ((u >>> k == vv >>> k) ||
      ((!(u >>> (k + 1) == vv >>> (k + 1))) ||
        !(u.testBit k == vv.testBit k))) = true := by
  by_cases hpk : u >>> k = vv >>> k
  · have hbeq : (u >>> k == vv >>> k) = true := beq_iff_eq.mpr hpk
    simp only [hbeq, Bool.true_or]
  · have hbeq : (u >>> k == vv >>> k) = false := beq_false_iff_ne hpk
    simp only [hbeq, Bool.false_or]
    by_cases hnext : u >>> (k + 1) = vv >>> (k + 1)
    · have hnextbeq : (u >>> (k + 1) == vv >>> (k + 1)) = true :=
        beq_iff_eq.mpr hnext
      by_cases hbit : u.testBit k = vv.testBit k
      · exact absurd (shift_eq_of_shift_succ_and_bit hnext hbit) hpk
      · have hbitbeq : (u.testBit k == vv.testBit k) = false :=
          beq_false_iff_ne hbit
        simp only [hnextbeq, hbitbeq, Bool.not_true, Bool.not_false,
          Bool.false_or, Bool.true_or]
    · have hnextbeq : (u >>> (k + 1) == vv >>> (k + 1)) = false :=
        beq_false_iff_ne hnext
      simp only [hnextbeq, Bool.not_false, Bool.true_or]

/-- Unpack three left-associated boolean conjuncts. -/
theorem bool_and3_parts {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

/-- Unpack four left-associated boolean conjuncts. -/
theorem bool_and4_parts {a b c d : Bool} (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := bool_and3_parts h1.1
  rcases h2 with ⟨ha, hb, hc⟩
  exact ⟨ha, hb, hc, h1.2⟩

/-- Every clause accepted by `cmpPatAt` is satisfied under `Good`. -/
theorem satB_cmpPatAt (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp k : Nat}
    (hc : comp < 3) {c : List Int}
    (h : cmpPatAt comp k c = true) :
    satB (valB x y z w choice) c = true := by
  have hu := Good.cmpU_lt hG hc
  have hv := Good.cmpV_lt hG hc
  have hlt := Good.cmp_lt hG hc
  match c with
  | [a, b, d] =>
      unfold cmpPatAt at h
      dsimp only at h
      repeat rw [Bool.or_eq_true_iff] at h
      repeat rw [or_assoc] at h
      rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · obtain ⟨ha, hb, hd⟩ := bool_and3_parts h1
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              (litB (valB x y z w choice) b ||
                litB (valB x y z w choice) d)) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_uVar_neg x y z w choice hc hk hb,
            litB_vVar_pos x y z w choice hc hk hd]
          simp only [cmpVal]
          exact taut_kind1_1 _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb, hd⟩ := bool_and3_parts h2
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              (litB (valB x y z w choice) b ||
                litB (valB x y z w choice) d)) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_uVar_pos x y z w choice hc hk hb,
            litB_vVar_neg x y z w choice hc hk hd]
          simp only [cmpVal]
          exact taut_kind1_2 _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb, hd⟩ := bool_and3_parts h3
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              (litB (valB x y z w choice) b ||
                litB (valB x y z w choice) d)) = true := by
          rw [litB_cmp_pos x y z w choice ha,
            litB_uVar_pos x y z w choice hc hk hb,
            litB_vVar_pos x y z w choice hc hk hd]
          simp only [cmpVal]
          exact taut_kind1_4 _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb, hd⟩ := bool_and3_parts h4
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              (litB (valB x y z w choice) b ||
                litB (valB x y z w choice) d)) = true := by
          rw [litB_cmp_pos x y z w choice ha,
            litB_uVar_neg x y z w choice hc hk hb,
            litB_vVar_neg x y z w choice hc hk hd]
          simp only [cmpVal]
          exact taut_kind1_3 _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨_, _, _, hfalse⟩ := bool_and4_parts h5
        cases hfalse
      · obtain ⟨_, _, _, hfalse⟩ := bool_and4_parts h6
        cases hfalse
      · obtain ⟨ha, hb, hd⟩ := bool_and3_parts h7
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              (litB (valB x y z w choice) b ||
                litB (valB x y z w choice) d)) = true := by
          rw [litB_cmp_pos x y z w choice ha,
            litB_eqpLit_neg x y z w choice hk hu hv hb,
            litB_cmp_neg x y z w choice hd]
          simp only [cmpVal]
          exact taut_prefix_three
        simpa only [satB, Bool.or_false] using hsat
  | [a, b] =>
      unfold cmpPatAt at h
      dsimp only at h
      repeat rw [Bool.or_eq_true_iff] at h
      repeat rw [or_assoc] at h
      rcases h with h1 | h2 | h3 | h4 | h5 | h6
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              litB (valB x y z w choice) b) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_eqpLit_pos x y z w choice hk hu hv hb]
          simp only [cmpVal]
          exact taut_kind2_pref _ _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h2
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              litB (valB x y z w choice) b) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_uVar_neg x y z w choice hc hk hb]
          simp only [cmpVal]
          exact taut_kind2_not_u _ _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              litB (valB x y z w choice) b) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_vVar_pos x y z w choice hc hk hb]
          simp only [cmpVal]
          exact taut_kind2_v _ _ _
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp h4
        apply satB_two_of (b := b)
        right
        rw [litB_cmp_pos x y z w choice hb]
        simp only [cmpVal]
        exact Nat.blt_eq.mpr hlt
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h5
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              litB (valB x y z w choice) b) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_eqpLit_pos x y z w choice hk hu hv hb]
          simp only [cmpVal]
          exact taut_prefix_two_succ
        simpa only [satB, Bool.or_false] using hsat
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h6
        have hk := litCmpIs_bit_lt31 ha
        have hsat :
            (litB (valB x y z w choice) a ||
              litB (valB x y z w choice) b) = true := by
          rw [litB_cmp_neg x y z w choice ha,
            litB_cmp_pos x y z w choice hb]
          simp only [cmpVal]
          exact taut_prefix_two_bit
        simpa only [satB, Bool.or_false] using hsat
  | [] =>
      unfold cmpPatAt at h
      cases h
  | [_] =>
      unfold cmpPatAt at h
      cases h
  | _ :: _ :: _ :: _ :: _ =>
      unfold cmpPatAt at h
      cases h


/-- The four-literal clause pattern generated by a comparison component. -/
theorem satB_cmpFour (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp k : Nat}
    (hc : comp < 3) {a b d e : Int}
    (h : (litCmpIs a comp 2 k true &&
          isEqpLit b comp k false &&
          litIs d (uVar comp k) true &&
          litIs e (vVar comp k) false) = true) :
    satB (valB x y z w choice) [a, b, d, e] = true := by
  have hu := Good.cmpU_lt hG hc
  have hv := Good.cmpV_lt hG hc
  obtain ⟨ha, hb, hd, he⟩ := bool_and4_parts h
  have hk := litCmpIs_bit_lt31 ha
  have hsat :
      (litB (valB x y z w choice) a ||
        (litB (valB x y z w choice) b ||
          (litB (valB x y z w choice) d ||
            litB (valB x y z w choice) e))) = true := by
    rw [litB_cmp_pos x y z w choice ha,
      litB_eqpLit_neg x y z w choice hk hu hv hb,
      litB_uVar_pos x y z w choice hc hk hd,
      litB_vVar_neg x y z w choice hc hk he]
    simp only [cmpVal]
    exact taut_kind2_four _ _ _
  simpa only [satB, Bool.or_false] using hsat

/-- Auxiliary matcher on a two-literal clause. -/
theorem satB_isCmpClauseAux_two (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp k : Nat}
    (hc : comp < 3) {a b : Int}
    (h : isCmpClauseAux comp k [a, b] = true) :
    satB (valB x y z w choice) [a, b] = true := by
  unfold isCmpClauseAux at h
  dsimp only at h
  rw [Bool.or_false] at h
  exact satB_cmpPatAt x y z w choice hG hc h

/-- Auxiliary matcher on a three-literal clause. -/
theorem satB_isCmpClauseAux_three (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp k : Nat}
    (hc : comp < 3) {a b d : Int}
    (h : isCmpClauseAux comp k [a, b, d] = true) :
    satB (valB x y z w choice) [a, b, d] = true := by
  unfold isCmpClauseAux at h
  dsimp only at h
  rw [Bool.or_false] at h
  exact satB_cmpPatAt x y z w choice hG hc h

/-- Auxiliary matcher on a four-literal clause. -/
theorem satB_isCmpClauseAux_four (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp k : Nat}
    (hc : comp < 3) {a b d e : Int}
    (h : isCmpClauseAux comp k [a, b, d, e] = true) :
    satB (valB x y z w choice) [a, b, d, e] = true := by
  unfold isCmpClauseAux at h
  dsimp only at h
  unfold cmpPatAt at h
  dsimp only at h
  rw [Bool.false_or] at h
  exact satB_cmpFour x y z w choice hG hc h

/-- Value of a recognized comparison variable, rewritten through `cmpComp`/`cmpKind`. -/
theorem valB_of_isCmpVar (x y z w : Nat) (choice : Nat → Nat) {v : Nat}
    (h : isCmpVar v = true) :
    valB x y z w choice (v - 1) =
      cmpVal (cmpU x y z w (cmpComp v)) (cmpV x y z w (cmpComp v))
        (cmpKind v) (cmpBit v) := by
  unfold isCmpVar at h
  have hb := Bool.and_eq_true_iff.mp h
  have hlo : 796 ≤ v := Nat.ble_eq.mp hb.1
  have hhi : v ≤ 1066 := Nat.ble_eq.mp hb.2
  have hval := valB_cmpVar x y z w choice (v := v) hlo hhi
  have hcompRaw : getChunk cmpChunks (v - 796) / 160 = cmpComp v := rfl
  have hkindRaw : (getChunk cmpChunks (v - 796) % 160) / 32 = cmpKind v := rfl
  have hbitRaw : (getChunk cmpChunks (v - 796) % 160) % 32 = cmpBit v := by
    unfold cmpBit cmpCodeAt
    rw [show (160 : Nat) = 5 * 32 from rfl, Nat.mod_mul_left_mod]
  rw [hval]
  dsimp only
  rw [hcompRaw, hkindRaw, hbitRaw]

/-- A 32-literal comparison clause is satisfied once a tail literal is true. -/
theorem satB_cmp32_tail (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {comp : Nat} (hc : comp < 3)
    {a : Int} {rest : List Int} (hlen : rest.length = 31)
    (hall : (List.range 31).all
      (fun idx => litCmpIs (rest.getD idx 0) comp 2 (30 - idx) true) = true) :
    satB (valB x y z w choice) (a :: rest) = true := by
  have hu := Good.cmpU_lt hG hc
  have hv := Good.cmpV_lt hG hc
  have hlt := Good.cmp_lt hG hc
  obtain ⟨k, hk31, huk, hvk, hhigher, hpref⟩ :=
    exists_diff_bit_of_lt hlt hu hv
  have hk30 : k ≤ 30 := Nat.lt_succ_iff.mp hk31
  let idx := 30 - k
  have hidxlt : idx < 31 := by
    unfold idx
    exact Nat.lt_succ_of_le (Nat.sub_le 30 k)
  have hmemRange : idx ∈ List.range 31 := List.mem_range.mpr hidxlt
  have hcheck : litCmpIs (rest.getD idx 0) comp 2 (30 - idx) true = true :=
    (List.all_eq_true.mp hall) idx hmemRange
  have hidxsub : 30 - idx = k := by
    unfold idx
    exact Nat.sub_sub_self hk30
  have hidxRest : idx < rest.length := by rw [hlen]; exact hidxlt
  have hget : rest.getD idx 0 = rest[idx]'hidxRest :=
    (List.getElem_eq_getD (l := rest) (i := idx) (h := hidxRest) (0 : Int)).symm
  have hmemRest : rest.getD idx 0 ∈ rest := by
    rw [hget]
    exact List.getElem_mem hidxRest
  have hlit : litB (valB x y z w choice) (rest.getD idx 0) = true := by
    rw [litB_cmp_pos x y z w choice hcheck]
    simp only [cmpVal, hidxsub]
    rw [beq_iff_eq.mpr hpref, huk, hvk]
    rfl
  exact satB_of_mem (List.mem_cons_of_mem a hmemRest) hlit

/-- Every clause accepted by `isCmpClause` is satisfied under `Good`. -/
theorem satB_isCmpClause (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {c : List Int}
    (h : isCmpClause c = true) :
    satB (valB x y z w choice) c = true := by
  match c with
  | [] =>
      unfold isCmpClause at h
      dsimp only at h
      have hf : isCmpClause.firstCmp [] = none := rfl
      rw [hf] at h
      cases h
  | [a] =>
      unfold isCmpClause at h
      dsimp only at h
      cases hfirst : isCmpClause.firstCmp [a] with
      | none =>
          rw [hfirst] at h
          cases h
      | some comp =>
          rw [hfirst] at h
          dsimp only at h
          by_cases hge : comp ≥ 3
          · rw [if_pos hge] at h
            cases h
          · rw [if_neg hge] at h
            have hc : comp < 3 := Nat.lt_of_not_ge hge
            obtain ⟨hvar, hkindOr, hcompBeq, hipos⟩ := bool_and4_parts h
            have hval := valB_of_isCmpVar x y z w choice hvar
            have hc' : cmpComp (absI a) < 3 := by
              rw [beq_iff_eq.mp hcompBeq]
              exact hc
            have hlit : litB (valB x y z w choice) a = true := by
              rw [litB_pos_value hipos, hval]
              rcases Bool.or_eq_true_iff.mp hkindOr with hk0 | hk4
              · have hk := beq_iff_eq.mp hk0
                rw [hk]
                rfl
              · have hk := beq_iff_eq.mp hk4
                rw [hk]
                simp only [cmpVal]
                exact Nat.blt_eq.mpr (Good.cmp_lt hG hc')
            simpa only [satB, hlit, Bool.true_or]
  | [a, b] =>
      unfold isCmpClause at h
      dsimp only at h
      cases hfirst : isCmpClause.firstCmp [a, b] with
      | none =>
          rw [hfirst] at h
          cases h
      | some comp =>
          rw [hfirst] at h
          dsimp only at h
          by_cases hge : comp ≥ 3
          · rw [if_pos hge] at h
            cases h
          · rw [if_neg hge] at h
            have hc : comp < 3 := Nat.lt_of_not_ge hge
            rcases Bool.or_eq_true_iff.mp h with hleft | hright
            · exact satB_isCmpClauseAux_two x y z w choice hG hc hleft
            · rcases List.any_eq_true.mp hright with ⟨kk, _, hkk⟩
              exact satB_isCmpClauseAux_two x y z w choice hG hc hkk
  | [a, b, d] =>
      unfold isCmpClause at h
      dsimp only at h
      cases hfirst : isCmpClause.firstCmp [a, b, d] with
      | none =>
          rw [hfirst] at h
          cases h
      | some comp =>
          rw [hfirst] at h
          dsimp only at h
          by_cases hge : comp ≥ 3
          · rw [if_pos hge] at h
            cases h
          · rw [if_neg hge] at h
            have hc : comp < 3 := Nat.lt_of_not_ge hge
            rcases Bool.or_eq_true_iff.mp h with hleft | hright
            · exact satB_isCmpClauseAux_three x y z w choice hG hc hleft
            · rcases List.any_eq_true.mp hright with ⟨kk, _, hkk⟩
              exact satB_isCmpClauseAux_three x y z w choice hG hc hkk
  | [a, b, d, e] =>
      unfold isCmpClause at h
      dsimp only at h
      cases hfirst : isCmpClause.firstCmp [a, b, d, e] with
      | none =>
          rw [hfirst] at h
          cases h
      | some comp =>
          rw [hfirst] at h
          dsimp only at h
          by_cases hge : comp ≥ 3
          · rw [if_pos hge] at h
            cases h
          · rw [if_neg hge] at h
            have hc : comp < 3 := Nat.lt_of_not_ge hge
            rcases Bool.or_eq_true_iff.mp h with hleft | hright
            · exact satB_isCmpClauseAux_four x y z w choice hG hc hleft
            · rcases List.any_eq_true.mp hright with ⟨kk, _, hkk⟩
              exact satB_isCmpClauseAux_four x y z w choice hG hc hkk
  | a :: b :: d :: e :: f :: rest =>
      unfold isCmpClause at h
      dsimp only at h
      cases hfirst : isCmpClause.firstCmp (a :: b :: d :: e :: f :: rest) with
      | none =>
          rw [hfirst] at h
          cases h
      | some comp =>
          rw [hfirst] at h
          dsimp only at h
          by_cases hge : comp ≥ 3
          · rw [if_pos hge] at h
            cases h
          · rw [if_neg hge] at h
            have hc : comp < 3 := Nat.lt_of_not_ge hge
            obtain ⟨hlenBeq, _, hall⟩ := bool_and3_parts h
            have hlenC : (a :: b :: d :: e :: f :: rest).length = 32 :=
              Nat.beq_eq.mp hlenBeq
            let tail := b :: d :: e :: f :: rest
            have hlenTail : tail.length = 31 := by
              have hsucc : tail.length + 1 = 32 := by
                simpa only [tail, List.length_cons] using hlenC
              exact Nat.succ.inj hsucc
            exact satB_cmp32_tail x y z w choice hG hc hlenTail hall

/-- Any clause accepted by `isKillClause` is satisfied under `Good`. -/
theorem satB_kill_any (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {c : List Int}
    (h : isKillClause c = true) :
    satB (valB x y z w choice) c = true := by
  match c with
  | [a, b] => exact satB_kill_clause x y z w choice hG h
  | [] =>
      unfold isKillClause at h
      cases h
  | [_] =>
      unfold isKillClause at h
      cases h
  | _ :: _ :: _ :: _ =>
      unfold isKillClause at h
      cases h

/-- Any clause accepted by `isXorClause` is satisfied under `Good`. -/
theorem satB_xor_any (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {c : List Int}
    (h : isXorClause c = true) :
    satB (valB x y z w choice) c = true := by
  match c with
  | [a, b, d] =>
      exact satB_xor_clause x y z w choice (Good.w_xor hG) h
  | [] =>
      unfold isXorClause at h
      cases h
  | [_] =>
      unfold isXorClause at h
      cases h
  | [_, _] =>
      unfold isXorClause at h
      cases h
  | _ :: _ :: _ :: _ :: _ =>
      unfold isXorClause at h
      cases h

/-- Every clause accepted by `isFullClause` is satisfied under `Good`. -/
theorem satB_of_isFullClause (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice) {c : List Int}
    (h : isFullClause c = true) :
    satB (valB x y z w choice) c = true := by
  unfold isFullClause at h
  dsimp only at h
  by_cases h31 : (c.length == 31) = true
  · rw [if_pos h31] at h
    repeat rw [Bool.or_eq_true_iff] at h
    repeat rw [or_assoc] at h
    rcases h with h1 | h2 | h3 | h4
    · have hc := beq_iff_eq.mp h1
      rw [hc]
      exact sat_nz_x choice (Good.x_lt hG) (Good.x_ne hG)
    · have hc := beq_iff_eq.mp h2
      rw [hc]
      exact sat_nz_y choice (Good.y_lt hG) (Good.y_ne hG)
    · have hc := beq_iff_eq.mp h3
      rw [hc]
      exact sat_nz_z choice (Good.z_lt hG) (Good.z_ne hG)
    · have hc := beq_iff_eq.mp h4
      rw [hc]
      exact sat_nz_w choice (Good.w_lt hG) (Good.w_ne hG)
  · rw [if_neg h31] at h
    by_cases h1 : (c.length == 1) = true
    · rw [if_pos h1] at h
      exact satB_isCmpClause x y z w choice hG h
    · rw [if_neg h1] at h
      by_cases h2 : (c.length == 2) = true
      · rw [if_pos h2] at h
        rcases Bool.or_eq_true_iff.mp h with hk | hc
        · exact satB_kill_any x y z w choice hG hk
        · exact satB_isCmpClause x y z w choice hG hc
      · rw [if_neg h2] at h
        by_cases h3 : (c.length == 3) = true
        · rw [if_pos h3] at h
          rcases Bool.or_eq_true_iff.mp h with hx | hc
          · exact satB_xor_any x y z w choice hG hx
          · exact satB_isCmpClause x y z w choice hG hc
        · rw [if_neg h3] at h
          by_cases h4 : (c.length == 4) = true
          · rw [if_pos h4] at h
            rcases Bool.or_eq_true_iff.mp h with hs | hc
            · obtain ⟨k, hk, hck⟩ := eq_selList_of_isSelClause hs
              rw [hck]
              exact satB_selList x y z w choice hk (Good.choice_spec hG hk).1
            · exact satB_isCmpClause x y z w choice hG hc
          · rw [if_neg h4] at h
            by_cases h5 : (c.length == 32) = true
            · rw [if_pos h5] at h
              exact satB_isCmpClause x y z w choice hG h
            · rw [if_neg h5] at h
              cases h

end CoverBridge

/-! ## Section copied from AffineRankN11CoverMask.lean (merged for a single kernel load) -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace CoverBridge

/-- DIMACS literal code matching the mask checker convention. -/
def litCode : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- The OR of all literal-bit masks in a clause. -/
def clauseMask : List Int → Nat
  | [] => 0
  | l :: ls => MaskN11.litBit (litCode l) ||| clauseMask ls

/-- Even numbers have zero low bit. -/
theorem testBit_zero_two_mul (m : Nat) : (2 * m).testBit 0 = false := by
  have hmod : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  exact (Nat.mod_two_eq_zero_iff_testBit_zero).mp hmod

/-- Odd numbers have one low bit. -/
theorem testBit_zero_two_mul_add_one (m : Nat) : (2 * m + 1).testBit 0 = true := by
  have hmod : (2 * m + 1) % 2 = 1 := by
    rw [Nat.mul_add_mod]
  exact (Nat.mod_two_eq_one_iff_testBit_zero).mp hmod

/-- Literal satisfaction agrees with `litTrue` on the code, except for the
unused zero literal. -/
theorem litB_iff_litTrue_litCode {v : Nat → Bool} {l : Int}
    (hnz : l ≠ Int.ofNat 0) :
    litB v l = true ↔
      MaskN11.litTrue (fun n => v n = true) (litCode l) := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => exact absurd rfl hnz
      | succ m =>
          have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (Nat.zero_lt_succ 1)
          simp only [litB, litCode, MaskN11.litTrue, testBit_zero_two_mul, hdiv,
            Bool.false_eq_true, ite_false, ite_true]
  | negSucc m =>
      have hdiv : (2 * m + 1) / 2 = m := by
        rw [Nat.mul_add_div (Nat.zero_lt_succ 1),
          Nat.div_eq_of_lt Nat.one_lt_two, Nat.add_zero]
      simp only [litB, litCode, MaskN11.litTrue, testBit_zero_two_mul_add_one,
        hdiv, ite_true, ite_false]
      cases hv : v m <;>
        simp only [hv, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true]

/-- Boolean clause satisfaction implies mask satisfiability. -/
theorem maskSat_of_satB (v : Nat → Bool) :
    ∀ {c : List Int}, satB v c = true →
      MaskN11.MaskSat (fun n => v n = true) (clauseMask c)
  | [], h => by
      change (false : Bool) = true at h
      cases h
  | l :: ls, h => by
      change (litB v l || satB v ls) = true at h
      rcases Bool.or_eq_true_iff.mp h with hl | htail
      · by_cases hzero : l = Int.ofNat 0
        · rw [hzero] at hl
          change (false : Bool) = true at hl
          cases hl
        · have htrue := (litB_iff_litTrue_litCode hzero).mp hl
          refine ⟨litCode l, ?_, htrue⟩
          change (MaskN11.litBit (litCode l) ||| clauseMask ls).testBit (litCode l) = true
          rw [Nat.testBit_or, MaskN11.litBit_testBit_self]
          rfl
      · obtain ⟨m, hm, htrue⟩ := maskSat_of_satB v htail
        refine ⟨m, ?_, htrue⟩
        change (MaskN11.litBit (litCode l) ||| clauseMask ls).testBit m = true
        rw [Nat.testBit_or, hm]
        exact Bool.or_true _

/-- The compact CNF has 7647 clauses. -/
theorem compactCNF_length : compactCNF.length = 7647 := rfl

/-- No `Good` valuation can satisfy the compact CNF if the RUP certificate is
sound and its original clause masks match `clauseMask` of `compactCNF`. -/
theorem no_good_of_cert (x y z w : Nat) (choice : Nat → Nat)
    (hG : Good x y z w choice)
    (maskAt : Nat → Nat) (steps : List MaskN11.DStep)
    (hcheck : MaskN11.checkProof maskAt 7647 steps = true)
    (hfull : compactCNF.all isFullClause = true)
    (hmaskOrig : ∀ id, 1 ≤ id → id ≤ 7647 →
      maskAt id = clauseMask (compactCNF.getD (id - 1) [])) : False := by
  let vB := valB x y z w choice
  let v : Nat → Prop := fun n => vB n = true
  have hbase : ∀ id, 1 ≤ id → id ≤ 7647 → MaskN11.MaskSat v (maskAt id) := by
    intro id h1 hle
    let c := compactCNF.getD (id - 1) []
    have hidx : id - 1 < compactCNF.length := by
      rw [compactCNF_length]
      have hle' : id - 1 ≤ 7646 := Nat.sub_le_sub_right hle 1
      exact Nat.lt_of_le_of_lt hle' (Nat.lt_succ_self 7646)
    have hmem : c ∈ compactCNF := by
      have hget : c = compactCNF[id - 1]'hidx :=
        (List.getElem_eq_getD (l := compactCNF) (i := id - 1) (h := hidx)
          ([] : List Int)).symm
      rw [hget]
      exact List.getElem_mem hidx
    have hfullc : isFullClause c = true :=
      (List.all_eq_true.mp hfull) c hmem
    have hsatc : satB vB c = true :=
      satB_of_isFullClause x y z w choice hG hfullc
    have hmask := maskSat_of_satB vB hsatc
    rw [hmaskOrig id h1 hle]
    exact hmask
  exact MaskN11.checkProof_sound hbase hcheck

end CoverBridge

