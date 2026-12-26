import Research.Zpd.AffineRankN11CoverEncoding

/-! # Semantics of the compact N₁₁ no-cover encoding

This file constructs the satisfying valuation associated with four corner
codes and a choice of a killing corner for each selected plane.  The final
 theorem will be that no such valuation exists when the plane choices are
required to cover all selected planes, by the separately checked RUP core.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace CoverBridge

/-- XOR of the low `k` bits of `a`. -/
def xorBits (a : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (a.testBit 0) (xorBits (a >>> 1) k)

/-- Boolean inequality, i.e. XOR. -/
def bxor (b c : Bool) : Bool := b != c

/-- Select one of the four corner codes. -/
def cornerCode (x y z w c : Nat) : Nat :=
  if c == 0 then x else if c == 1 then y else if c == 2 then z else w

/-- The semantic value of every auxiliary variable in the compact CNF. -/
def valB (x y z w : Nat) (choice : Nat → Nat) (n : Nat) : Bool :=
  let v := n + 1
  if Nat.ble v 93 then
    (cornerCode x y z w ((v - 1) / 31)).testBit ((v - 1) % 31)
  else if Nat.ble v 155 then
    let dd := v - 94
    if dd % 2 == 0 then bxor (x.testBit (dd / 2)) (y.testBit (dd / 2))
    else w.testBit (dd / 2)
  else if Nat.ble v 795 then
    let dd := v - 156
    choice (dd / 4) == dd % 4
  else if Nat.ble v 1066 then
    let code := getChunk cmpChunks (v - 796)
    let comp := code / 160
    let r := code % 160
    let kind := r / 32
    let bit := r % 32
    let u := if comp == 0 then x else if comp == 1 then y else z
    let vv := if comp == 0 then y else if comp == 1 then z else w
    match kind with
    | 0 => true
    | 1 => u.testBit bit == vv.testBit bit
    | 2 => (u >>> (bit + 1) == vv >>> (bit + 1)) && !u.testBit bit && vv.testBit bit
    | 3 => u >>> bit == vv >>> bit
    | _ => Nat.blt u vv
  else
    let idx := v - 1067
    let code := getChunk parRoleChunks idx
    let cr := (code % 1024) / 256
    xorBits (getChunk parMaskChunks idx &&& cornerCode x y z w cr) 31

/-- Conditions on corner codes and on the corner selected at each plane. -/
def Good (x y z w : Nat) (choice : Nat → Nat) : Prop :=
  x < 2^31 ∧ y < 2^31 ∧ z < 2^31 ∧ w < 2^31 ∧
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧
  x < y ∧ y < z ∧ z < w ∧
  w = x ^^^ y ^^^ z ∧
  (∀ k, k < 160 → choice k < 4 ∧
    ∀ m ∈ lvAt k, xorBits (m &&& cornerCode x y z w (choice k)) 31 = false)

/-- Propositional value of a literal, used by the RUP soundness theorem. -/
def litT (v : Nat → Prop) : Int → Prop
  | Int.ofNat 0 => False
  | Int.ofNat (n + 1) => v n
  | Int.negSucc n => ¬ v n

/-- Propositional satisfaction of a clause. -/
def CSat (v : Nat → Prop) : List Int → Prop
  | [] => False
  | l :: ls => litT v l ∨ CSat v ls

/-- A true literal in a list makes the Boolean clause checker true. -/
theorem satB_of_mem {v : Nat → Bool} {c : List Int} {l : Int}
    (hm : l ∈ c) (hl : litB v l = true) : satB v c = true := by
  induction c with
  | nil => cases hm
  | cons a as ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [satB, hl, Bool.true_or]
      · simp only [satB, Bool.or_eq_true]
        exact Or.inr (ih hm)

/-- Boolean literal evaluation agrees with its propositional counterpart. -/
theorem litB_iff (v : Nat → Bool) (l : Int) :
    litB v l = true ↔ litT (fun n => v n = true) l := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => simp only [litB, litT, Bool.false_eq_true]
      | succ n => simp only [litB, litT]
  | negSucc n =>
      cases h : v n <;>
        simp only [litB, litT, h, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, not_true_eq_false, not_false_eq_true]

/-- Boolean and propositional clause satisfaction agree. -/
theorem satB_iff (v : Nat → Bool) (c : List Int) :
    satB v c = true ↔ CSat (fun n => v n = true) c := by
  induction c with
  | nil => simp only [satB, CSat, Bool.false_eq_true]
  | cons l ls ih =>
      simp only [satB, CSat, Bool.or_eq_true, litB_iff, ih]

/-- A nonzero 31-bit code has a set bit below 31. -/
theorem exists_bit31_of_ne_zero {x : Nat} (hx : x < 2^31) (hne : x ≠ 0) :
    ∃ j, j < 31 ∧ x.testBit j = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  refine ⟨j, ?_, hj⟩
  rw [← Nat.pow_lt_pow_iff_right (a := 2) Nat.one_lt_two]
  exact Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hj) hx

/-- Bit `j` of the first corner is stored in variable `1+j`. -/
theorem valB_x_bit (x y z w : Nat) (choice : Nat → Nat) {j : Nat} (hj : j < 31) :
    valB x y z w choice j = x.testBit j := by
  have hv : j + 1 ≤ 93 :=
    Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt_succ hj)) (Nat.ble_eq.mp rfl)
  simp only [valB, Nat.ble_eq, hv, Nat.add_sub_cancel, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj, cornerCode, if_true]
  rfl

/-- The first nonzero clause is satisfied whenever `x` is nonzero. -/
theorem sat_nz_x {x y z w : Nat} (choice : Nat → Nat)
    (hx : x < 2^31) (hne : x ≠ 0) :
    satB (valB x y z w choice) (nzList 1) = true := by
  obtain ⟨j, hj, hbit⟩ := exists_bit31_of_ne_zero hx hne
  apply satB_of_mem (l := Int.ofNat (1 + j))
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  · rw [Nat.one_add]
    exact valB_x_bit x y z w choice hj |>.trans hbit


/-- Bit `j` of the second corner is stored in variable `32+j`. -/
theorem valB_y_bit (x y z w : Nat) (choice : Nat → Nat) {j : Nat} (hj : j < 31) :
    valB x y z w choice (31 + j) = y.testBit j := by
  have hv : 31 + j + 1 ≤ 93 := by
    rw [Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.le_of_lt_succ hj)) 31)
    exact Nat.ble_eq.mp rfl
  have hdiv : (31 + j) / 31 = 1 := by
    rw [show 31 = 31 * 1 from rfl, Nat.mul_add_div (Nat.zero_lt_succ 30),
      Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (31 + j) % 31 = j := by
    rw [show 31 = 31 * 1 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [valB, Nat.ble_eq, hv, Nat.add_sub_cancel, hdiv, hmod, cornerCode]
  rfl

/-- The second nonzero clause is satisfied whenever `y` is nonzero. -/
theorem sat_nz_y {x y z w : Nat} (choice : Nat → Nat)
    (hy : y < 2^31) (hne : y ≠ 0) :
    satB (valB x y z w choice) (nzList 32) = true := by
  obtain ⟨j, hj, hbit⟩ := exists_bit31_of_ne_zero hy hne
  apply satB_of_mem (l := Int.ofNat (32 + j))
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by rw [Nat.add_comm 32 j]⟩
  · have he : 32 + j = 31 + j + 1 := by rw [Nat.add_comm 32 j, Nat.add_comm 31 j, Nat.add_assoc]
    rw [he]
    exact valB_y_bit x y z w choice hj |>.trans hbit

/-- Bit `j` of the third corner is stored in variable `63+j`. -/
theorem valB_z_bit (x y z w : Nat) (choice : Nat → Nat) {j : Nat} (hj : j < 31) :
    valB x y z w choice (62 + j) = z.testBit j := by
  have hv : 62 + j + 1 ≤ 93 := by
    rw [Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.le_of_lt_succ hj)) 62)
    exact Nat.ble_eq.mp rfl
  have hdiv : (62 + j) / 31 = 2 := by
    rw [show 62 = 31 * 2 from rfl, Nat.mul_add_div (Nat.zero_lt_succ 30),
      Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (62 + j) % 31 = j := by
    rw [show 62 = 31 * 2 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [valB, Nat.ble_eq, hv, Nat.add_sub_cancel, hdiv, hmod, cornerCode]
  rfl

/-- The third nonzero clause is satisfied whenever `z` is nonzero. -/
theorem sat_nz_z {x y z w : Nat} (choice : Nat → Nat)
    (hz : z < 2^31) (hne : z ≠ 0) :
    satB (valB x y z w choice) (nzList 63) = true := by
  obtain ⟨j, hj, hbit⟩ := exists_bit31_of_ne_zero hz hne
  apply satB_of_mem (l := Int.ofNat (63 + j))
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by rw [Nat.add_comm 63 j]⟩
  · have he : 63 + j = 62 + j + 1 := by rw [Nat.add_comm 63 j, Nat.add_comm 62 j, Nat.add_assoc]
    rw [he]
    exact valB_z_bit x y z w choice hj |>.trans hbit


/-- Bit `j` of the fourth corner is stored in variable `95+2*j`. -/
theorem valB_w_bit (x y z w : Nat) (choice : Nat → Nat) {j : Nat} (hj : j < 31) :
    valB x y z w choice (94 + 2 * j) = w.testBit j := by
  have h94 : 93 < 94 := Nat.lt_of_succ_le (Nat.ble_eq.mp rfl)
  have hge : 94 ≤ 94 + 2 * j + 1 := by
    rw [Nat.add_assoc]
    exact Nat.le_add_right 94 (2 * j + 1)
  have hv1 : ¬ 94 + 2 * j + 1 ≤ 93 :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le h94 hge)
  have hv2 : 94 + 2 * j + 1 ≤ 155 := by
    rw [Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_left
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hj))) 94)
    exact Nat.ble_eq.mp rfl
  have hd : 94 + 2 * j + 1 - 94 = 2 * j + 1 := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have hmod : (2 * j + 1) % 2 = 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt Nat.one_lt_two]
  have hdiv : (2 * j + 1) / 2 = j := by
    rw [Nat.mul_add_div (Nat.zero_lt_succ 1),
      Nat.div_eq_of_lt Nat.one_lt_two, Nat.add_zero]
  simp only [valB, Nat.ble_eq, hv1, hv2, hd, hmod, hdiv, cornerCode]
  rfl

/-- The fourth nonzero clause is satisfied whenever `w` is nonzero. -/
theorem sat_nz_w {x y z w : Nat} (choice : Nat → Nat)
    (hw : w < 2^31) (hne : w ≠ 0) :
    satB (valB x y z w choice) nzD = true := by
  obtain ⟨j, hj, hbit⟩ := exists_bit31_of_ne_zero hw hne
  apply satB_of_mem (l := Int.ofNat (95 + 2 * j))
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  · have he : 95 + 2 * j = 94 + 2 * j + 1 := by
      rw [Nat.add_comm 95 (2 * j), Nat.add_comm 94 (2 * j), Nat.add_assoc]
    rw [he]
    exact valB_w_bit x y z w choice hj |>.trans hbit


/-- The selector variable for plane `k` and corner `c` records `choice k = c`. -/
theorem valB_sel (x y z w : Nat) (choice : Nat → Nat) {k c : Nat}
    (hk : k < 160) (hc : c < 4) :
    valB x y z w choice (155 + 4 * k + c) = (choice k == c) := by
  have hvform : 155 + 4 * k + c + 1 = 156 + (4 * k + c) := by
    rw [show 156 = 155 + 1 from rfl]
    ac_rfl
  have h93 : ¬ 156 + (4 * k + c) ≤ 93 := by
    apply Nat.not_le_of_gt
    apply Nat.lt_of_lt_of_le (show 93 < 156 from Nat.lt_of_succ_le (Nat.ble_eq.mp rfl))
    exact Nat.le_add_right 156 (4 * k + c)
  have h155 : ¬ 156 + (4 * k + c) ≤ 155 := by
    apply Nat.not_le_of_gt
    apply Nat.lt_of_succ_le
    exact Nat.le_add_right 156 (4 * k + c)
  have hv795 : 156 + (4 * k + c) ≤ 795 := by
    apply Nat.le_trans (Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ hk))
        (Nat.le_of_lt_succ hc)) 156)
    exact Nat.ble_eq.mp rfl
  have hdiv : (4 * k + c) / 4 = k := by
    rw [Nat.mul_add_div (Nat.zero_lt_succ 3), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (4 * k + c) % 4 = c := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [valB, Nat.ble_eq, hvform, h93, h155, hv795,
    Nat.add_sub_cancel_left, hdiv, hmod, ite_false, ite_true]

/-- A positive DIMACS literal is `Int.ofNat (n+1)` for some `n`. -/
theorem exists_ofNat_succ_of_ipos {l : Int} (h : ipos l = true) :
    ∃ n, l = Int.ofNat (n + 1) := by
  cases l with
  | ofNat n =>
      cases n with
      | zero => cases h
      | succ n => exact ⟨n, rfl⟩
  | negSucc n => cases h

/-- Evaluation of a positive literal is just its zero-based variable value. -/
theorem litB_of_ipos {v : Nat → Bool} {l : Int} (h : ipos l = true) :
    ∃ n, litB v l = v n ∧ absI l = n + 1 := by
  obtain ⟨n, rfl⟩ := exists_ofNat_succ_of_ipos h
  exact ⟨n, rfl, rfl⟩


/-- The four selector literals associated with plane `k`. -/
def selList (k : Nat) : List Int :=
  [lp (155 + 4 * k), lp (156 + 4 * k), lp (157 + 4 * k), lp (158 + 4 * k)]

/-- Every selector list has a true literal when `choice k` is below four. -/
theorem satB_selList (x y z w : Nat) (choice : Nat → Nat) {k : Nat}
    (hk : k < 160) (hc : choice k < 4) :
    satB (valB x y z w choice) (selList k) = true := by
  have h0 : valB x y z w choice (155 + 4 * k) = (choice k == 0) := by
    simpa only [Nat.add_zero] using
      valB_sel x y z w choice hk (c := 0) (by exact Nat.zero_lt_succ 3)
  have h1 : valB x y z w choice (156 + 4 * k) = (choice k == 1) := by
    rw [show 156 + 4 * k = 155 + 4 * k + 1 by
      rw [show 156 = 155 + 1 from rfl, Nat.add_assoc, Nat.add_assoc,
        Nat.add_comm 1 (4 * k)]]
    exact valB_sel x y z w choice hk (c := 1) (show 1 < 4 from Nat.ble_eq.mp rfl)
  have h2 : valB x y z w choice (157 + 4 * k) = (choice k == 2) := by
    rw [show 157 + 4 * k = 155 + 4 * k + 2 by
      rw [show 157 = 155 + 2 from rfl, Nat.add_assoc, Nat.add_assoc,
        Nat.add_comm 2 (4 * k)]]
    exact valB_sel x y z w choice hk (c := 2) (show 2 < 4 from Nat.ble_eq.mp rfl)
  have h3 : valB x y z w choice (158 + 4 * k) = (choice k == 3) := by
    rw [show 158 + 4 * k = 155 + 4 * k + 3 by
      rw [show 158 = 155 + 3 from rfl, Nat.add_assoc, Nat.add_assoc,
        Nat.add_comm 3 (4 * k)]]
    exact valB_sel x y z w choice hk (c := 3) (show 3 < 4 from Nat.ble_eq.mp rfl)
  rcases hck : choice k with _ | _ | _ | _ | n
  · simp only [selList, satB, litB, lp, h0, h1, h2, h3, hck, Nat.add_zero,
      Nat.beq_refl, Bool.true_or]
    rfl
  · simp only [selList, satB, litB, lp, h0, h1, h2, h3, hck, Nat.add_zero,
      Nat.beq_refl, Bool.true_or, Bool.or_true]
    rfl
  · simp only [selList, satB, litB, lp, h0, h1, h2, h3, hck, Nat.add_zero,
      Nat.beq_refl, Bool.true_or, Bool.or_true]
    rfl
  · simp only [selList, satB, litB, lp, h0, h1, h2, h3, hck, Nat.add_zero,
      Nat.beq_refl, Bool.true_or, Bool.or_true]
    rfl
  · exfalso
    rw [hck] at hc
    exact (Nat.not_lt_of_le (Nat.le_add_left 4 n)) hc

/-- A positive DIMACS literal equals the positive numeral of its absolute value. -/
theorem eq_ofNat_abs_of_ipos {l : Int} (h : ipos l = true) :
    l = Int.ofNat (absI l) := by
  obtain ⟨n, rfl⟩ := exists_ofNat_succ_of_ipos h
  rfl

/-- The selector classifier decodes to the four literals of one plane. -/
theorem eq_selList_of_isSelClause {c : List Int} (h : isSelClause c = true) :
    ∃ k, k < 160 ∧ c = selList k := by
  cases c with
  | nil => cases h
  | cons a l =>
    cases l with
    | nil => cases h
    | cons b l =>
      cases l with
      | nil => cases h
      | cons d l =>
        cases l with
        | nil => cases h
        | cons e l =>
          cases l with
          | nil =>
            simp only [isSelClause, Bool.and_eq_true, Nat.ble_eq] at h
            rcases h with ⟨hrest, hev⟩
            rcases hrest with ⟨hrest, hdv⟩
            rcases hrest with ⟨hrest, hbv⟩
            rcases hrest with ⟨hrest, hmod⟩
            rcases hrest with ⟨hrest, hhi⟩
            rcases hrest with ⟨hrest, hlo⟩
            rcases hrest with ⟨⟨⟨ha, hb⟩, hd⟩, he⟩
            have hmod' : (absI a - 156) % 4 = 0 := Nat.beq_eq.mp hmod
            have hbv' : absI b = absI a + 1 := Nat.beq_eq.mp hbv
            have hdv' : absI d = absI a + 2 := Nat.beq_eq.mp hdv
            have hev' : absI e = absI a + 3 := Nat.beq_eq.mp hev
            let s := absI a
            let k := (s - 156) / 4
            have hdiv := Nat.mod_add_div (s - 156) 4
            rw [hmod', Nat.zero_add] at hdiv
            have hs : s = 156 + 4 * k := by
              calc
                s = 156 + (s - 156) := (Nat.add_sub_of_le hlo).symm
                _ = 156 + 4 * k := by rw [hdiv]
            have hslt : s < 796 := by
              apply Nat.lt_of_le_of_lt hhi
              exact Nat.lt_of_succ_le (Nat.ble_eq.mp rfl)
            have hk4 : 4 * k < 640 := by
              rw [hs] at hslt
              exact (Nat.add_lt_add_iff_left).mp hslt
            have hk : k < 160 :=
              (Nat.mul_lt_mul_left (Nat.zero_lt_succ 3)).mp hk4
            refine ⟨k, hk, ?_⟩
            have ha' := eq_ofNat_abs_of_ipos ha
            have hb' := eq_ofNat_abs_of_ipos hb
            have hd' := eq_ofNat_abs_of_ipos hd
            have he' := eq_ofNat_abs_of_ipos he
            simp only [selList, lp]
            rw [ha', hb', hd', he', hbv', hdv', hev']
            simp only [List.cons.injEq, and_true]
            change Int.ofNat s = Int.ofNat (155 + 4 * k + 1) ∧
              Int.ofNat (s + 1) = Int.ofNat (156 + 4 * k + 1) ∧
              Int.ofNat (s + 2) = Int.ofNat (157 + 4 * k + 1) ∧
              Int.ofNat (s + 3) = Int.ofNat (158 + 4 * k + 1)
            rw [hs]
            rw [show 156 = 155 + 1 from rfl, show 157 = 155 + 2 from rfl,
              show 158 = 155 + 3 from rfl]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, and_true]
          | cons f fs =>
            simp only [isSelClause] at h
            exact Bool.noConfusion h

/-- Boolean inequality is exactly `xor`. -/
theorem bxor_eq_xor (a b : Bool) : bxor a b = xor a b := by
  cases a <;> cases b <;> rfl

/-- The `(-a,-b,-c)` clause of an XOR gadget. -/
theorem satB_xor_nnn (v : Nat → Bool) (a b c : Nat)
    (h : v c = bxor (v a) (v b)) :
    satB v [ln a, ln b, ln c] = true := by
  cases ha : v a <;> cases hb : v b <;> cases hc : v c <;>
    simp only [satB, litB, ln, ha, hb, hc, bxor] at h ⊢
  all_goals first | rfl | cases h

/-- The `(a,b,-c)` clause of an XOR gadget. -/
theorem satB_xor_ppn (v : Nat → Bool) (a b c : Nat)
    (h : v c = bxor (v a) (v b)) :
    satB v [lp a, lp b, ln c] = true := by
  cases ha : v a <;> cases hb : v b <;> cases hc : v c <;>
    simp only [satB, litB, lp, ln, ha, hb, hc, bxor] at h ⊢
  all_goals first | rfl | cases h

/-- The `(a,-b,c)` clause of an XOR gadget. -/
theorem satB_xor_pnp (v : Nat → Bool) (a b c : Nat)
    (h : v c = bxor (v a) (v b)) :
    satB v [lp a, ln b, lp c] = true := by
  cases ha : v a <;> cases hb : v b <;> cases hc : v c <;>
    simp only [satB, litB, lp, ln, ha, hb, hc, bxor] at h ⊢
  all_goals first | rfl | cases h

/-- The `(-a,b,c)` clause of an XOR gadget. -/
theorem satB_xor_npp (v : Nat → Bool) (a b c : Nat)
    (h : v c = bxor (v a) (v b)) :
    satB v [ln a, lp b, lp c] = true := by
  cases ha : v a <;> cases hb : v b <;> cases hc : v c <;>
    simp only [satB, litB, lp, ln, ha, hb, hc, bxor] at h ⊢
  all_goals first | rfl | cases h

/-- Bit `j` of the `x XOR y` auxiliary code. -/
theorem valB_sumAB_bit (x y z w : Nat) (choice : Nat → Nat) {j : Nat} (hj : j < 31) :
    valB x y z w choice (93 + 2 * j) = bxor (x.testBit j) (y.testBit j) := by
  have h94 : 93 < 94 + 2 * j := by
    apply Nat.lt_of_succ_le
    exact Nat.le_add_right 94 (2 * j)
  have hv2 : 94 + 2 * j ≤ 155 := by
    apply Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hj)) 94)
    exact Nat.ble_eq.mp rfl
  have hd : 94 + 2 * j - 94 = 2 * j := by
    exact Nat.add_sub_cancel_left 94 (2 * j)
  have hmod : (2 * j) % 2 = 0 := by
    exact Nat.mul_mod_right 2 j
  have hdiv : (2 * j) / 2 = j := by
    exact Nat.mul_div_cancel_left j (Nat.zero_lt_succ 1)
  simp only [valB, Nat.ble_eq, show 93 + 2 * j + 1 = 94 + 2 * j by
    rw [show 94 = 93 + 1 from rfl, Nat.add_assoc, Nat.add_assoc,
      Nat.add_comm 1 (2 * j)], Nat.not_le_of_gt h94, hv2, hd, hmod, hdiv,
    ite_false, ite_true]
  rfl

end CoverBridge
