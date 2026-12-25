import Research.Zpd.AffineRankMonomialS1HeadFinite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace S1ZeroData

lemma pBoolTrue {P : Prop} [d : Decidable P] : (d.1 = true) ↔ P := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

lemma pBoolFalse {P : Prop} [d : Decidable P] : (d.1 = false) ↔ ¬ P := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

lemma pBoolOfTrue {P : Prop} [d : Decidable P] (h : P) : d.1 = true :=
  (pBoolTrue (P := P)).mpr h

lemma pBoolOfFalse {P : Prop} [d : Decidable P] (h : ¬ P) : d.1 = false :=
  (pBoolFalse (P := P)).mpr h

lemma pBoolElim {P : Prop} [d : Decidable P] (h : d.1 = true) : P :=
  (pBoolTrue (P := P)).mp h
theorem foldl_xor_false_tail (acc : Bool) (f : Nat → Bool) (n k : Nat)
    (h : ∀ j, n ≤ j → j < n + k → f j = false) :
    (List.range (n + k)).foldl (fun a j => a != f j) acc =
      (List.range n).foldl (fun a j => a != f j) acc := by
  induction k generalizing acc with
  | zero => simp only [Nat.add_zero]
  | succ k ih =>
      have hnk : n + (k + 1) = (n + k) + 1 := by rw [Nat.add_assoc]
      rw [hnk, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep : f (n + k) = false := h (n + k) (Nat.le_add_right n k) (by
        rw [hnk]; exact Nat.lt_succ_self (n + k))
      rw [hstep, Bool.bne_false]
      exact ih acc (fun j hj1 hj2 => h j hj1 (Nat.lt_of_lt_of_le hj2 (Nat.le_succ _)))

theorem xorFold_base_eq_range (u v : Nat) (mask : Nat) :
    xorFold (baseVals u v) (litVars mask) =
      (List.range 40).foldl (fun acc j =>
        acc != (mask.testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) false := by
  apply xorFold_litVars
  intro j hj
  have hj40 : j < 40 := hj
  rw [litTrue_base_pos u v hj40]



theorem foldl_range_eq_of_agree (n : Nat) (f g : Bool → Nat → Bool) (init : Bool)
    (h : ∀ j < n, ∀ a, g a j = f a j) :
    (List.range n).foldl g init = (List.range n).foldl f init := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append,
        List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil]
      have hstep : g (List.foldl g init (List.range n)) n =
          f (List.foldl g init (List.range n)) n :=
        h n (Nat.lt_succ_self n) _
      rw [hstep]
      have hih := ih init (fun j hj a => h j (Nat.lt_trans hj (Nat.lt_succ_self n)) a)
      rw [hih]

theorem opt0_eq_parity (u v : Nat) (b : Nat) (hb : b < 2 ^ 20) :
    xorFold (baseVals u v) (litVars (optMask 0 b)) = parityMask u b := by
  rw [xorFold_base_eq_range]
  simp only [optMask, if_true]
  have htail : ∀ j, 20 ≤ j → j < 20 + 20 →
      (b.testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20))) = false := by
    intro j hj1 hj2
    have hbit : b.testBit j = false := by
      have hlt : b < 2 ^ j := Nat.lt_of_lt_of_le hb
        (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hj1)
      exact Nat.testBit_lt_two_pow hlt
    simp only [hbit, Bool.false_and]
  rw [show 40 = 20 + 20 from rfl]
  rw [foldl_xor_false_tail false _ 20 20 htail]
  unfold parityMask
  apply foldl_range_eq_of_agree 20
  intro j hj a
  rw [if_pos hj]
  rw [Bool.and_comm (b.testBit j) (u.testBit j)]

theorem opt1_eq_parity (u v : Nat) (b : Nat) (hb : b < 2 ^ 20) :
    xorFold (baseVals u v) (litVars (optMask 1 b)) = parityMask v b := by
  rw [xorFold_base_eq_range]
  simp only [optMask, Nat.one_ne_zero, if_false, if_true]
  have hsplit : (List.range 40) = (List.range 20) ++ List.map (fun x => 20 + x) (List.range 20) := by
    rw [← List.range_add]
  rw [hsplit, List.foldl_append]
  have hfirstFold : (List.range 20).foldl (fun acc j =>
      acc != ((b <<< 20).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) false = false := by
    have hf : ∀ j, 0 ≤ j → j < 0 + 20 →
        ((b <<< 20).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20))) = false := by
      intro j _ hj
      have hj20 : j < 20 := by simpa only [Nat.zero_add] using hj
      have hbit : (b <<< 20).testBit j = false := by
        rw [Nat.testBit_shiftLeft]
        have hnot : ¬ (j ≥ 20) := Nat.not_le.mpr hj20
        rw [pBoolOfFalse hnot]
        simp only [Bool.false_and]
      simp only [hbit, Bool.false_and]
    have h := foldl_xor_false_tail false (fun j =>
      ((b <<< 20).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) 0 20 hf
    simpa only [List.range_zero, List.foldl_nil] using h
  rw [hfirstFold]
  have htailVal : ∀ x < 20,
      ((b <<< 20).testBit (20 + x) && (if 20 + x < 20 then u.testBit (20 + x) else v.testBit (20 + x - 20))) =
      (b.testBit x && v.testBit x) := by
    intro x hx
    have hnotlt : ¬ (20 + x < 20) := Nat.not_lt.mpr (Nat.le_add_right 20 x)
    rw [if_neg hnotlt]
    have hsub : 20 + x - 20 = x := Nat.add_sub_cancel_left 20 x
    rw [hsub]
    have hbit : (b <<< 20).testBit (20 + x) = b.testBit x := by
      rw [Nat.testBit_shiftLeft]
      have hge : 20 + x ≥ 20 := Nat.le_add_right 20 x
      rw [pBoolOfTrue hge]
      simp only [Bool.true_and]
      exact congrArg b.testBit (Nat.add_sub_cancel_left 20 x)
    rw [hbit]
  have hfold : (List.map (fun x => 20 + x) (List.range 20)).foldl (fun acc j =>
      acc != ((b <<< 20).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) false =
      parityMask v b := by
    rw [List.foldl_map]
    unfold parityMask
    apply foldl_range_eq_of_agree 20
    intro x hx a
    rw [htailVal x hx]
    rw [Bool.and_comm]
  rw [hfold]


theorem foldl_xor_init (val : Nat → Bool) (l : List Nat) (acc : Bool) :
    l.foldl (fun a j => a != val j) acc =
      if acc then !(l.foldl (fun a j => a != val j) false)
      else (l.foldl (fun a j => a != val j) false) := by
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have h1 := ih (acc != val x)
      have h2 := ih (false != val x)
      rw [h1, h2]
      cases acc <;> cases val x <;> cases hh : xs.foldl (fun a j => a != val j) false <;>
        simp only [Bool.false_bne, Bool.true_bne, Bool.bne_false, Bool.bne_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]

theorem opt2_eq_parity (u v : Nat) (b : Nat) (hb : b < 2 ^ 20) :
    xorFold (baseVals u v) (litVars (optMask 2 b)) =
      (parityMask u b != parityMask v b) := by
  rw [xorFold_base_eq_range]
  have h2a : (2 : Nat) ≠ 0 := by norm_num
  have h2b : (2 : Nat) ≠ 1 := by norm_num
  simp only [optMask, h2a, h2b, if_false, if_true]
  have hmask : (b ||| b <<< 20) = (b <<< 20) ||| b := by
    rw [Nat.lor_comm]
  -- use bitwise lor testBit
  have hsplit : (List.range 40) = (List.range 20) ++ List.map (fun x => 20 + x) (List.range 20) := by
    rw [← List.range_add]
  rw [hsplit, List.foldl_append]
  have hfirst : (List.range 20).foldl (fun acc j =>
      acc != ((b ||| (b <<< 20)).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) false =
      parityMask u b := by
    unfold parityMask
    apply foldl_range_eq_of_agree 20
    intro j hj a
    have hbit : (b ||| (b <<< 20)).testBit j = b.testBit j := by
      rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
      have hnot : ¬ (j ≥ 20) := Nat.not_le.mpr hj
      rw [pBoolOfFalse hnot]
      simp only [Bool.false_and, Bool.or_false]
    rw [hbit, if_pos hj]
    rw [Bool.and_comm]
  have htailVal : ∀ x < 20,
      ((b ||| (b <<< 20)).testBit (20 + x) &&
        (if 20 + x < 20 then u.testBit (20 + x) else v.testBit (20 + x - 20))) =
      (b.testBit x && v.testBit x) := by
    intro x hx
    have hnotlt : ¬ (20 + x < 20) := Nat.not_lt.mpr (Nat.le_add_right 20 x)
    rw [if_neg hnotlt]
    have hsub : 20 + x - 20 = x := Nat.add_sub_cancel_left 20 x
    rw [hsub]
    have hbit : (b ||| (b <<< 20)).testBit (20 + x) = b.testBit x := by
      rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
      have hge : 20 + x ≥ 20 := Nat.le_add_right 20 x
      have hb20 : b.testBit (20 + x) = false := by
        have hlt : b < 2 ^ (20 + x) := Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_right 20 x))
        exact Nat.testBit_lt_two_pow hlt
      rw [hb20]
      have hsub2 : 20 + x - 20 = x := Nat.add_sub_cancel_left 20 x
      rw [hsub2]
      rw [pBoolOfTrue hge]
      simp only [Bool.true_and, Bool.false_or]
    rw [hbit]
  have hfold : (List.map (fun x => 20 + x) (List.range 20)).foldl (fun acc j =>
      acc != ((b ||| (b <<< 20)).testBit j && (if j < 20 then u.testBit j else v.testBit (j - 20)))) false =
      parityMask v b := by
    rw [List.foldl_map]
    unfold parityMask
    apply foldl_range_eq_of_agree 20
    intro x hx a
    rw [htailVal x hx, Bool.and_comm]
  rw [hfirst]
  -- goal: foldl over tail from acc (parityMask u b) = parityMask u b != parityMask v b
  rw [foldl_xor_init _ _ (parityMask u b)]
  rw [hfold]
  cases hp : S1ZeroData.parityMask u b <;> cases hv : S1ZeroData.parityMask v b <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.bne_false, Bool.bne_true, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true, true_iff]
end S1ZeroData
