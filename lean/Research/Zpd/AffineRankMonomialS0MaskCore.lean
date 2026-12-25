import Research.Zpd.AffineRankMonomialS0MaskGen

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace S0Mask

open ZpdAffineRank.Monomial.S0Finite
open ZpdAffineRank.Monomial.S0Bits
open S0MaskGen

/-! ## Boolean literal evaluation -/

/-- Truth value of a signed literal under a list of variable values.
At `x = 0` this deliberately agrees with `Sat.Literal.ofInt 0`, so no
nonzero-literal side conditions are needed later. -/
def litTrue (vals : List Bool) (x : Int) : Bool :=
  if x < 0 then !(vals.getD ((-x).toNat - 1) false)
  else vals.getD (x.toNat - 1) false

def clauseOK (vals : List Bool) (c : List Int) : Bool := c.any (litTrue vals)

def clausesOK (vals : List Bool) (cs : List (List Int)) : Bool :=
  cs.all (clauseOK vals)

def litIdx (x : Int) : Nat :=
  if x < 0 then (-x).toNat - 1 else x.toNat - 1

def LitBound (vals : List Bool) (x : Int) : Prop := litIdx x < vals.length

theorem getD_append_left {α : Type} [Inhabited α] {l l' : List α} {i : Nat} {d : α}
    (h : i < l.length) : (l ++ l').getD i d = l.getD i d := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.cons_append, List.getD_cons_succ]
          exact ih (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h)

theorem getD_append_mid {α : Type} [Inhabited α] (l₁ l₂ : List α) (d : α) :
    ∀ {i : Nat}, l₁.length ≤ i → i < l₁.length + l₂.length →
      (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ with
  | nil => intro i _ _; simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons a as ih =>
      intro i h₁ h₂
      cases i with
      | zero => exact absurd h₁ (Nat.not_le.mpr (Nat.succ_pos as.length))
      | succ i =>
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
          have h₁' : as.length ≤ i := Nat.le_of_succ_le_succ h₁
          have h₂'' : i + 1 < (as.length + l₂.length) + 1 := by
            have hh := h₂
            simp only [List.length_cons] at hh
            rw [Nat.add_right_comm as.length 1 l₂.length] at hh
            exact hh
          have h₂' : i < as.length + l₂.length := Nat.lt_of_succ_lt_succ h₂''
          have hsub : i + 1 - (as.length + 1) = i - as.length := Nat.succ_sub_succ i as.length
          rw [hsub]
          exact ih h₁' h₂'

theorem getD_map_range {α : Type} [Inhabited α] (f : Nat → α) (d : α) :
    ∀ (n i : Nat), i < n → ((List.range n).map f).getD i d = f i := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
      intro i hi
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases h : i < n
      · rw [getD_append_left (l := (List.range n).map f)
          (by simp only [List.length_map, List.length_range]; exact h)]
        exact ih i h
      · have hieq : i = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt h)
        rw [hieq]
        rw [getD_append_mid ((List.range n).map f) [f n] d
          (by simp only [List.length_map, List.length_range]; exact Nat.le_refl n)
          (by simp only [List.length_map, List.length_range, List.length_singleton]; exact Nat.lt_succ_self n)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero]

theorem getD_append_right_zero {α : Type} [Inhabited α] {l : List α} {a : α} {rest : List α}
    (d : α) : (l ++ (a :: rest)).getD l.length d = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      exact ih

theorem int_ofNat_pos {k : Nat} (hk : 0 < k) : 0 < Int.ofNat k := Int.natCast_pos.mpr hk

theorem litTrue_ofNat_pos (vals : List Bool) {k : Nat} (hk : 0 < k) :
    litTrue vals (Int.ofNat k) = vals.getD (k - 1) false := by
  unfold litTrue
  have hnot : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
  rw [if_neg hnot]
  have hto : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  rw [hto]

theorem litTrue_neg_ofNat_pos (vals : List Bool) {k : Nat} (hk : 0 < k) :
    litTrue vals (-(Int.ofNat k)) = !(vals.getD (k - 1) false) := by
  unfold litTrue
  have hneg : -(Int.ofNat k) < 0 := by
    rw [← Int.neg_pos, Int.neg_neg]
    exact Int.natCast_pos.mpr hk
  rw [if_pos hneg, Int.neg_neg]
  have hto : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  rw [hto]

theorem litTrue_neg_pos (vals : List Bool) {x : Int} (hx : 0 < x) :
    litTrue vals (-x) = !(litTrue vals x) := by
  unfold litTrue
  have hneg : -x < 0 := by
    rw [← Int.neg_pos, Int.neg_neg]
    exact hx
  have hxnot : ¬ (x < 0) := Int.not_lt.mpr (le_of_lt hx)
  rw [if_pos hneg, if_neg hxnot, Int.neg_neg]

theorem litTrue_append_of_bound {vals extra : List Bool} {x : Int}
    (h : litIdx x < vals.length) :
    litTrue (vals ++ extra) x = litTrue vals x := by
  unfold litTrue
  by_cases hx : x < 0
  · rw [if_pos hx, if_pos hx]
    rw [getD_append_left]
    unfold litIdx at h; rw [if_pos hx] at h; exact h
  · rw [if_neg hx, if_neg hx]
    rw [getD_append_left]
    unfold litIdx at h; rw [if_neg hx] at h; exact h

theorem clauseOK_append_of_bounds {vals extra : List Bool} {c : List Int}
    (h : ∀ x ∈ c, litIdx x < vals.length) :
    clauseOK (vals ++ extra) c = clauseOK vals c := by
  unfold clauseOK
  induction c with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons]
      rw [litTrue_append_of_bound (h x (by simp only [List.mem_cons, true_or]))]
      rw [ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy))]

theorem all_clauseOK_mono_append {vals extra : List Bool} {cs : List (List Int)}
    (hb : ∀ c ∈ cs, ∀ x ∈ c, litIdx x < vals.length)
    (h : cs.all (clauseOK vals) = true) :
    cs.all (clauseOK (vals ++ extra)) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  rw [clauseOK_append_of_bounds (hb c hc)]
  exact h c hc

theorem LitBound_mono_append {vals extra : List Bool} {x : Int}
    (h : LitBound vals x) : LitBound (vals ++ extra) x := by
  unfold LitBound at h ⊢
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right vals.length extra.length)

theorem LitBound_neg_of_pos {vals : List Bool} {x : Int} (hx : 0 < x) :
    LitBound vals (-x) ↔ LitBound vals x := by
  unfold LitBound litIdx
  have hneg : -x < 0 := by
    rw [← Int.neg_pos, Int.neg_neg]
    exact hx
  have hxnot : ¬ (x < 0) := Int.not_lt.mpr (le_of_lt hx)
  rw [if_pos hneg, Int.neg_neg, if_neg hxnot]

theorem LitBound_ofNat_pos {vals : List Bool} {k : Nat} (hk : 0 < k) :
    LitBound vals (Int.ofNat k) ↔ k - 1 < vals.length := by
  unfold LitBound litIdx
  have hnot : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
  rw [if_neg hnot]
  have hto : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  rw [hto]

theorem LitBound_neg_ofNat_pos {vals : List Bool} {k : Nat} (hk : 0 < k) :
    LitBound vals (-(Int.ofNat k)) ↔ k - 1 < vals.length := by
  unfold LitBound litIdx
  have hneg : -(Int.ofNat k) < 0 := by
    rw [← Int.neg_pos, Int.neg_neg]
    exact Int.natCast_pos.mpr hk
  rw [if_pos hneg, Int.neg_neg]
  have hto : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  rw [hto]

theorem litTrue_append_self_index (vals : List Bool) (a : Bool) (rest : List Bool) :
    litTrue (vals ++ (a :: rest)) (Int.ofNat (vals.length + 1)) = a := by
  rw [litTrue_ofNat_pos _ (Nat.succ_pos vals.length)]
  have hidx : vals.length + 1 - 1 = vals.length := Nat.succ_sub_one vals.length
  rw [hidx]
  exact getD_append_right_zero false

theorem xor4_clauseOK (vals : List Bool) (a b z : Int)
    (ha : 0 < a) (hb : 0 < b) (hzpos : 0 < z)
    (hz : litTrue vals z = (litTrue vals a != litTrue vals b)) :
    (xor4 a b z).all (clauseOK vals) = true := by
  have hna : litTrue vals (-a) = !(litTrue vals a) := litTrue_neg_pos vals ha
  have hnb : litTrue vals (-b) = !(litTrue vals b) := litTrue_neg_pos vals hb
  have hnz : litTrue vals (-z) = !(litTrue vals z) := litTrue_neg_pos vals hzpos
  cases hA : litTrue vals a <;> cases hB : litTrue vals b <;>
    simp only [xor4, clauseOK, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      Bool.and_true, Bool.or_false, hA, hB, hz, hna, hnb, hnz,
      Bool.not_false, Bool.not_true, Bool.bne_false, Bool.bne_true,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.or_false,
      Bool.and_true, Bool.and_false, Bool.false_and]

/-! ## Parity (xor) fold and its relation to `dotBit` -/

def xorL (bs : List Bool) : Bool := bs.foldl (fun acc b => acc ^^ b) false

theorem foldl_xor_eq (l : List Bool) (x : Bool) :
    l.foldl (fun acc b => acc ^^ b) x = (x ^^ xorL l) := by
  induction l generalizing x with
  | nil => simp only [List.foldl_nil, xorL, List.foldl_nil, Bool.xor_false]
  | cons b bs ih =>
      unfold xorL
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (x ^^ b), ih b]
      exact Bool.xor_assoc x b (xorL bs)

theorem xorL_cons (b : Bool) (bs : List Bool) :
    xorL (b :: bs) = (b ^^ xorL bs) := by
  unfold xorL
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_eq bs b

theorem xorL_single (b : Bool) : xorL [b] = b := by
  rw [xorL_cons, xorL]
  simp only [List.foldl_nil, Bool.xor_false]

theorem xorL_append (l1 l2 : List Bool) :
    xorL (l1 ++ l2) = (xorL l1 ^^ xorL l2) := by
  unfold xorL
  rw [List.foldl_append]
  exact foldl_xor_eq l2 (xorL l1)

theorem xorBits_eq_xorL (a : Nat) (n : Nat) :
    xorBits a n = xorL ((List.range n).map (fun j => a.testBit j)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [xorBits]
      rw [ih (a >>> 1), List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      rw [xorL_cons]
      congr 1
      apply congrArg xorL
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]

theorem xorL_and_filter (A B : Nat → Bool) : ∀ (l : List Nat),
    xorL (l.map (fun j => (A j && B j))) = xorL ((l.filter A).map B) := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : A a = true
      · simp only [List.map_cons, List.filter_cons, h, if_true, Bool.true_and]
        rw [xorL_cons, xorL_cons, ih]
      · have hf : A a = false := Bool.eq_false_iff.mpr h
        simp only [List.map_cons, List.filter_cons, hf, Bool.false_eq_true, if_false,
          Bool.false_and]
        rw [xorL_cons, Bool.false_xor]
        exact ih

theorem dotBit_eq_maskParity (u x : Nat) :
    dotBit u x = xorL ((maskBits u).map (fun j => x.testBit j)) := by
  unfold dotBit
  rw [xorBits_eq_xorL (u &&& x) 20]
  have hmap : (List.range 20).map (fun j => (u &&& x).testBit j) =
      (List.range 20).map (fun j => (u.testBit j && x.testBit j)) := by
    apply List.map_congr_left
    intro j hj
    rw [Nat.testBit_and]
  rw [hmap]
  unfold maskBits
  rw [xorL_and_filter (fun j => u.testBit j) (fun j => x.testBit j) (List.range 20)]

/-! ## List helpers for any/all over maps and flatMaps -/

theorem all_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).all p = l.all (fun x => (f x).all p) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.all_append, List.all_cons, ih]

theorem any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons]
      rw [h a (by simp only [List.mem_cons, true_or])]
      rw [ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))]

theorem all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons]
      rw [h a (by simp only [List.mem_cons, true_or])]
      rw [ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))]

/-! ## Base value list: bits of a, b, c and the D-gate outputs -/

def baseVals (a b c : Nat) : List Bool :=
  (((List.range 20).map (fun j => a.testBit j) ++
    (List.range 20).map (fun j => b.testBit j)) ++
   (List.range 20).map (fun j => c.testBit j)) ++
  (List.range 20).flatMap (fun j =>
    let x := (a.testBit j != b.testBit j)
    [x, x != c.testBit j])

theorem flatMap_pair_length (f g : Nat → Bool) (n : Nat) :
    ((List.range n).flatMap (fun k => [f k, g k])).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_cons, List.length_nil, ih]
      rw [Nat.mul_add, Nat.mul_one]

theorem flatMap_pair_getD_even (f g : Nat → Bool) :
    ∀ (n j : Nat), j < n →
      ((List.range n).flatMap (fun k => [f k, g k])).getD (2 * j) false = f j := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
      intro j hj
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen : ((List.range n).flatMap (fun k => [f k, g k])).length = 2 * n :=
        flatMap_pair_length f g n
      by_cases hlt : j < n
      · rw [getD_append_left (l := (List.range n).flatMap (fun k => [f k, g k]))
          (by rw [hlen]; linarith)]
        exact ih j hlt
      · have hjeq : j = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hlt)
        rw [hjeq]
        rw [getD_append_mid ((List.range n).flatMap (fun k => [f k, g k])) [f n, g n] false
          (by rw [hlen])
          (by rw [hlen]; simp only [List.length_cons, List.length_nil]; linarith)]
        rw [hlen, Nat.sub_self]
        simp only [List.getD_cons_zero]

theorem flatMap_pair_getD_odd (f g : Nat → Bool) :
    ∀ (n j : Nat), j < n →
      ((List.range n).flatMap (fun k => [f k, g k])).getD (2 * j + 1) false = g j := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
      intro j hj
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen : ((List.range n).flatMap (fun k => [f k, g k])).length = 2 * n :=
        flatMap_pair_length f g n
      by_cases hlt : j < n
      · rw [getD_append_left (l := (List.range n).flatMap (fun k => [f k, g k]))
          (by rw [hlen]; linarith)]
        exact ih j hlt
      · have hjeq : j = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hlt)
        rw [hjeq]
        rw [getD_append_mid ((List.range n).flatMap (fun k => [f k, g k])) [f n, g n] false
          (by rw [hlen]; linarith)
          (by rw [hlen]; simp only [List.length_cons, List.length_nil]; linarith)]
        have hsub : 2 * n + 1 - 2 * n = 1 := Nat.add_sub_cancel_left (2 * n) 1
        rw [hlen, hsub]
        rw [show (1 : Nat) = 0 + 1 by rfl, List.getD_cons_succ, List.getD_cons_zero]

theorem baseVals_length (a b c : Nat) : (baseVals a b c).length = 100 := by
  simp only [baseVals, List.length_append, List.length_map, List.length_range,
    flatMap_pair_length]

theorem range_map_length (f : Nat → Bool) : ((List.range 20).map f).length = 20 := by
  simp only [List.length_map, List.length_range]

theorem baseVals_getD_A (a b c : Nat) {i : Nat} (hi : i < 20) :
    (baseVals a b c).getD i false = a.testBit i := by
  unfold baseVals
  rw [getD_append_left (l := ((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j))
    (by simp only [List.length_append, range_map_length]; linarith)]
  rw [getD_append_left (l := (List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j))
    (by simp only [List.length_append, range_map_length]; linarith)]
  rw [getD_append_left (l := (List.range 20).map (fun j => a.testBit j))
    (by simp only [range_map_length]; exact hi)]
  exact getD_map_range _ false 20 i hi

theorem baseVals_getD_B (a b c : Nat) {i : Nat} (hi20 : 20 ≤ i) (hi40 : i < 40) :
    (baseVals a b c).getD i false = b.testBit (i - 20) := by
  unfold baseVals
  rw [getD_append_left (l := ((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j))
    (by simp only [List.length_append, range_map_length]; linarith)]
  rw [getD_append_left (l := (List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j))
    (by simp only [List.length_append, range_map_length]; linarith)]
  rw [getD_append_mid ((List.range 20).map (fun j => a.testBit j))
      ((List.range 20).map (fun j => b.testBit j)) false
      (by simp only [range_map_length]; exact hi20)
      (by simp only [range_map_length]; exact hi40)]
  exact getD_map_range _ false 20 (i - 20)
    (Nat.sub_lt_left_of_lt_add hi20 (by linarith))

theorem baseVals_getD_C (a b c : Nat) {i : Nat} (hi40 : 40 ≤ i) (hi60 : i < 60) :
    (baseVals a b c).getD i false = c.testBit (i - 40) := by
  unfold baseVals
  rw [getD_append_left (l := ((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j))
    (by simp only [List.length_append, range_map_length]; linarith)]
  rw [getD_append_mid ((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j))
      ((List.range 20).map (fun j => c.testBit j)) false
      (by simp only [List.length_append, range_map_length]; linarith)
      (by simp only [List.length_append, range_map_length]; linarith)]
  rw [show i - (20 + 20) = i - 40 by rfl]
  exact getD_map_range _ false 20 (i - 40)
    (Nat.sub_lt_left_of_lt_add hi40 (by linarith))

theorem baseVals_getD_T (a b c : Nat) {j : Nat} (hj : j < 20) :
    (baseVals a b c).getD (60 + 2 * j) false = (a.testBit j != b.testBit j) := by
  unfold baseVals
  rw [getD_append_mid (((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j))
      ((List.range 20).flatMap (fun j =>
          let x := (a.testBit j != b.testBit j)
          [x, x != c.testBit j])) false
      (by simp only [List.length_append, range_map_length]; linarith)
      (by simp only [List.length_append, range_map_length, flatMap_pair_length]; linarith)]
  have hsub : 60 + 2 * j - (((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j)).length = 2 * j := by
    simp only [List.length_append, range_map_length]
    rw [Nat.add_comm 60 (2 * j), Nat.add_sub_cancel]
  rw [hsub]
  exact flatMap_pair_getD_even (fun j => (a.testBit j != b.testBit j))
    (fun j => (a.testBit j != b.testBit j) != c.testBit j) 20 j hj

theorem baseVals_getD_D (a b c : Nat) {j : Nat} (hj : j < 20) :
    (baseVals a b c).getD (61 + 2 * j) false =
      ((a.testBit j != b.testBit j) != c.testBit j) := by
  unfold baseVals
  rw [getD_append_mid (((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j))
      ((List.range 20).flatMap (fun j =>
          let x := (a.testBit j != b.testBit j)
          [x, x != c.testBit j])) false
      (by simp only [List.length_append, range_map_length]; linarith)
      (by simp only [List.length_append, range_map_length, flatMap_pair_length]; linarith)]
  have hsub : 61 + 2 * j - (((List.range 20).map (fun j => a.testBit j) ++
      (List.range 20).map (fun j => b.testBit j)) ++
      (List.range 20).map (fun j => c.testBit j)).length = 2 * j + 1 := by
    simp only [List.length_append, range_map_length]
    have h1 : 61 + 2 * j = (2 * j + 1) + 60 := by linarith
    rw [h1, Nat.add_sub_cancel]
  rw [hsub]
  exact flatMap_pair_getD_odd (fun j => (a.testBit j != b.testBit j))
    (fun j => (a.testBit j != b.testBit j) != c.testBit j) 20 j hj

theorem litTrue_base_A {a b c : Nat} {rest : List Bool} {j : Nat} (hj : j < 20) :
    litTrue (baseVals a b c ++ rest) (Int.ofNat (j + 1)) = a.testBit j := by
  rw [litTrue_ofNat_pos _ (Nat.succ_pos j)]
  rw [show j + 1 - 1 = j by rfl]
  rw [getD_append_left (l := baseVals a b c)]
  · exact baseVals_getD_A a b c hj
  · rw [baseVals_length]; linarith

theorem litTrue_base_B {a b c : Nat} {rest : List Bool} {j : Nat} (hj : j < 20) :
    litTrue (baseVals a b c ++ rest) (Int.ofNat (j + 21)) = b.testBit j := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  rw [show j + 21 - 1 = j + 20 by rfl]
  rw [getD_append_left (l := baseVals a b c)]
  · rw [baseVals_getD_B a b c (by linarith) (by linarith)]
    congr 1
  · rw [baseVals_length]; linarith

theorem litTrue_base_C {a b c : Nat} {rest : List Bool} {j : Nat} (hj : j < 20) :
    litTrue (baseVals a b c ++ rest) (Int.ofNat (j + 41)) = c.testBit j := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  rw [show j + 41 - 1 = j + 40 by rfl]
  rw [getD_append_left (l := baseVals a b c)]
  · rw [baseVals_getD_C a b c (by linarith) (by linarith)]
    congr 1
  · rw [baseVals_length]; linarith

theorem litTrue_base_T {a b c : Nat} {rest : List Bool} {j : Nat} (hj : j < 20) :
    litTrue (baseVals a b c ++ rest) (Int.ofNat (61 + 2 * j)) =
      (a.testBit j != b.testBit j) := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  have hsub : 61 + 2 * j - 1 = 60 + 2 * j := by
    rw [Nat.add_comm 61 (2 * j), Nat.add_sub_assoc (by norm_num : 1 ≤ 61)]
    norm_num
    exact Nat.add_comm _ _
  rw [hsub]
  rw [getD_append_left (l := baseVals a b c)]
  · exact baseVals_getD_T a b c hj
  · rw [baseVals_length]; linarith

theorem litTrue_base_D {a b c : Nat} {rest : List Bool} {j : Nat} (hj : j < 20) :
    litTrue (baseVals a b c ++ rest) (Int.ofNat (62 + 2 * j)) =
      ((a.testBit j != b.testBit j) != c.testBit j) := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  have hsub : 62 + 2 * j - 1 = 61 + 2 * j := by
    rw [Nat.add_comm 62 (2 * j), Nat.add_sub_assoc (by norm_num : 1 ≤ 62)]
    norm_num
    exact Nat.add_comm _ _
  rw [hsub]
  rw [getD_append_left (l := baseVals a b c)]
  · exact baseVals_getD_D a b c hj
  · rw [baseVals_length]; linarith

/-! ## Base clauses: D-gate xor clauses and nonzero clauses -/

theorem dClauses_clauseOK (a b c : Nat) (rest : List Bool) :
    dClauses.all (clauseOK (baseVals a b c ++ rest)) = true := by
  unfold dClauses
  rw [all_flatMap]
  rw [List.all_eq_true]
  intro j hj
  have hj20 : j < 20 := List.mem_range.mp hj
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · apply xor4_clauseOK
    · exact Int.natCast_pos.mpr (Nat.succ_pos j)
    · exact Int.natCast_pos.mpr (by linarith)
    · exact Int.natCast_pos.mpr (by linarith)
    · rw [litTrue_base_T (rest := rest) hj20, litTrue_base_A (rest := rest) hj20,
        litTrue_base_B (rest := rest) hj20]
  · apply xor4_clauseOK
    · exact Int.natCast_pos.mpr (by linarith)
    · exact Int.natCast_pos.mpr (by linarith)
    · exact Int.natCast_pos.mpr (by linarith)
    · rw [litTrue_base_D (rest := rest) hj20, litTrue_base_T (rest := rest) hj20,
        litTrue_base_C (rest := rest) hj20]

theorem exists_testBit_true_of_ne_zero_lt {a : Nat} (ha0 : a ≠ 0) (hlt : a < 2^20) :
    ∃ j < 20, a.testBit j = true := by
  by_contra h
  have hall : ∀ j < 20, a.testBit j = false := by
    intro j hj
    cases hb : a.testBit j with
    | false => rfl
    | true => exact absurd ⟨j, hj, hb⟩ h
  apply ha0
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < 20
  · exact hall i hi
  · have hge : 20 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2^20 ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hge
    exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hpow)

theorem clauseOK_litRange_of_map {vals : List Bool} {off : Nat} {f : Nat → Bool}
    (h : ∀ j < 20, litTrue vals (Int.ofNat (j + off)) = f j) :
    clauseOK vals (litRange off) = (List.range 20).any f := by
  unfold clauseOK litRange
  rw [List.any_map]
  apply any_congr
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem clauseOK_dLits {vals : List Bool} {f : Nat → Bool}
    (h : ∀ j < 20, litTrue vals (Int.ofNat (62 + 2 * j)) = f j) :
    clauseOK vals dLits = (List.range 20).any f := by
  unfold clauseOK dLits
  rw [List.any_map]
  apply any_congr
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem testBit_xor3 (a b c : Nat) (j : Nat) :
    (a ^^^ b ^^^ c).testBit j = ((a.testBit j != b.testBit j) != c.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_xor]

theorem nonZeroClauses_clauseOK (a b c d : Nat) (rest : List Bool)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20)
    (hd : d = a ^^^ b ^^^ c) (hd0 : d ≠ 0) (hdlt : d < 2^20) :
    ([litRange 1, litRange 21, litRange 41, dLits]).all
      (clauseOK (baseVals a b c ++ rest)) = true := by
  have hA : clauseOK (baseVals a b c ++ rest) (litRange 1) = true := by
    rw [clauseOK_litRange_of_map (f := fun j => a.testBit j)
      (fun j hj => litTrue_base_A (rest := rest) hj)]
    rw [List.any_eq_true]
    obtain ⟨j, hj, hb⟩ := exists_testBit_true_of_ne_zero_lt ha0 halt
    exact ⟨j, List.mem_range.mpr hj, hb⟩
  have hB : clauseOK (baseVals a b c ++ rest) (litRange 21) = true := by
    rw [clauseOK_litRange_of_map (f := fun j => b.testBit j)
      (fun j hj => litTrue_base_B (rest := rest) hj)]
    rw [List.any_eq_true]
    obtain ⟨j, hj, hb⟩ := exists_testBit_true_of_ne_zero_lt hb0 hblt
    exact ⟨j, List.mem_range.mpr hj, hb⟩
  have hC : clauseOK (baseVals a b c ++ rest) (litRange 41) = true := by
    rw [clauseOK_litRange_of_map (f := fun j => c.testBit j)
      (fun j hj => litTrue_base_C (rest := rest) hj)]
    rw [List.any_eq_true]
    obtain ⟨j, hj, hb⟩ := exists_testBit_true_of_ne_zero_lt hc0 hclt
    exact ⟨j, List.mem_range.mpr hj, hb⟩
  have hD : clauseOK (baseVals a b c ++ rest) dLits = true := by
    rw [clauseOK_dLits (f := fun j => ((a.testBit j != b.testBit j) != c.testBit j))
      (fun j hj => litTrue_base_D (rest := rest) hj)]
    rw [List.any_eq_true]
    obtain ⟨j, hj, hb⟩ := exists_testBit_true_of_ne_zero_lt hd0 hdlt
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    rw [← testBit_xor3 a b c j, ← hd]
    exact hb
  rw [List.all_cons, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨hA, hB, hC, hD⟩


/-! ## Comparator values and soundness -/

/-- `hiEq x y m`: the top `m` bits (positions `19, 18, ..., 20-m`) of `x` and `y`
agree. -/
def hiEq (x y : Nat) (m : Nat) : Bool :=
  (List.range m).all (fun t => (x.testBit (19 - t) == y.testBit (19 - t)))

def cmpVals (x y : Nat) : List Bool := (List.range 20).map (fun m => hiEq x y m)

theorem cmpVals_length (x y : Nat) : (cmpVals x y).length = 20 := by
  unfold cmpVals
  simp only [List.length_map, List.length_range]

theorem hiEq_zero (x y : Nat) : hiEq x y 0 = true := rfl

theorem hiEq_succ (x y m : Nat) :
    hiEq x y (m + 1) = (hiEq x y m && (x.testBit (19 - m) == y.testBit (19 - m))) := by
  unfold hiEq
  rw [List.range_succ, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]

theorem hiEq_lt (x y m : Nat) (h : hiEq x y m = true) :
    ∀ t < m, x.testBit (19 - t) = y.testBit (19 - t) := by
  intro t ht
  unfold hiEq at h
  have h' := (List.all_eq_true.mp h) t (List.mem_range.mpr ht)
  cases hx : x.testBit (19 - t) <;> cases hy : y.testBit (19 - t) <;>
    rw [hx, hy] at h'
  all_goals first
    | rfl
    | exact h'
    | exact h'.symm
    | cases h'

theorem hiEq_no_gt {x y : Nat} (hxy : x ≤ y) (hxlt : x < 2^20) (hylt : y < 2^20)
    {m : Nat} (hm : m < 20) (h : hiEq x y m = true) :
    ¬ (x.testBit (19 - m) = true ∧ y.testBit (19 - m) = false) := by
  intro ⟨hx, hy⟩
  have hlt : y < x := Nat.lt_of_testBit (19 - m) hy hx (by
    intro j hj
    by_cases hj20 : j < 20
    · have ht : 19 - j < m := by
        have hgt : 19 - m < j := hj
        have h1 : 19 < j + m := (Nat.sub_lt_iff_lt_add (by linarith : m ≤ 19)).mp hgt
        rw [Nat.sub_lt_iff_lt_add (by linarith : j ≤ 19)]
        linarith
      have heq19 : 19 - (19 - j) = j := Nat.sub_sub_self (by linarith)
      have hres := hiEq_lt x y m h (19 - j) ht
      rw [heq19] at hres
      exact hres.symm
    · have hge : 20 ≤ j := Nat.le_of_not_lt hj20
      have hpow : 2^20 ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hge
      rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hxlt hpow),
          Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hylt hpow)])
  exact absurd hxy (Nat.not_le.mpr hlt)

theorem clauseOK_c3 (vals : List Bool) {a b c : Int}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    clauseOK vals [-a, -b, c] =
      (!(litTrue vals a) || !(litTrue vals b) || litTrue vals c) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
  rw [litTrue_neg_pos vals ha, litTrue_neg_pos vals hb]

theorem clauseOK_c4_nnnp (vals : List Bool) {a b c d : Int}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    clauseOK vals [-a, -b, -c, d] =
      (!(litTrue vals a) || !(litTrue vals b) ||
        !(litTrue vals c) || litTrue vals d) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
  rw [litTrue_neg_pos vals ha, litTrue_neg_pos vals hb, litTrue_neg_pos vals hc]

theorem clauseOK_c4_nppp (vals : List Bool) {a b c d : Int}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    clauseOK vals [-a, b, c, d] =
      (!(litTrue vals a) || litTrue vals b ||
        litTrue vals c || litTrue vals d) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
  rw [litTrue_neg_pos vals ha]

theorem bool_clause2 (a b c : Bool) :
    (!a || !b || !c || (a && (b == c))) = true := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_clause3 (a b c : Bool) :
    (!a || b || c || (a && (b == c))) = true := by
  cases a <;> cases b <;> cases c <;> rfl

theorem litTrue_cmp_new {vals : List Bool} {x y : Nat} {v m : Nat}
    (hv : v = vals.length) (hm : m < 20) :
    litTrue (vals ++ cmpVals x y) (Int.ofNat (v + 1 + m)) = hiEq x y m := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  have hsub : v + 1 + m - 1 = v + m := by
    have h1 : v + 1 + m = v + m + 1 := by linarith
    rw [h1, Nat.add_sub_cancel]
  rw [hsub]
  rw [getD_append_mid vals (cmpVals x y) false
    (by rw [hv]; linarith)
    (by rw [hv, cmpVals_length]; linarith)]
  have hsub2 : v + m - vals.length = m := by
    rw [hv, Nat.add_sub_cancel_left]
  rw [hsub2]
  unfold cmpVals
  exact getD_map_range _ false 20 m hm

theorem ltGroup_clauseOK
    (xb yb : List Int) (x y : Nat) (vals : List Bool) (v : Nat)
    (hv : v = vals.length)
    (hxb : ∀ j < 20, litTrue vals (xb.getD j 0) = x.testBit j)
    (hyb : ∀ j < 20, litTrue vals (yb.getD j 0) = y.testBit j)
    (hxbnd : ∀ j < 20, LitBound vals (xb.getD j 0))
    (hybnd : ∀ j < 20, LitBound vals (yb.getD j 0))
    (hxbpos : ∀ j < 20, 0 < xb.getD j 0)
    (hybpos : ∀ j < 20, 0 < yb.getD j 0)
    (hxy : x ≤ y) (hxlt : x < 2^20) (hylt : y < 2^20) :
    (ltGroup xb yb v).1.all (clauseOK (vals ++ cmpVals x y)) = true := by
  set vals' := vals ++ cmpVals x y with hvals'
  have hnew : ∀ m < 20, litTrue vals' (Int.ofNat (v + 1 + m)) = hiEq x y m :=
    fun m hm => litTrue_cmp_new (vals := vals) (x := x) (y := y) hv hm
  have holdX : ∀ j < 20, litTrue vals' (xb.getD j 0) = x.testBit j := by
    intro j hj
    rw [litTrue_append_of_bound (hxbnd j hj)]
    exact hxb j hj
  have holdY : ∀ j < 20, litTrue vals' (yb.getD j 0) = y.testBit j := by
    intro j hj
    rw [litTrue_append_of_bound (hybnd j hj)]
    exact hyb j hj
  unfold ltGroup
  rw [List.all_cons, List.all_append, Bool.and_eq_true]
  constructor
  · unfold clauseOK
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hnew 0 (by norm_num), hiEq_zero]
  · rw [Bool.and_eq_true]
    constructor
    · rw [all_flatMap, List.all_eq_true]
      intro k hk
      have hk19 : k < 19 := List.mem_range.mp hk
      have hi20 : 19 - k < 20 := Nat.lt_succ_of_le (Nat.sub_le 19 k)
      have hcur : litTrue vals' (Int.ofNat (v + 1 + k)) = hiEq x y k :=
        hnew k (by linarith)
      have hnxt : litTrue vals' (Int.ofNat (v + 2 + k)) = hiEq x y (k + 1) := by
        have hk1 : k + 1 < 20 := by linarith
        have h := hnew (k + 1) hk1
        rw [show v + 1 + (k + 1) = v + 2 + k by linarith] at h
        exact h
      have hpc : 0 < Int.ofNat (v + 1 + k) := int_ofNat_pos (by linarith)
      have hpn : 0 < Int.ofNat (v + 2 + k) := int_ofNat_pos (by linarith)
      rw [List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [clauseOK_c3 vals' (a := Int.ofNat (v + 1 + k)) (b := xb.getD (19 - k) 0)
          (c := yb.getD (19 - k) 0) hpc (hxbpos (19 - k) hi20) (hybpos (19 - k) hi20)]
        rw [hcur, holdX (19 - k) hi20, holdY (19 - k) hi20]
        by_cases hc : hiEq x y k = true
        · rw [hc]
          simp only [Bool.not_true, Bool.false_or]
          by_cases hx : x.testBit (19 - k) = true
          · have hyv : y.testBit (19 - k) = true := by
              by_contra hy
              exact hiEq_no_gt hxy hxlt hylt (m := k) (by linarith) hc
                ⟨hx, Bool.eq_false_iff.mpr hy⟩
            rw [hx, hyv]
            rfl
          · rw [Bool.eq_false_iff.mpr hx]
            simp only [Bool.not_false, Bool.true_or]
        · rw [Bool.eq_false_iff.mpr hc]
          simp only [Bool.not_false, Bool.true_or]
      · rw [clauseOK_c4_nnnp vals' (a := Int.ofNat (v + 1 + k)) (b := xb.getD (19 - k) 0)
          (c := yb.getD (19 - k) 0) (d := Int.ofNat (v + 2 + k))
          hpc (hxbpos (19 - k) hi20) (hybpos (19 - k) hi20) hpn]
        rw [hcur, hnxt, holdX (19 - k) hi20, holdY (19 - k) hi20, hiEq_succ]
        exact bool_clause2 (hiEq x y k) (x.testBit (19 - k)) (y.testBit (19 - k))
      · rw [clauseOK_c4_nppp vals' (a := Int.ofNat (v + 1 + k)) (b := xb.getD (19 - k) 0)
          (c := yb.getD (19 - k) 0) (d := Int.ofNat (v + 2 + k))
          hpc (hxbpos (19 - k) hi20) (hybpos (19 - k) hi20) hpn]
        rw [hcur, hnxt, holdX (19 - k) hi20, holdY (19 - k) hi20, hiEq_succ]
        exact bool_clause3 (hiEq x y k) (x.testBit (19 - k)) (y.testBit (19 - k))
    · rw [List.all_cons, List.all_nil, Bool.and_true]
      have h0i : 0 < 20 := by norm_num
      have hcur : litTrue vals' (Int.ofNat (v + 20)) = hiEq x y 19 := by
        have h := hnew 19 (by norm_num)
        rw [show v + 1 + 19 = v + 20 by linarith] at h
        exact h
      rw [clauseOK_c3 vals' (a := Int.ofNat (v + 20)) (b := xb.getD 0 0) (c := yb.getD 0 0)
        (int_ofNat_pos (by linarith)) (hxbpos 0 h0i) (hybpos 0 h0i)]
      rw [hcur, holdX 0 h0i, holdY 0 h0i]
      by_cases hc : hiEq x y 19 = true
      · rw [hc]
        simp only [Bool.not_true, Bool.false_or]
        by_cases hx : x.testBit 0 = true
        · have hyv : y.testBit 0 = true := by
            by_contra hy
            exact hiEq_no_gt hxy hxlt hylt (m := 19) (by norm_num) hc
              ⟨hx, Bool.eq_false_iff.mpr hy⟩
          rw [hx, hyv]
          rfl
        · rw [Bool.eq_false_iff.mpr hx]
          simp only [Bool.not_false, Bool.true_or]
      · rw [Bool.eq_false_iff.mpr hc]
        simp only [Bool.not_false, Bool.true_or]

/-! ## XOR chain soundness -/

def chainValsAux (cur : Bool) : List Bool → List Bool
  | [] => []
  | b :: rest => let z := cur ^^ b; z :: chainValsAux z rest

theorem chainValsAux_length (cur : Bool) (bs : List Bool) :
    (chainValsAux cur bs).length = bs.length := by
  induction bs generalizing cur with
  | nil => rfl
  | cons b rest ih =>
      simp only [chainValsAux, List.length_cons, ih]

theorem xorL_cons_two (a b : Bool) (rest : List Bool) :
    xorL (a :: b :: rest) = xorL ((a ^^ b) :: rest) := by
  unfold xorL
  simp only [List.foldl_cons, Bool.false_xor, Bool.xor_assoc]

theorem litTrue_append_new (vals : List Bool) (b : Bool) :
    litTrue (vals ++ [b]) (Int.ofNat (vals.length + 1)) = b := by
  rw [litTrue_ofNat_pos _ (Nat.succ_pos vals.length)]
  have hsub : vals.length + 1 - 1 = vals.length := Nat.succ_sub_one vals.length
  rw [hsub]
  have h : vals ++ [b] = vals ++ (b :: []) := rfl
  rw [h]
  exact getD_append_right_zero false

theorem encodeChainAux_spec :
    ∀ (xs : List Int) (cur : Int) (v : Nat) (pre : List Bool),
      v = pre.length →
      0 < cur → LitBound pre cur →
      (∀ x ∈ xs, 0 < x ∧ LitBound pre x) →
      let r := encodeChainAux cur xs v
      let vals := pre ++ chainValsAux (litTrue pre cur) (xs.map (litTrue pre))
      r.1.all (clauseOK vals) = true ∧
      0 < r.2.2 ∧ LitBound vals r.2.2 ∧
      litTrue vals r.2.2 = xorL (litTrue pre cur :: xs.map (litTrue pre)) ∧
      r.2.1 = v + xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro cur v pre hv hcurpos hcurb _
      simp only [encodeChainAux, List.map_nil, chainValsAux, List.append_nil]
      refine ⟨rfl, hcurpos, hcurb, ?_, ?_⟩
      · rw [xorL_single]
      · rw [List.length_nil, Nat.add_zero]
  | cons l ls ih =>
      intro cur v pre hv hcurpos hcurb hxs
      have hl := hxs l (by simp only [List.mem_cons, true_or])
      have hls : ∀ x ∈ ls, 0 < x ∧ LitBound pre x :=
        fun x hx => hxs x (by simp only [List.mem_cons]; exact Or.inr hx)
      set z : Int := Int.ofNat (v + 1) with hz
      set zval : Bool := litTrue pre cur ^^ litTrue pre l with hzval
      set preA : List Bool := pre ++ [zval] with hpreA
      have hzpos : 0 < z := int_ofNat_pos (by linarith)
      have hzvalLit : litTrue preA z = zval := by
        have hlen : pre.length + 1 = (pre ++ [zval]).length := by
          simp only [List.length_append, List.length_singleton]
        rw [hz, hpreA]
        have h := litTrue_append_new pre zval
        rw [show v + 1 = pre.length + 1 by linarith]
        exact h
      have hzb : LitBound preA z := by
        rw [hz, LitBound_ofNat_pos (by linarith)]
        rw [Nat.add_sub_cancel, hpreA, List.length_append, List.length_singleton, hv]
        linarith
      have hlenA : v + 1 = preA.length := by
        simp only [hpreA, List.length_append, List.length_singleton, hv]
      have hcurA : litTrue preA cur = litTrue pre cur :=
        litTrue_append_of_bound hcurb
      have hlA : litTrue preA l = litTrue pre l :=
        litTrue_append_of_bound hl.2
      have hmapA : ls.map (litTrue preA) = ls.map (litTrue pre) := by
        apply List.map_congr_left
        intro x hx
        exact litTrue_append_of_bound (hls x hx).2
      have hxsA : ∀ x ∈ ls, 0 < x ∧ LitBound preA x := by
        intro x hx
        exact ⟨(hls x hx).1, LitBound_mono_append (extra := [zval]) (hls x hx).2⟩
      have hIH := ih z (v + 1) preA hlenA hzpos hzb hxsA
      -- simplify IH value list to match
      set restVals := chainValsAux zval (ls.map (litTrue pre)) with hrestVals
      have hIH' : (encodeChainAux z ls (v + 1)).1.all
            (clauseOK (preA ++ restVals)) = true ∧
          0 < (encodeChainAux z ls (v + 1)).2.2 ∧
          LitBound (preA ++ restVals) (encodeChainAux z ls (v + 1)).2.2 ∧
          litTrue (preA ++ restVals) (encodeChainAux z ls (v + 1)).2.2 =
            xorL (zval :: ls.map (litTrue pre)) ∧
          (encodeChainAux z ls (v + 1)).2.1 = (v + 1) + ls.length := by
        have h := hIH
        rw [hmapA, hzvalLit] at h
        exact h
      -- first xor4 group under preA
      have hxorOK : (xor4 cur l z).all (clauseOK preA) = true := by
        apply xor4_clauseOK preA cur l z hcurpos hl.1 hzpos
        rw [hzvalLit, hcurA, hlA, hzval]
      have hxorBnd : ∀ c ∈ xor4 cur l z, ∀ x ∈ c, litIdx x < preA.length := by
        intro c hc x hx
        simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;>
          rcases hx with rfl | rfl | rfl
        all_goals first
          | exact LitBound_mono_append (extra := [zval]) hcurb
          | exact LitBound_mono_append (extra := [zval]) hl.2
          | exact hzb
          | exact (LitBound_neg_of_pos hcurpos).mpr (LitBound_mono_append (extra := [zval]) hcurb)
          | exact (LitBound_neg_of_pos hl.1).mpr (LitBound_mono_append (extra := [zval]) hl.2)
          | exact (LitBound_neg_of_pos hzpos).mpr hzb
      -- assemble
      have hvalEq : pre ++ chainValsAux (litTrue pre cur) ((l :: ls).map (litTrue pre)) =
          preA ++ restVals := by
        simp only [List.map_cons, chainValsAux]
        rw [hpreA, hrestVals, hzval]
        simp only [List.append_assoc, List.singleton_append]
      simp only [encodeChainAux]
      rw [hvalEq]
      refine ⟨?_, hIH'.2.1, hIH'.2.2.1, ?_, ?_⟩
      · rw [List.all_append, Bool.and_eq_true]
        exact ⟨all_clauseOK_mono_append hxorBnd hxorOK, hIH'.1⟩
      · rw [hIH'.2.2.2.1]
        simp only [List.map_cons]
        rw [xorL_cons_two (litTrue pre cur) (litTrue pre l) (ls.map (litTrue pre)),
          ← hzval]
      · rw [hIH'.2.2.2.2]
        simp only [List.length_cons]
        linarith

/-! ## Mask data facts and mask-wise chain values -/

theorem maskList_check :
    maskList.all (fun u => (Nat.blt u 1048576) && (Nat.ble 1 u)) = true := rfl

theorem maskList_pos_of_mem {u : Nat} (hu : u ∈ maskList) : 1 ≤ u := by
  have hall := maskList_check
  have h := (List.all_eq_true.mp hall) u hu
  rw [Bool.and_eq_true] at h
  exact Nat.ble_eq.mp h.2

theorem maskList_lt_of_mem {u : Nat} (hu : u ∈ maskList) : u < 2^20 := by
  have hall := maskList_check
  have h := (List.all_eq_true.mp hall) u hu
  rw [Bool.and_eq_true] at h
  have hlt : u < 1048576 := Nat.blt_eq.mp h.1
  norm_num at hlt ⊢
  exact hlt

theorem maskBits_nonempty {u : Nat} (hu0 : u ≠ 0) (hult : u < 2^20) :
    maskBits u ≠ [] := by
  intro h
  apply hu0
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < 20
  · cases hb : u.testBit i with
    | false => rfl
    | true =>
        exfalso
        have hmem : i ∈ maskBits u := by
          unfold maskBits
          rw [List.mem_filter]
          exact ⟨List.mem_range.mpr hi, hb⟩
        rw [h] at hmem
        simp only [List.not_mem_nil] at hmem
  · have hge : 20 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2^20 ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hge
    exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hult hpow)

def maskChainVals (x u : Nat) : List Bool :=
  match (maskBits u).map (fun j => x.testBit j) with
  | [] => []
  | b :: rest => chainValsAux b rest

def maskGateVals (a b c u : Nat) : List Bool :=
  let pa := dotBit u a
  let pb := dotBit u b
  let pc := dotBit u c
  (((maskChainVals a u ++ maskChainVals b u) ++ maskChainVals c u) ++
    [pa ^^ pb, (pa ^^ pb) ^^ pc])

theorem maskChainVals_length (x u : Nat) (hidx : maskBits u ≠ []) :
    (maskChainVals x u).length = (maskBits u).length - 1 := by
  unfold maskChainVals
  cases h : maskBits u with
  | nil => exact absurd h hidx
  | cons b rest =>
      simp only [List.map_cons, chainValsAux_length, List.length_map, List.length_cons]
      rw [Nat.add_sub_cancel]

theorem maskGateVals_length (a b c u : Nat) (hidx : maskBits u ≠ []) :
    (maskGateVals a b c u).length = 3 * ((maskBits u).length - 1) + 2 := by
  unfold maskGateVals
  simp only [List.length_append, maskChainVals_length _ _ hidx, List.length_cons,
    List.length_nil]
  linarith

theorem encodeChainAux_clause_bounds :
    ∀ (xs : List Int) (cur : Int) (v : Nat) (pre : List Bool),
      v = pre.length →
      0 < cur → LitBound pre cur →
      (∀ x ∈ xs, 0 < x ∧ LitBound pre x) →
      ∀ c ∈ (encodeChainAux cur xs v).1, ∀ y ∈ c,
        LitBound (pre ++ chainValsAux (litTrue pre cur) (xs.map (litTrue pre))) y := by
  intro xs
  induction xs with
  | nil =>
      intro cur v pre hv hcpos hcb hxs c hc'
      simp only [encodeChainAux, List.not_mem_nil] at hc'
  | cons l ls ih =>
      intro cur v pre hv hcpos hcb hxs c hc' y hy
      have hl := hxs l (by simp only [List.mem_cons, true_or])
      have hls : ∀ x ∈ ls, 0 < x ∧ LitBound pre x :=
        fun x hx => hxs x (by simp only [List.mem_cons]; exact Or.inr hx)
      set z : Int := Int.ofNat (v + 1) with hz
      set zval : Bool := litTrue pre cur ^^ litTrue pre l with hzval
      set preA : List Bool := pre ++ [zval] with hpreA
      have hzvalLit : litTrue preA z = zval := by
        rw [hz, hpreA]
        have h := litTrue_append_new pre zval
        rw [show v + 1 = pre.length + 1 by linarith]
        exact h
      have hzpos : 0 < z := int_ofNat_pos (by linarith)
      have hzb : LitBound preA z := by
        rw [hz, LitBound_ofNat_pos (by linarith)]
        rw [Nat.add_sub_cancel, hpreA, List.length_append, List.length_singleton, hv]
        linarith
      have hcurA : LitBound preA cur := LitBound_mono_append (extra := [zval]) hcb
      have hlA : LitBound preA l := LitBound_mono_append (extra := [zval]) hl.2
      have hmapA : ls.map (litTrue preA) = ls.map (litTrue pre) := by
        apply List.map_congr_left
        intro x hx
        exact litTrue_append_of_bound (hls x hx).2
      -- final vals equality
      have hvalEq : pre ++ chainValsAux (litTrue pre cur) ((l :: ls).map (litTrue pre)) =
          preA ++ chainValsAux zval (ls.map (litTrue pre)) := by
        simp only [List.map_cons, chainValsAux]
        rw [hpreA, hzval]
        simp only [List.append_assoc, List.singleton_append]
      simp only [encodeChainAux, List.mem_append] at hc'
      rcases hc' with hc1 | hc2
      · -- xor4 literal bounds in preA, then lift
        have hbA : LitBound preA y := by
          simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc1
          rcases hc1 with rfl | rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl
          all_goals first
            | exact hcurA
            | exact hlA
            | exact hzb
            | exact (LitBound_neg_of_pos hcpos).mpr hcurA
            | exact (LitBound_neg_of_pos hl.1).mpr hlA
            | exact (LitBound_neg_of_pos hzpos).mpr hzb
        rw [hvalEq]
        exact LitBound_mono_append (extra := chainValsAux zval (ls.map (litTrue pre))) hbA
      · -- rest: use IH
        have hxsA : ∀ x ∈ ls, 0 < x ∧ LitBound preA x := by
          intro x hx
          exact ⟨(hls x hx).1, LitBound_mono_append (extra := [zval]) (hls x hx).2⟩
        have hres := ih z (v + 1) preA
          (by simp only [hpreA, List.length_append, List.length_singleton, hv])
          hzpos hzb hxsA c hc2 y hy
        rw [hmapA, hzvalLit] at hres
        rw [hvalEq]
        exact hres


/-! ## Prefix bit semantics and mask chain specification -/

def BitsOK (pre : List Bool) (a b c : Nat) : Prop :=
  100 ≤ pre.length ∧
  (∀ j < 20, litTrue pre (Int.ofNat (j + 1)) = a.testBit j) ∧
  (∀ j < 20, litTrue pre (Int.ofNat (j + 21)) = b.testBit j) ∧
  (∀ j < 20, litTrue pre (Int.ofNat (j + 41)) = c.testBit j)

theorem BitsOK_append {pre extra : List Bool} {a b c : Nat}
    (h : BitsOK pre a b c) : BitsOK (pre ++ extra) a b c := by
  rcases h with ⟨hlen, hA, hB, hC⟩
  refine ⟨by simp only [List.length_append]; linarith, ?_, ?_, ?_⟩
  · intro j hj
    rw [litTrue_append_of_bound (x := Int.ofNat (j + 1))]
    · exact hA j hj
    · refine (LitBound_ofNat_pos (by linarith)).mpr ?_
      rw [Nat.add_sub_cancel]; linarith
  · intro j hj
    rw [litTrue_append_of_bound (x := Int.ofNat (j + 21))]
    · exact hB j hj
    · refine (LitBound_ofNat_pos (by linarith)).mpr ?_
      rw [show (21 : Nat) = 20 + 1 by rfl, ← Nat.add_assoc, Nat.add_sub_cancel]
      linarith
  · intro j hj
    rw [litTrue_append_of_bound (x := Int.ofNat (j + 41))]
    · exact hC j hj
    · refine (LitBound_ofNat_pos (by linarith)).mpr ?_
      rw [show (41 : Nat) = 40 + 1 by rfl, ← Nat.add_assoc, Nat.add_sub_cancel]
      linarith

theorem chainMaskAux_spec (x : Nat) (off : Nat) (u j0 : Nat) (js : List Nat)
    (v : Nat) (pre : List Bool)
    (hv : v = pre.length)
    (hidx : maskBits u = j0 :: js)
    (hoff0 : 1 ≤ off) (hoff : off ≤ 41)
    (hval : ∀ j < 20, litTrue pre (Int.ofNat (j + off)) = x.testBit j)
    (hpre : 60 ≤ pre.length) :
    let r := encodeChainAux (Int.ofNat (j0 + off))
      (js.map (fun j => Int.ofNat (j + off))) v
    let vals := pre ++ maskChainVals x u
    r.1.all (clauseOK vals) = true ∧
    r.2.1 = v + js.length ∧
    0 < r.2.2 ∧ LitBound vals r.2.2 ∧
    litTrue vals r.2.2 = dotBit u x ∧
    (∀ c ∈ r.1, ∀ y ∈ c, LitBound vals y) := by
  have hj0 : j0 < 20 := by
    have hmem : j0 ∈ maskBits u := by rw [hidx]; simp only [List.mem_cons, true_or]
    unfold maskBits at hmem
    rw [List.mem_filter] at hmem
    exact List.mem_range.mp hmem.1
  have hjs : ∀ j ∈ js, j < 20 := by
    intro j hj
    have hmem : j ∈ maskBits u := by
      rw [hidx]; exact List.mem_cons_of_mem j0 hj
    unfold maskBits at hmem
    rw [List.mem_filter] at hmem
    exact List.mem_range.mp hmem.1
  have hcurpos : 0 < Int.ofNat (j0 + off) := int_ofNat_pos (by linarith)
  have hcurb : LitBound pre (Int.ofNat (j0 + off)) := by
    rw [LitBound_ofNat_pos (by linarith)]
    have h1 : 1 ≤ j0 + off := by linarith
    have h2 : j0 + off < 1 + 60 := by linarith
    have h3 : j0 + off - 1 < 60 := Nat.sub_lt_left_of_lt_add h1 h2
    linarith
  have hxs : ∀ y ∈ js.map (fun j => Int.ofNat (j + off)),
      0 < y ∧ LitBound pre y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨j, hjmem, rfl⟩ := hy
    have hj20 := hjs j hjmem
    refine ⟨int_ofNat_pos (by linarith), ?_⟩
    rw [LitBound_ofNat_pos (by linarith)]
    have h1 : 1 ≤ j + off := by linarith
    have h2 : j + off < 1 + 60 := by linarith
    have h3 : j + off - 1 < 60 := Nat.sub_lt_left_of_lt_add h1 h2
    linarith
  have hspec := encodeChainAux_spec (js.map (fun j => Int.ofNat (j + off)))
    (Int.ofNat (j0 + off)) v pre hv hcurpos hcurb hxs
  have hmapv : (js.map (fun j => Int.ofNat (j + off))).map (litTrue pre) =
      js.map (fun j => x.testBit j) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hval j (hjs j hj)
  have hvalsEq : pre ++ chainValsAux (litTrue pre (Int.ofNat (j0 + off)))
        ((js.map (fun j => Int.ofNat (j + off))).map (litTrue pre)) =
      pre ++ maskChainVals x u := by
    congr 1
    unfold maskChainVals
    rw [hidx]
    simp only [List.map_cons]
    rw [hmapv, hval j0 hj0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hvalsEq]
    exact hspec.1
  · rw [hspec.2.2.2.2, List.length_map]
  · exact hspec.2.1
  · rw [← hvalsEq]
    exact hspec.2.2.1
  · rw [← hvalsEq, hspec.2.2.2.1]
    rw [show litTrue pre (Int.ofNat (j0 + off)) :: (js.map (fun j => Int.ofNat (j + off))).map (litTrue pre)
        = (maskBits u).map (fun j => x.testBit j) by
      rw [hidx]; simp only [List.map_cons]; rw [hmapv, hval j0 hj0]]
    exact (dotBit_eq_maskParity u x).symm
  · have hb := encodeChainAux_clause_bounds
      (js.map (fun j => Int.ofNat (j + off))) (Int.ofNat (j0 + off)) v pre
      hv hcurpos hcurb hxs
    rw [← hvalsEq]
    exact hb


theorem maskChainVals_length_of (x u j0 : Nat) (js : List Nat)
    (hidx : maskBits u = j0 :: js) :
    (maskChainVals x u).length = js.length := by
  unfold maskChainVals
  rw [hidx]
  simp only [List.map_cons, chainValsAux_length, List.length_map]

theorem litTrue_append_two_first (pre : List Bool) (b1 b2 : Bool) :
    litTrue (pre ++ [b1, b2]) (Int.ofNat (pre.length + 1)) = b1 := by
  rw [litTrue_ofNat_pos _ (Nat.succ_pos pre.length)]
  have hsub : pre.length + 1 - 1 = pre.length := Nat.add_sub_cancel pre.length 1
  rw [hsub]
  have h : pre ++ [b1, b2] = pre ++ (b1 :: [b2]) := rfl
  rw [h]
  exact getD_append_right_zero false

theorem litTrue_append_two_second (pre : List Bool) (b1 b2 : Bool) :
    litTrue (pre ++ [b1, b2]) (Int.ofNat (pre.length + 2)) = b2 := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  have hsub : pre.length + 2 - 1 = pre.length + 1 := by
    rw [show pre.length + 2 = (pre.length + 1) + 1 by rfl, Nat.add_sub_cancel]
  rw [hsub]
  have h : pre ++ [b1, b2] = pre ++ (b1 :: [b2]) := rfl
  rw [h]
  have hmid := getD_append_mid pre [b1, b2] false
    (i := pre.length + 1) (by linarith)
    (by simp only [List.length_cons, List.length_nil]; linarith)
  rw [hmid, show pre.length + 1 - pre.length = 1 by rw [Nat.add_sub_cancel_left]]
  rfl

theorem chainMask_spec (x : Nat) (off : Nat) (u : Nat)
    (v : Nat) (pre : List Bool)
    (hv : v = pre.length)
    (hnonempty : maskBits u ≠ [])
    (hoff0 : 1 ≤ off) (hoff : off ≤ 41)
    (hval : ∀ j < 20, litTrue pre (Int.ofNat (j + off)) = x.testBit j)
    (hpre : 60 ≤ pre.length) :
    let r := encodeChain ((maskBits u).map (fun j => Int.ofNat (j + off))) v
    let vals := pre ++ maskChainVals x u
    r.1.all (clauseOK vals) = true ∧
    r.2.1 = v + ((maskBits u).length - 1) ∧
    0 < r.2.2 ∧ LitBound vals r.2.2 ∧
    litTrue vals r.2.2 = dotBit u x ∧
    (∀ c ∈ r.1, ∀ y ∈ c, LitBound vals y) := by
  cases h : maskBits u with
  | nil => exact absurd h hnonempty
  | cons j0 js =>
      have hcore := chainMaskAux_spec x off u j0 js v pre hv h hoff0 hoff hval hpre
      simp only [List.map_cons, encodeChain]
      rcases hcore with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, ?_, h3, h4, h5, h6⟩
      rw [h2, List.length_cons, Nat.add_sub_cancel]


theorem xor4_litBound {vals : List Bool} {a b z : Int}
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hab : LitBound vals a) (hbb : LitBound vals b) (hzb : LitBound vals z) :
    ∀ c ∈ xor4 a b z, ∀ y ∈ c, LitBound vals y := by
  intro c hc y hy
  simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy <;>
    rcases hy with rfl | rfl | rfl
  all_goals first
    | exact hab
    | exact hbb
    | exact hzb
    | exact (LitBound_neg_of_pos ha).mpr hab
    | exact (LitBound_neg_of_pos hb).mpr hbb
    | exact (LitBound_neg_of_pos hz).mpr hzb

theorem parCA_spec (a u : Nat) (v : Nat) (pre : List Bool)
    (hv : v = pre.length) (hnonempty : maskBits u ≠ [])
    (hval : ∀ j < 20, litTrue pre (Int.ofNat (j + 1)) = a.testBit j)
    (hpre : 60 ≤ pre.length) :
    let vals := pre ++ maskChainVals a u
    (parCA u v).1.all (clauseOK vals) = true ∧
    (parCA u v).2.1 = v + ((maskBits u).length - 1) ∧
    0 < (parCA u v).2.2 ∧ LitBound vals (parCA u v).2.2 ∧
    litTrue vals (parCA u v).2.2 = dotBit u a ∧
    (∀ c ∈ (parCA u v).1, ∀ y ∈ c, LitBound vals y) := by
  unfold parCA
  exact chainMask_spec a 1 u v pre hv hnonempty (by norm_num) (by norm_num) hval hpre

theorem parCB_spec (b u : Nat) (v : Nat) (pre1 : List Bool)
    (hv1 : (parCA u v).2.1 = pre1.length) (hnonempty : maskBits u ≠ [])
    (hval : ∀ j < 20, litTrue pre1 (Int.ofNat (j + 21)) = b.testBit j)
    (hpre1 : 60 ≤ pre1.length) :
    let vals := pre1 ++ maskChainVals b u
    (parCB u v).1.all (clauseOK vals) = true ∧
    (parCB u v).2.1 = (parCA u v).2.1 + ((maskBits u).length - 1) ∧
    0 < (parCB u v).2.2 ∧ LitBound vals (parCB u v).2.2 ∧
    litTrue vals (parCB u v).2.2 = dotBit u b ∧
    (∀ c ∈ (parCB u v).1, ∀ y ∈ c, LitBound vals y) := by
  unfold parCB
  exact chainMask_spec b 21 u (parCA u v).2.1 pre1 hv1 hnonempty (by norm_num) (by norm_num) hval hpre1

theorem parCC_spec (c u : Nat) (v : Nat) (pre2 : List Bool)
    (hv2 : (parCB u v).2.1 = pre2.length) (hnonempty : maskBits u ≠ [])
    (hval : ∀ j < 20, litTrue pre2 (Int.ofNat (j + 41)) = c.testBit j)
    (hpre2 : 60 ≤ pre2.length) :
    let vals := pre2 ++ maskChainVals c u
    (parCC u v).1.all (clauseOK vals) = true ∧
    (parCC u v).2.1 = (parCB u v).2.1 + ((maskBits u).length - 1) ∧
    0 < (parCC u v).2.2 ∧ LitBound vals (parCC u v).2.2 ∧
    litTrue vals (parCC u v).2.2 = dotBit u c ∧
    (∀ cl ∈ (parCC u v).1, ∀ y ∈ cl, LitBound vals y) := by
  unfold parCC
  exact chainMask_spec c 41 u (parCB u v).2.1 pre2 hv2 hnonempty (by norm_num) (by norm_num) hval hpre2

theorem parZ1_pos (u v : Nat) : 0 < parZ1 u v :=
  int_ofNat_pos (Nat.succ_pos _)

theorem parZ2_pos (u v : Nat) : 0 < parZ2 u v :=
  int_ofNat_pos (Nat.succ_pos _)

def RecSem (vals : List Bool) (a b c : Nat) (rec : ParRec) : Prop :=
  0 < rec.va ∧ LitBound vals rec.va ∧ litTrue vals rec.va = dotBit rec.mask a ∧
  0 < rec.vb ∧ LitBound vals rec.vb ∧ litTrue vals rec.vb = dotBit rec.mask b ∧
  0 < rec.vc ∧ LitBound vals rec.vc ∧ litTrue vals rec.vc = dotBit rec.mask c ∧
  0 < rec.vd ∧ LitBound vals rec.vd ∧
    litTrue vals rec.vd = (dotBit rec.mask a ^^ dotBit rec.mask b ^^ dotBit rec.mask c)

theorem parStep_spec (a b c : Nat) (u : Nat) (v : Nat) (pre : List Bool)
    (hv : v = pre.length) (hnonempty : maskBits u ≠ [])
    (hbits : BitsOK pre a b c) :
    let vals := pre ++ maskGateVals a b c u
    (parStep u v).1.all (clauseOK vals) = true ∧
    (parStep u v).2.1 = v + (maskGateVals a b c u).length ∧
    (∀ cl ∈ (parStep u v).1, ∀ y ∈ cl, LitBound vals y) ∧
    RecSem vals a b c (parStep u v).2.2 := by
  have hpre : 60 ≤ pre.length := by
    have := hbits.1; linarith
  set d := (maskBits u).length - 1 with hd
  set pre1 := pre ++ maskChainVals a u with hpre1
  set pre2 := pre1 ++ maskChainVals b u with hpre2
  set pre3 := pre2 ++ maskChainVals c u with hpre3
  have hA := parCA_spec a u v pre hv hnonempty hbits.2.1 hpre
  have hpre1len : pre1.length = v + d := by
    simp only [pre1, List.length_append, maskChainVals_length a u hnonempty, hd, hv]
  have hv1 : (parCA u v).2.1 = pre1.length := by rw [hA.2.1, hpre1len]
  have hbits1 : BitsOK pre1 a b c := BitsOK_append (extra := maskChainVals a u) hbits
  have hpre1ge : 60 ≤ pre1.length := by
    simp only [pre1, List.length_append]; linarith [hbits.1]
  have hB := parCB_spec b u v pre1 hv1 hnonempty hbits1.2.2.1 hpre1ge
  have hpre2len : pre2.length = pre1.length + d := by
    simp only [pre2, List.length_append, maskChainVals_length b u hnonempty, hd]
  have hv2 : (parCB u v).2.1 = pre2.length := by rw [hB.2.1, hpre2len, hv1]
  have hbits2 : BitsOK pre2 a b c := BitsOK_append (extra := maskChainVals b u) hbits1
  have hpre2ge : 60 ≤ pre2.length := by
    simp only [pre2, List.length_append]; linarith [hbits1.1]
  have hC := parCC_spec c u v pre2 hv2 hnonempty hbits2.2.2.2 hpre2ge
  have hpre3len : pre3.length = pre2.length + d := by
    simp only [pre3, List.length_append, maskChainVals_length c u hnonempty, hd]
  have hv3 : (parCC u v).2.1 = pre3.length := by rw [hC.2.1, hpre3len, hv2]
  -- abbreviation values
  have hpa_def : dotBit u a = xorL ((maskBits u).map (fun j => a.testBit j)) := dotBit_eq_maskParity u a
  -- vals decomposition
  have hvalsEq : pre ++ maskGateVals a b c u =
      pre3 ++ [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c] := by
    simp only [pre3, pre2, pre1, maskGateVals, List.append_assoc]
  -- lift helpers
  have hAvals : litTrue (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCA u v).2.2 = dotBit u a := by
    have h1 : pre3 = pre1 ++ (maskChainVals b u ++ maskChainVals c u) := by
      simp only [pre3, pre2, pre1, List.append_assoc]
    have hb1 : LitBound pre3 (parCA u v).2.2 := by
      rw [h1]; exact LitBound_mono_append (extra := maskChainVals b u ++ maskChainVals c u) hA.2.2.2.1
    rw [litTrue_append_of_bound (h := hb1), h1, litTrue_append_of_bound (h := hA.2.2.2.1)]
    exact hA.2.2.2.2.1
  have hBvals : litTrue (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCB u v).2.2 = dotBit u b := by
    have h1 : pre3 = pre2 ++ maskChainVals c u := rfl
    have hb1 : LitBound pre3 (parCB u v).2.2 := by
      rw [h1]; exact LitBound_mono_append (extra := maskChainVals c u) hB.2.2.2.1
    rw [litTrue_append_of_bound (h := hb1), h1, litTrue_append_of_bound (h := hB.2.2.2.1)]
    exact hB.2.2.2.2.1
  have hCvals : litTrue (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCC u v).2.2 = dotBit u c := by
    rw [litTrue_append_of_bound (h := hC.2.2.2.1)]
    exact hC.2.2.2.2.1
  have hZ1vals : litTrue (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parZ1 u v) =
      (dotBit u a ^^ dotBit u b) := by
    unfold parZ1
    rw [hv3]
    exact litTrue_append_two_first pre3 _ _
  have hZ2vals : litTrue (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parZ2 u v) =
      ((dotBit u a ^^ dotBit u b) ^^ dotBit u c) := by
    unfold parZ2
    rw [hv3]
    exact litTrue_append_two_second pre3 _ _
  -- clause bounds in vals for record variables
  have hvaB : LitBound (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCA u v).2.2 := by
    have h1 : pre3 = pre1 ++ (maskChainVals b u ++ maskChainVals c u) := by
      simp only [pre3, pre2, pre1, List.append_assoc]
    have hb1 : LitBound pre3 (parCA u v).2.2 := by
      rw [h1]; exact LitBound_mono_append (extra := maskChainVals b u ++ maskChainVals c u) hA.2.2.2.1
    exact LitBound_mono_append (extra := [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) hb1
  have hvbB : LitBound (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCB u v).2.2 := by
    have h1 : pre3 = pre2 ++ maskChainVals c u := rfl
    have hb1 : LitBound pre3 (parCB u v).2.2 := by
      rw [h1]; exact LitBound_mono_append (extra := maskChainVals c u) hB.2.2.2.1
    exact LitBound_mono_append (extra := [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) hb1
  have hvcB : LitBound (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parCC u v).2.2 :=
    LitBound_mono_append (extra := [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) hC.2.2.2.1
  have hz1B : LitBound (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parZ1 u v) := by
    unfold parZ1
    rw [hv3]
    exact (LitBound_ofNat_pos (Nat.succ_pos _)).mpr (by
      simp only [Nat.succ_sub_one, List.length_append, List.length_cons, List.length_nil]
      linarith)
  have hz2B : LitBound (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) (parZ2 u v) := by
    unfold parZ2
    rw [hv3]
    refine (LitBound_ofNat_pos (by linarith)).mpr ?_
    rw [show pre3.length + 2 - 1 = pre3.length + 1 by
      rw [show pre3.length + 2 = (pre3.length + 1) + 1 by rfl, Nat.add_sub_cancel]]
    simp only [List.length_append, List.length_cons, List.length_nil]
    linarith
  -- clause groups OK
  have hxg1 : (xor4 (parCA u v).2.2 (parCB u v).2.2 (parZ1 u v)).all
      (clauseOK (pre3 ++ [dotBit u a ^^ dotBit u b,
        (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) = true := by
    apply xor4_clauseOK
    · exact hA.2.2.1
    · exact hB.2.2.1
    · exact parZ1_pos u v
    rw [hZ1vals, hAvals, hBvals]
  have hxg2 : (xor4 (parZ1 u v) (parCC u v).2.2 (parZ2 u v)).all
      (clauseOK (pre3 ++ [dotBit u a ^^ dotBit u b,
        (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) = true := by
    apply xor4_clauseOK
    · exact parZ1_pos u v
    · exact hC.2.2.1
    · exact parZ2_pos u v
    rw [hZ2vals, hZ1vals, hCvals]
  -- lifts of A,B,C clauses
  have hAv : (parCA u v).1.all (clauseOK (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) = true := by
    have heq : pre3 ++ [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c] =
        pre1 ++ (maskChainVals b u ++ (maskChainVals c u ++
          [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) := by
      simp only [pre3, pre2, pre1, List.append_assoc]
    rw [heq]
    exact all_clauseOK_mono_append hA.2.2.2.2.2 hA.1
  have hBv : (parCB u v).1.all (clauseOK (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) = true := by
    have heq : pre3 ++ [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c] =
        pre2 ++ (maskChainVals c u ++
          [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) := by
      simp only [pre3, List.append_assoc]
    rw [heq]
    exact all_clauseOK_mono_append hB.2.2.2.2.2 hB.1
  have hCv : (parCC u v).1.all (clauseOK (pre3 ++ [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) = true := by
    have heq : pre3 ++ [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c] =
        pre3 ++ [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c] := rfl
    rw [heq]
    exact all_clauseOK_mono_append (vals := pre3) (extra := [dotBit u a ^^ dotBit u b,
      (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) hC.2.2.2.2.2 hC.1
  -- assemble
  rw [hvalsEq]
  -- goal now with parStep; unfold parStep and parStepClauses
  unfold parStep parStepClauses
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- clauses
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hAv, hBv⟩, hCv⟩, hxg1⟩, hxg2⟩
  · -- counter
    rw [hv3, hpre3len, hpre2len, hpre1len, maskGateVals_length a b c u hnonempty]
    linarith
  · -- clause bounds
    intro cl hcl y hy
    simp only [parStepClauses, List.mem_append] at hcl
    rcases hcl with (((hclA | hclB) | hclC) | hclX1) | hclX2
    · -- A
      have hb := hA.2.2.2.2.2 cl hclA y hy
      have heq : pre3 ++ [dotBit u a ^^ dotBit u b,
          (dotBit u a ^^ dotBit u b) ^^ dotBit u c] =
          pre1 ++ (maskChainVals b u ++ (maskChainVals c u ++
            [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c])) := by
        simp only [pre3, pre2, pre1, List.append_assoc]
      rw [heq]
      exact LitBound_mono_append hb
    · -- B
      have hb := hB.2.2.2.2.2 cl hclB y hy
      have heq : pre3 ++ [dotBit u a ^^ dotBit u b,
          (dotBit u a ^^ dotBit u b) ^^ dotBit u c] =
          pre2 ++ (maskChainVals c u ++
            [dotBit u a ^^ dotBit u b, (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) := by
        simp only [pre3, List.append_assoc]
      rw [heq]
      exact LitBound_mono_append hb
    · -- C
      have hb := hC.2.2.2.2.2 cl hclC y hy
      exact LitBound_mono_append (extra := [dotBit u a ^^ dotBit u b,
        (dotBit u a ^^ dotBit u b) ^^ dotBit u c]) hb
    · -- X1
      exact xor4_litBound hA.2.2.1 hB.2.2.1 (parZ1_pos u v) hvaB hvbB hz1B cl hclX1 y hy
    · -- X2
      exact xor4_litBound (parZ1_pos u v) hC.2.2.1 (parZ2_pos u v) hz1B hvcB hz2B cl hclX2 y hy
  · -- record semantics
    refine ⟨hA.2.2.1, hvaB, hAvals, hB.2.2.1, hvbB, hBvals,
      hC.2.2.1, hvcB, hCvals, parZ2_pos u v, hz2B, hZ2vals⟩


def parVals (a b c : Nat) (L : List Nat) : List Bool :=
  L.flatMap (fun u => maskGateVals a b c u)

theorem parAux_spec (a b c : Nat) :
    ∀ (L : List Nat) (v : Nat) (pre : List Bool),
      v = pre.length →
      (∀ u ∈ L, maskBits u ≠ []) →
      BitsOK pre a b c →
      (parAux L v).1.all (clauseOK (pre ++ parVals a b c L)) = true ∧
      (parAux L v).2.1 = v + (parVals a b c L).length ∧
      (∀ cl ∈ (parAux L v).1, ∀ y ∈ cl, LitBound (pre ++ parVals a b c L) y) ∧
      (∀ rec ∈ (parAux L v).2.2, rec.mask ∈ L ∧
        RecSem (pre ++ parVals a b c L) a b c rec) ∧
      ((parAux L v).2.2.map (fun rec => rec.mask) = L) := by
  intro L
  induction L with
  | nil =>
      intro v pre hv hne hbits
      refine ⟨rfl, ?_, ?_, ?_, rfl⟩
      · simp only [parAux, parVals, List.flatMap_nil, List.length_nil, Nat.add_zero]
      · intro cl hcl
        cases hcl
      · intro rec hrec
        cases hrec
  | cons u us ih =>
      intro v pre hv hne hbits
      have hu_ne : maskBits u ≠ [] := hne u (by simp only [List.mem_cons, true_or])
      have hne_us : ∀ x ∈ us, maskBits x ≠ [] :=
        fun x hx => hne x (by simp only [List.mem_cons]; exact Or.inr hx)
      have hstep := parStep_spec a b c u v pre hv hu_ne hbits
      set pre' := pre ++ maskGateVals a b c u with hpre'
      set v' := (parStep u v).2.1 with hv'def
      have hstepCounter : (parStep u v).2.1 = v + (maskGateVals a b c u).length := by
        rw [← hv'def]; exact hstep.2.1
      have hv'eq : v' = pre'.length := by
        rw [hv'def, hstepCounter, hpre', List.length_append, hv]
      have hbits' : BitsOK pre' a b c := BitsOK_append (extra := maskGateVals a b c u) hbits
      have hIH := ih v' pre' hv'eq hne_us hbits'
      simp only [parAux]
      set s := parStep u v with hs
      set r := parAux us s.2.1 with hr
      have hr_eq : r = parAux us v' := by
        rw [hr, hs, ← hv'def]
      have hIHr : r.1.all (clauseOK (pre' ++ parVals a b c us)) = true ∧
          r.2.1 = v' + (parVals a b c us).length ∧
          (∀ cl ∈ r.1, ∀ y ∈ cl, LitBound (pre' ++ parVals a b c us) y) ∧
          (∀ rec ∈ r.2.2, rec.mask ∈ us ∧
            RecSem (pre' ++ parVals a b c us) a b c rec) ∧
          (r.2.2.map (fun rec => rec.mask) = us) := by
        rw [hr_eq]
        exact hIH
      have hvals : pre ++ parVals a b c (u :: us) = pre' ++ parVals a b c us := by
        simp only [parVals, List.flatMap_cons, List.append_assoc, hpre']
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hvals]
        simp only [List.all_append, Bool.and_eq_true]
        exact ⟨all_clauseOK_mono_append (extra := parVals a b c us) hstep.2.2.1 hstep.1,
          hIHr.1⟩
      · rw [hIHr.2.1, hv'def, hstepCounter]
        simp only [parVals, List.flatMap_cons, List.length_append, Nat.add_assoc]
      · rw [hvals]
        intro cl hcl y hy
        simp only [List.mem_append] at hcl
        rcases hcl with hcl1 | hcl2
        · exact LitBound_mono_append (extra := parVals a b c us)
            (hstep.2.2.1 cl hcl1 y hy)
        · exact hIHr.2.2.1 cl hcl2 y hy
      · rw [hvals]
        intro rec hrec
        simp only [List.mem_cons] at hrec
        rcases hrec with rfl | hrec
        · constructor
          · have hm : (parStep u v).2.2.mask = u := rfl
            rw [hs, hm]
            exact List.mem_cons_self ..
          · rcases hstep.2.2.2 with ⟨p1, b1, v1, p2, b2, v2, p3, b3, v3, p4, b4, v4⟩
            refine ⟨p1, LitBound_mono_append b1, ?_, p2, LitBound_mono_append b2, ?_,
              p3, LitBound_mono_append b3, ?_, p4, LitBound_mono_append b4, ?_⟩
            · rw [litTrue_append_of_bound b1]; exact v1
            · rw [litTrue_append_of_bound b2]; exact v2
            · rw [litTrue_append_of_bound b3]; exact v3
            · rw [litTrue_append_of_bound b4]; exact v4
        · have hrec' := hIHr.2.2.2.1 rec hrec
          exact ⟨List.mem_cons_of_mem u hrec'.1, hrec'.2⟩
      · simp only [List.map_cons, hIHr.2.2.2.2, hs]
        rfl


/-! ## Full value list and mask-list completeness -/

def cmpAllVals (a b c d : Nat) : List Bool :=
  (cmpVals a b ++ cmpVals b c) ++ cmpVals c d

theorem cmpAllVals_length (a b c d : Nat) : (cmpAllVals a b c d).length = 60 := by
  simp only [cmpAllVals, List.length_append, cmpVals_length]

def pre0 (a b c d : Nat) : List Bool := baseVals a b c ++ cmpAllVals a b c d

theorem pre0_length (a b c d : Nat) : (pre0 a b c d).length = 160 := by
  simp only [pre0, List.length_append, baseVals_length, cmpAllVals_length]

theorem bitsOK_pre0 (a b c d : Nat) : BitsOK (pre0 a b c d) a b c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pre0_length]; norm_num
  · intro j hj
    unfold pre0
    exact litTrue_base_A (a := a) (b := b) (c := c)
      (rest := cmpAllVals a b c d) hj
  · intro j hj
    unfold pre0
    exact litTrue_base_B (a := a) (b := b) (c := c)
      (rest := cmpAllVals a b c d) hj
  · intro j hj
    unfold pre0
    exact litTrue_base_C (a := a) (b := b) (c := c)
      (rest := cmpAllVals a b c d) hj

def parValsFlat (a b c : Nat) : List Bool := parVals a b c maskList

def PV (a b c d : Nat) : List Bool := pre0 a b c d ++ parValsFlat a b c

theorem parAux_maskList_spec (a b c d : Nat) :
    parClauses.all (clauseOK (PV a b c d)) = true ∧
    vAfterPar = 160 + (parValsFlat a b c).length ∧
    (∀ cl ∈ parClauses, ∀ y ∈ cl, LitBound (PV a b c d) y) ∧
    (∀ rec ∈ parRecords, rec.mask ∈ maskList ∧ RecSem (PV a b c d) a b c rec) ∧
    (parRecords.map (fun r => r.mask) = maskList) := by
  have hne : ∀ u ∈ maskList, maskBits u ≠ [] := by
    intro u hu
    exact maskBits_nonempty (by have := maskList_pos_of_mem hu; linarith)
      (maskList_lt_of_mem hu)
  have hv : 160 = (pre0 a b c d).length := (pre0_length a b c d).symm
  exact parAux_spec a b c maskList 160 (pre0 a b c d) hv hne (bitsOK_pre0 a b c d)

theorem PV_length (a b c d : Nat) : (PV a b c d).length = vAfterPar := by
  have h := (parAux_maskList_spec a b c d).2.1
  simp only [PV, pre0_length, List.length_append]
  rw [h]

theorem dotBit_xor3_eq (u a b c : Nat) :
    dotBit u (a ^^^ b ^^^ c) = (dotBit u a ^^ dotBit u b ^^ dotBit u c) := by
  rw [dotBit_xor_line_right u (a ^^^ b) c, dotBit_xor_line_right u a b]

def memNatB (u : Nat) (l : List Nat) : Bool := l.any (fun v => u == v)

theorem memNatB_sound {u : Nat} {l : List Nat} (h : memNatB u l = true) : u ∈ l := by
  unfold memNatB at h
  rw [List.any_eq_true] at h
  obtain ⟨v, hv, hb⟩ := h
  have heq : u = v := Nat.beq_eq.mp hb
  rw [heq]
  exact hv

theorem allCovered_check :
    WperpList.all (fun P => P.all (fun u => memNatB u maskList)) = true := rfl

theorem mem_maskList_of_mem_Wperp {u : Nat} (hu : u ∈ WperpList.flatten) : u ∈ maskList := by
  rw [List.mem_flatten] at hu
  obtain ⟨P, hP, huP⟩ := hu
  have h1 := (List.all_eq_true.mp allCovered_check) P hP
  have h2 := (List.all_eq_true.mp h1) u huP
  exact memNatB_sound h2

theorem getD_Wperp_mem {i : Nat} (hi : i < WperpList.length) :
    WperpList.getD i [] ∈ WperpList := by
  rw [List.getD_eq_getElem WperpList [] hi]
  exact List.getElem_mem hi

theorem mem_maskList_of_mem_getD {i u : Nat} (hi : i < WperpList.length)
    (hu : u ∈ WperpList.getD i []) : u ∈ maskList := by
  apply mem_maskList_of_mem_Wperp
  rw [List.mem_flatten]
  exact ⟨WperpList.getD i [], getD_Wperp_mem hi, hu⟩

theorem findPar_mask {u : Nat} {l : List ParRec} {r : ParRec}
    (h : findPar u l = some r) : r.mask = u := by
  induction l with
  | nil => simp only [findPar] at h; cases h
  | cons rec rest ih =>
      unfold findPar at h
      by_cases hb : (u == rec.mask) = true
      · simp only [hb, if_true, Option.some.injEq] at h
        subst h
        exact (Nat.beq_eq.mp hb).symm
      · simp only [hb, if_false] at h
        exact ih h

theorem findPar_mem {u : Nat} {l : List ParRec} {r : ParRec}
    (h : findPar u l = some r) : r ∈ l := by
  induction l with
  | nil => cases h
  | cons rec rest ih =>
      unfold findPar at h
      by_cases hb : (u == rec.mask) = true
      · simp only [hb, if_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self ..
      · simp only [hb, if_false] at h
        exact List.mem_cons_of_mem rec (ih h)

theorem findPar_some_of_mem (u : Nat) : ∀ (l : List ParRec),
    u ∈ l.map (fun r => r.mask) → ∃ r, findPar u l = some r := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons rec rest ih =>
      intro h
      simp only [List.map_cons, List.mem_cons] at h
      unfold findPar
      by_cases hb : (u == rec.mask) = true
      · exact ⟨rec, by rw [if_pos hb]⟩
      · rw [if_neg hb]
        rcases h with h1 | h2
        · exfalso
          apply hb
          rw [h1]
          exact beq_self_eq_true rec.mask
        · exact ih h2

def slotSem (a b c d : Nat) (slot u : Nat) : Bool :=
  if slot = 0 then dotBit u a
  else if slot = 1 then dotBit u b
  else if slot = 2 then dotBit u c
  else dotBit u d

theorem parLit_sem (a b c d : Nat) (hd : d = a ^^^ b ^^^ c) (u : Nat)
    (hu : u ∈ maskList) (slot : Nat) (hs : slot < 4) :
    0 < parLit u slot parRecords ∧
    LitBound (PV a b c d) (parLit u slot parRecords) ∧
    litTrue (PV a b c d) (parLit u slot parRecords) = slotSem a b c d slot u := by
  have hspec := parAux_maskList_spec a b c d
  have hmap := hspec.2.2.2.2
  have hrec := hspec.2.2.2.1
  obtain ⟨r, hr⟩ := findPar_some_of_mem u parRecords (by rw [hmap]; exact hu)
  have hr_mem : r ∈ parRecords := findPar_mem hr
  have hr_mask : r.mask = u := findPar_mask hr
  have hsem := (hrec r hr_mem).2
  unfold parLit
  rw [hr]
  dsimp only
  rcases hsem with ⟨p1, b1, v1, p2, b2, v2, p3, b3, v3, p4, b4, v4⟩
  have hdval : dotBit u d = (dotBit u a ^^ dotBit u b ^^ dotBit u c) := by
    rw [hd, dotBit_xor3_eq]
  match slot, hs with
  | 0, _ =>
      refine ⟨p1, b1, ?_⟩
      unfold parVarOf slotSem
      rw [if_pos (rfl : (0:Nat) = 0), if_pos (rfl : (0:Nat) = 0)]
      rw [hr_mask] at v1
      exact v1
  | 1, _ =>
      refine ⟨p2, b2, ?_⟩
      unfold parVarOf slotSem
      rw [if_neg (by norm_num : ¬ ((1:Nat) = 0)),
        if_pos (rfl : (1:Nat) = 1),
        if_neg (by norm_num : ¬ ((1:Nat) = 0)),
        if_pos (rfl : (1:Nat) = 1)]
      rw [hr_mask] at v2
      exact v2
  | 2, _ =>
      refine ⟨p3, b3, ?_⟩
      unfold parVarOf slotSem
      rw [if_neg (by norm_num : ¬ ((2:Nat) = 0)),
        if_neg (by norm_num : ¬ ((2:Nat) = 1)),
        if_pos (rfl : (2:Nat) = 2),
        if_neg (by norm_num : ¬ ((2:Nat) = 0)),
        if_neg (by norm_num : ¬ ((2:Nat) = 1)),
        if_pos (rfl : (2:Nat) = 2)]
      rw [hr_mask] at v3
      exact v3
  | 3, _ =>
      refine ⟨p4, b4, ?_⟩
      unfold parVarOf slotSem
      rw [if_neg (by norm_num : ¬ ((3:Nat) = 0)),
        if_neg (by norm_num : ¬ ((3:Nat) = 1)),
        if_neg (by norm_num : ¬ ((3:Nat) = 2)),
        if_neg (by norm_num : ¬ ((3:Nat) = 0)),
        if_neg (by norm_num : ¬ ((3:Nat) = 1)),
        if_neg (by norm_num : ¬ ((3:Nat) = 2))]
      rw [hr_mask] at v4
      rw [hdval]
      exact v4
  | k + 4, hk =>
      exact absurd hk (by linarith)


/-! ## Kill-gate clauses and their soundness -/

def killGroupVals (a b c d : Nat) (P : List Nat) : List Bool :=
  [allNot a P, allNot b P, allNot c P, allNot d P]

def killVals (a b c d : Nat) : List Bool :=
  [] ++ WperpList.flatMap (fun P => killGroupVals a b c d P)

def allVals (a b c d : Nat) : List Bool :=
  PV a b c d ++ killVals a b c d

theorem clauseOK_c2 (vals : List Bool) {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    clauseOK vals [-a, -b] = (!(litTrue vals a) || !(litTrue vals b)) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [litTrue_neg_pos vals ha, litTrue_neg_pos vals hb]

theorem any_map_eq_true_iff {α β : Type} {l : List α} {f : α → β} {p : β → Bool} :
    (l.map f).any p = true ↔ ∃ x ∈ l, p (f x) = true := by
  rw [List.any_map, List.any_eq_true]
  rfl

theorem allNot_false_exists {X : Nat} {P : List Nat} (h : allNot X P = false) :
    ∃ u ∈ P, dotBit u X = true := by
  by_contra hcon
  have hall : allNot X P = true := by
    apply (allNot_eq_true_iff X P).mpr
    intro u hu
    cases hb : dotBit u X with
    | false => rfl
    | true => exact absurd ⟨u, hu, hb⟩ hcon
  rw [hall] at h
  exact Bool.noConfusion h

def fourAt (b0 b1 b2 b3 : Bool) (slot : Nat) : Bool :=
  if slot = 0 then b0 else if slot = 1 then b1 else if slot = 2 then b2 else b3

theorem litTrue_append_four (pre : List Bool) (b0 b1 b2 b3 : Bool)
    {slot : Nat} (hs : slot < 4) :
    litTrue (pre ++ [b0, b1, b2, b3]) (Int.ofNat (pre.length + 1 + slot)) =
      fourAt b0 b1 b2 b3 slot := by
  rw [litTrue_ofNat_pos _ (by linarith)]
  have hsub : pre.length + 1 + slot - 1 = pre.length + slot := by
    rw [show pre.length + 1 + slot = pre.length + slot + 1 by linarith, Nat.add_sub_cancel]
  rw [hsub]
  have hmid := getD_append_mid pre [b0, b1, b2, b3] false
    (i := pre.length + slot) (by linarith)
    (by simp only [List.length_cons, List.length_nil]; linarith)
  rw [hmid, show pre.length + slot - pre.length = slot by rw [Nat.add_sub_cancel_left]]
  match slot, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | k + 4, hk => exact absurd hk (by linarith)

def slotX (a b c d : Nat) (slot : Nat) : Nat :=
  if slot = 0 then a else if slot = 1 then b else if slot = 2 then c else d

theorem slotSem_eq_slotX (a b c d u slot : Nat) (hs : slot < 4) :
    slotSem a b c d slot u = dotBit u (slotX a b c d slot) := by
  match slot, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | k + 4, hk => exact absurd hk (by linarith)

theorem fourAt_kill_eq (a b c d : Nat) (P : List Nat) (slot : Nat) (hs : slot < 4) :
    fourAt (allNot a P) (allNot b P) (allNot c P) (allNot d P) slot =
      allNot (slotX a b c d slot) P := by
  match slot, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | k + 4, hk => exact absurd hk (by linarith)

theorem slotX_zero (a b c d : Nat) : slotX a b c d 0 = a := rfl
theorem slotX_one (a b c d : Nat) : slotX a b c d 1 = b := rfl
theorem slotX_two (a b c d : Nat) : slotX a b c d 2 = c := rfl
theorem slotX_three (a b c d : Nat) : slotX a b c d 3 = d := rfl

theorem nat_add_one_sub_one (v : Nat) : v + 1 - 1 = v := Nat.add_sub_cancel v 1
theorem nat_add_two_sub_one (v : Nat) : v + 2 - 1 = v + 1 := by
  rw [show v + 2 = (v + 1) + 1 from rfl, Nat.add_sub_cancel]
theorem nat_add_three_sub_one (v : Nat) : v + 3 - 1 = v + 2 := by
  rw [show v + 3 = (v + 2) + 1 from rfl, Nat.add_sub_cancel]
theorem nat_add_four_sub_one (v : Nat) : v + 4 - 1 = v + 3 := by
  rw [show v + 4 = (v + 3) + 1 from rfl, Nat.add_sub_cancel]

theorem killSlot_spec (a b c d : Nat) (P : List Nat) (par : List ParRec)
    (pre : List Bool) (v0 slot : Nat) (hs : slot < 4)
    (hv0 : v0 = pre.length)
    (hpl : ∀ u ∈ P, 0 < parLit u slot par ∧
        LitBound pre (parLit u slot par) ∧
        litTrue pre (parLit u slot par) = dotBit u (slotX a b c d slot)) :
    (killSlot P slot par (v0 + slot)).1.all
        (clauseOK (pre ++ killGroupVals a b c d P)) = true ∧
    (∀ cl ∈ (killSlot P slot par (v0 + slot)).1, ∀ y ∈ cl,
        LitBound (pre ++ killGroupVals a b c d P) y) := by
  set vals := pre ++ killGroupVals a b c d P with hvals
  have hkpos : 0 < Int.ofNat (v0 + slot + 1) := int_ofNat_pos (by linarith)
  have hkbound : LitBound vals (Int.ofNat (v0 + slot + 1)) := by
    rw [LitBound_ofNat_pos (by linarith)]
    have hsub : v0 + slot + 1 - 1 = v0 + slot := by
      rw [show v0 + slot + 1 = (v0 + slot) + 1 from rfl, Nat.add_sub_cancel]
    rw [hsub, hvals, hv0, List.length_append]
    simp only [killGroupVals, List.length_cons, List.length_nil]
    linarith
  have hkval : litTrue vals (Int.ofNat (v0 + slot + 1)) =
      allNot (slotX a b c d slot) P := by
    have hvs : v0 + slot + 1 = pre.length + 1 + slot := by
      rw [show v0 + slot + 1 = v0 + 1 + slot by
        rw [Nat.add_assoc, Nat.add_comm slot 1, ← Nat.add_assoc]]
      rw [hv0]
    rw [hvals, hvs]
    simp only [killGroupVals]
    rw [litTrue_append_four pre _ _ _ _ hs, fourAt_kill_eq a b c d P slot hs]
  have hlitP : ∀ u ∈ P,
      litTrue vals (parLit u slot par) = dotBit u (slotX a b c d slot) := by
    intro u hu
    rw [hvals, litTrue_append_of_bound (hpl u hu).2.1]
    exact (hpl u hu).2.2
  have hbndP : ∀ u ∈ P, LitBound vals (parLit u slot par) := by
    intro u hu
    rw [hvals]
    exact LitBound_mono_append (hpl u hu).2.1
  have hpart1 : ∀ u ∈ P,
      clauseOK vals [-(Int.ofNat (v0 + slot + 1)), -(parLit u slot par)] = true := by
    intro u hu
    rw [clauseOK_c2 vals hkpos (hpl u hu).1, hkval, hlitP u hu]
    by_cases hAll : allNot (slotX a b c d slot) P = true
    · rw [hAll]
      simp only [Bool.not_true, Bool.false_or]
      rw [(allNot_eq_true_iff (slotX a b c d slot) P).mp hAll u hu]
      rfl
    · rw [Bool.eq_false_iff.mpr hAll]
      simp only [Bool.not_false, Bool.true_or]
  have hOK1 : ((P.map (fun u => parLit u slot par)).map
      (fun p => [-(Int.ofNat (v0 + slot + 1)), -p])).all (clauseOK vals) = true := by
    rw [List.map_map]
    have hfun : (fun p => [-(Int.ofNat (v0 + slot + 1)), -p]) ∘
        (fun u => parLit u slot par) =
        (fun u => [-(Int.ofNat (v0 + slot + 1)), -(parLit u slot par)]) := rfl
    rw [hfun, List.all_map, List.all_eq_true]
    intro u hu
    exact hpart1 u hu
  have hOK2 : clauseOK vals ([Int.ofNat (v0 + slot + 1)] ++
      P.map (fun u => parLit u slot par)) = true := by
    rw [show [Int.ofNat (v0 + slot + 1)] ++ P.map (fun u => parLit u slot par)
        = Int.ofNat (v0 + slot + 1) :: P.map (fun u => parLit u slot par) from rfl]
    unfold clauseOK
    simp only [List.any_cons]
    by_cases hAll : allNot (slotX a b c d slot) P = true
    · rw [hkval, hAll]
      simp only [Bool.true_or]
    · have hKf : litTrue vals (Int.ofNat (v0 + slot + 1)) = false := by
        rw [hkval]; exact Bool.eq_false_iff.mpr hAll
      rw [hKf]
      simp only [Bool.false_or]
      obtain ⟨u, hu, hdot⟩ := allNot_false_exists (Bool.eq_false_iff.mpr hAll)
      have hpv : litTrue vals (parLit u slot par) = true := by
        rw [hlitP u hu]; exact hdot
      rw [List.any_map, List.any_eq_true]
      exact ⟨u, hu, hpv⟩
  have hOK : (killSlot P slot par (v0 + slot)).1.all (clauseOK vals) = true := by
    unfold killSlot
    dsimp only
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨hOK1, ?_⟩
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact hOK2
  refine ⟨hOK, ?_⟩
  intro cl hcl y hy
  unfold killSlot at hcl
  dsimp only at hcl
  rw [List.mem_append] at hcl
  rcases hcl with hcl1 | hcl2
  · rw [List.mem_map] at hcl1
    obtain ⟨p, hp, rfl⟩ := hcl1
    rw [List.mem_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact (LitBound_neg_of_pos hkpos).mpr hkbound
    · exact (LitBound_neg_of_pos (hpl u hu).1).mpr (hbndP u hu)
  · rw [List.mem_singleton] at hcl2
    subst hcl2
    rw [show ([Int.ofNat (v0 + slot + 1)] ++ P.map (fun u => parLit u slot par))
        = Int.ofNat (v0 + slot + 1) :: P.map (fun u => parLit u slot par) from rfl,
      List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hkbound
    · rw [List.mem_map] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact hbndP u hu

theorem killGroup_spec (a b c d : Nat) (P : List Nat) (pre : List Bool) (v0 : Nat)
    (hv0 : v0 = pre.length)
    (hpl : ∀ slot < 4, ∀ u ∈ P, 0 < parLit u slot parRecords ∧
        LitBound pre (parLit u slot parRecords) ∧
        litTrue pre (parLit u slot parRecords) = slotSem a b c d slot u)
    (hcov : allNot a P = true ∨ allNot b P = true ∨
            allNot c P = true ∨ allNot d P = true) :
    (killGroup P parRecords v0).1.all
        (clauseOK (pre ++ killGroupVals a b c d P)) = true ∧
    (∀ cl ∈ (killGroup P parRecords v0).1, ∀ y ∈ cl,
        LitBound (pre ++ killGroupVals a b c d P) y) := by
  set vals := pre ++ killGroupVals a b c d P with hvals
  have hplX : ∀ slot < 4, ∀ u ∈ P, 0 < parLit u slot parRecords ∧
      LitBound pre (parLit u slot parRecords) ∧
      litTrue pre (parLit u slot parRecords) = dotBit u (slotX a b c d slot) := by
    intro slot hs u hu
    have h := hpl slot hs u hu
    exact ⟨h.1, h.2.1, by rw [h.2.2, slotSem_eq_slotX a b c d u slot hs]⟩
  have h0 := killSlot_spec a b c d P parRecords pre v0 0 (by norm_num) hv0
    (fun u hu => hplX 0 (by norm_num) u hu)
  have h1 := killSlot_spec a b c d P parRecords pre v0 1 (by norm_num) hv0
    (fun u hu => hplX 1 (by norm_num) u hu)
  have h2 := killSlot_spec a b c d P parRecords pre v0 2 (by norm_num) hv0
    (fun u hu => hplX 2 (by norm_num) u hu)
  have h3 := killSlot_spec a b c d P parRecords pre v0 3 (by norm_num) hv0
    (fun u hu => hplX 3 (by norm_num) u hu)
  have hk0 : litTrue vals (Int.ofNat (v0 + 1)) =
      allNot (slotX a b c d 0) P := by
    have hvs : v0 + 1 = pre.length + 1 + 0 := by rw [hv0]
    rw [hvals, hvs]
    simp only [killGroupVals]
    rw [litTrue_append_four pre _ _ _ _ (by norm_num), fourAt_kill_eq a b c d P 0 (by norm_num)]
  have hk1 : litTrue vals (Int.ofNat (v0 + 2)) = allNot (slotX a b c d 1) P := by
    have hvs : v0 + 2 = pre.length + 1 + 1 := by rw [hv0]
    rw [hvals, hvs]
    simp only [killGroupVals]
    rw [litTrue_append_four pre _ _ _ _ (by norm_num), fourAt_kill_eq a b c d P 1 (by norm_num)]
  have hk2 : litTrue vals (Int.ofNat (v0 + 3)) = allNot (slotX a b c d 2) P := by
    have hvs : v0 + 3 = pre.length + 1 + 2 := by rw [hv0]
    rw [hvals, hvs]
    simp only [killGroupVals]
    rw [litTrue_append_four pre _ _ _ _ (by norm_num), fourAt_kill_eq a b c d P 2 (by norm_num)]
  have hk3 : litTrue vals (Int.ofNat (v0 + 4)) = allNot (slotX a b c d 3) P := by
    have hvs : v0 + 4 = pre.length + 1 + 3 := by rw [hv0]
    rw [hvals, hvs]
    simp only [killGroupVals]
    rw [litTrue_append_four pre _ _ _ _ (by norm_num), fourAt_kill_eq a b c d P 3 (by norm_num)]
  have hfinal : clauseOK vals [Int.ofNat (v0 + 1), Int.ofNat (v0 + 2),
      Int.ofNat (v0 + 3), Int.ofNat (v0 + 4)] = true := by
    unfold clauseOK
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hk0, hk1, hk2, hk3]
    rcases hcov with h | h | h | h
    · have h0' : allNot (slotX a b c d 0) P = true := by rw [slotX_zero]; exact h
      rw [h0']; simp only [Bool.true_or, Bool.or_true]
    · have h1' : allNot (slotX a b c d 1) P = true := by rw [slotX_one]; exact h
      rw [h1']; simp only [Bool.true_or, Bool.or_true]
    · have h2' : allNot (slotX a b c d 2) P = true := by rw [slotX_two]; exact h
      rw [h2']; simp only [Bool.true_or, Bool.or_true]
    · have h3' : allNot (slotX a b c d 3) P = true := by rw [slotX_three]; exact h
      rw [h3']; simp only [Bool.true_or, Bool.or_true]
  have hlen : vals.length = pre.length + 4 := by
    rw [hvals, List.length_append]
    simp only [killGroupVals, List.length_cons, List.length_nil]
  have hkbound0 : LitBound vals (Int.ofNat (v0 + 1)) := by
    rw [LitBound_ofNat_pos (by linarith), nat_add_one_sub_one, hlen, hv0]
    linarith
  have hkbound1 : LitBound vals (Int.ofNat (v0 + 2)) := by
    rw [LitBound_ofNat_pos (by linarith), nat_add_two_sub_one, hlen, hv0]
    linarith
  have hkbound2 : LitBound vals (Int.ofNat (v0 + 3)) := by
    rw [LitBound_ofNat_pos (by linarith), nat_add_three_sub_one, hlen, hv0]
    linarith
  have hkbound3 : LitBound vals (Int.ofNat (v0 + 4)) := by
    rw [LitBound_ofNat_pos (by linarith), nat_add_four_sub_one, hlen, hv0]
    linarith
  have hOK : (killGroup P parRecords v0).1.all (clauseOK vals) = true := by
    unfold killGroup
    dsimp only
    rw [List.all_append, List.all_append, List.all_append, List.all_append]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · simpa only [List.all_cons, List.all_nil, Bool.and_true] using hfinal
  refine ⟨hOK, ?_⟩
  intro cl hcl y hy
  unfold killGroup at hcl
  dsimp only at hcl
  simp only [List.mem_append, List.mem_singleton] at hcl
  rcases hcl with ⟨⟨⟨h0m | h1m⟩ | h2m⟩ | h3m⟩ | hfm
  · exact h0.2 cl h0m y hy
  · exact h1.2 cl h1m y hy
  · exact h2.2 cl h2m y hy
  · exact h3.2 cl h3m y hy
  · subst hfm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hkbound0
    · exact hkbound1
    · exact hkbound2
    · exact hkbound3


theorem killGroup_counter (P : List Nat) (par : List ParRec) (v : Nat) :
    (killGroup P par v).2 = v + 4 := by
  unfold killGroup killSlot
  rfl

theorem killAux_spec (a b c d : Nat) (hd : d = a ^^^ b ^^^ c) :
    ∀ (Ps : List (List Nat)) (extra : List Bool) (v : Nat),
      v = (PV a b c d).length + extra.length →
      (∀ P ∈ Ps, ∀ u ∈ P, u ∈ maskList) →
      (∀ P ∈ Ps, allNot a P = true ∨ allNot b P = true ∨
                 allNot c P = true ∨ allNot d P = true) →
      (killAux Ps parRecords v).1.all
        (clauseOK (PV a b c d ++ (extra ++
          Ps.flatMap (fun P => killGroupVals a b c d P)))) = true ∧
      (killAux Ps parRecords v).2 = v + 4 * Ps.length := by
  intro Ps
  induction Ps with
  | nil =>
      intro extra v hv hmem hcov
      simp only [killAux, List.flatMap_nil, List.append_nil, List.all_nil, List.length_nil,
        Nat.mul_zero, Nat.add_zero]
      exact ⟨trivial, trivial⟩
  | cons P Ps' ih =>
      intro extra v hv hmem hcov
      have hPmem : ∀ u ∈ P, u ∈ maskList := hmem P (by simp only [List.mem_cons, true_or])
      have hmem' : ∀ Q ∈ Ps', ∀ u ∈ Q, u ∈ maskList :=
        fun Q hQ u hu => hmem Q (by simp only [List.mem_cons]; exact Or.inr hQ) u hu
      have hcovP : allNot a P = true ∨ allNot b P = true ∨
          allNot c P = true ∨ allNot d P = true :=
        hcov P (by simp only [List.mem_cons, true_or])
      have hcov' : ∀ Q ∈ Ps', allNot a Q = true ∨ allNot b Q = true ∨
          allNot c Q = true ∨ allNot d Q = true :=
        fun Q hQ => hcov Q (by simp only [List.mem_cons]; exact Or.inr hQ)
      set pre := PV a b c d ++ extra with hpre
      have hvpre : v = pre.length := by rw [hv, hpre, List.length_append]
      have hpl : ∀ slot < 4, ∀ u ∈ P, 0 < parLit u slot parRecords ∧
          LitBound pre (parLit u slot parRecords) ∧
          litTrue pre (parLit u slot parRecords) = slotSem a b c d slot u := by
        intro slot hs u hu
        have hsemi := parLit_sem a b c d hd u (hPmem u hu) slot hs
        refine ⟨hsemi.1, ?_, ?_⟩
        · rw [hpre]; exact LitBound_mono_append hsemi.2.1
        · rw [hpre]; exact (litTrue_append_of_bound hsemi.2.1).trans hsemi.2.2
      have hg := killGroup_spec a b c d P pre v hvpre hpl hcovP
      simp only [killAux]
      set s := killGroup P parRecords v with hsdef
      set r := killAux Ps' parRecords s.2 with hrdef
      have hscount : s.2 = v + 4 := by
        rw [hsdef]; exact killGroup_counter P parRecords v
      have hv' : s.2 = (PV a b c d).length +
          (extra ++ killGroupVals a b c d P).length := by
        rw [hscount, hv]
        simp only [List.length_append, killGroupVals, List.length_cons, List.length_nil]
        rw [Nat.add_assoc]
      have hIH := ih (extra ++ killGroupVals a b c d P) s.2 hv' hmem' hcov'
      have hIHr : r.1.all (clauseOK (PV a b c d ++
            ((extra ++ killGroupVals a b c d P) ++
              Ps'.flatMap (fun P => killGroupVals a b c d P)))) = true ∧
          r.2 = s.2 + 4 * Ps'.length := by
        rw [hrdef]
        exact hIH
      have hvalsEq : PV a b c d ++ (extra ++
            (P :: Ps').flatMap (fun P => killGroupVals a b c d P)) =
          PV a b c d ++ ((extra ++ killGroupVals a b c d P) ++
            Ps'.flatMap (fun P => killGroupVals a b c d P)) := by
        simp only [List.flatMap_cons, List.append_assoc]
      have hsvals : PV a b c d ++ ((extra ++ killGroupVals a b c d P) ++
            Ps'.flatMap (fun P => killGroupVals a b c d P)) =
          (pre ++ killGroupVals a b c d P) ++
            Ps'.flatMap (fun P => killGroupVals a b c d P) := by
        simp only [pre, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [hvalsEq]
        rw [List.all_append, Bool.and_eq_true]
        constructor
        · rw [hsvals]
          exact all_clauseOK_mono_append hg.2 hg.1
        · exact hIHr.1
      · rw [hIHr.2, hscount]
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        linarith


theorem ltGroup_clause_bounds (xb yb : List Int) (x y : Nat) (vals : List Bool) (v : Nat)
    (hv : v = vals.length)
    (hxbnd : ∀ j < 20, LitBound vals (xb.getD j 0))
    (hybnd : ∀ j < 20, LitBound vals (yb.getD j 0))
    (hxbpos : ∀ j < 20, 0 < xb.getD j 0)
    (hybpos : ∀ j < 20, 0 < yb.getD j 0) :
    ∀ c ∈ (ltGroup xb yb v).1, ∀ lit ∈ c, LitBound (vals ++ cmpVals x y) lit := by
  intro c hc lit hlit
  set vals' := vals ++ cmpVals x y with hvals'
  have hnew : ∀ k, k < 20 → LitBound vals' (Int.ofNat (v + 1 + k)) := by
    intro k hk
    rw [LitBound_ofNat_pos (by linarith)]
    have hsub : v + 1 + k - 1 = v + k := by
      rw [show v + 1 + k = v + k + 1 by ring, Nat.add_sub_cancel]
    rw [hsub, hvals', List.length_append, cmpVals_length, ← hv]
    linarith
  have hnewpos : ∀ k, 0 < Int.ofNat (v + 1 + k) := fun k => int_ofNat_pos (by linarith)
  have hnxtb : ∀ k, k < 19 → LitBound vals' (Int.ofNat (v + 2 + k)) := by
    intro k hk
    have h := hnew (k + 1) (by linarith)
    rwa [show v + 1 + (k + 1) = v + 2 + k by ring] at h
  have hbmono : ∀ z, LitBound vals z → LitBound vals' z :=
    fun z h => LitBound_mono_append (extra := cmpVals x y) h
  unfold ltGroup at hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
    rcases hlit with rfl
    exact hnew 0 (by norm_num)
  · rw [List.mem_append] at hc
    rcases hc with hcb | hcl
    · rw [List.mem_flatMap] at hcb
      obtain ⟨k, hk, hkc⟩ := hcb
      have hk19 : k < 19 := List.mem_range.mp hk
      have hi20 : 19 - k < 20 := Nat.lt_succ_of_le (Nat.sub_le 19 k)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hkc
      rcases hkc with rfl | rfl | rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
        rcases hlit with rfl | rfl | rfl
        · exact (LitBound_neg_of_pos (hnewpos k)).mpr (hnew k (by linarith))
        · exact (LitBound_neg_of_pos (hxbpos (19 - k) hi20)).mpr
            (hbmono _ (hxbnd (19 - k) hi20))
        · exact hbmono _ (hybnd (19 - k) hi20)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
        rcases hlit with rfl | rfl | rfl | rfl
        · exact (LitBound_neg_of_pos (hnewpos k)).mpr (hnew k (by linarith))
        · exact (LitBound_neg_of_pos (hxbpos (19 - k) hi20)).mpr
            (hbmono _ (hxbnd (19 - k) hi20))
        · exact (LitBound_neg_of_pos (hybpos (19 - k) hi20)).mpr
            (hbmono _ (hybnd (19 - k) hi20))
        · exact hnxtb k hk19
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
        rcases hlit with rfl | rfl | rfl | rfl
        · exact (LitBound_neg_of_pos (hnewpos k)).mpr (hnew k (by linarith))
        · exact hbmono _ (hxbnd (19 - k) hi20)
        · exact hbmono _ (hybnd (19 - k) hi20)
        · exact hnxtb k hk19
    · simp only [List.mem_singleton] at hcl
      subst hcl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · have h := hnew 19 (by norm_num)
        rwa [show v + 1 + 19 = v + 20 by ring] at h
      · exact (LitBound_neg_of_pos (hxbpos 0 (by norm_num))).mpr
          (hbmono _ (hxbnd 0 (by norm_num)))
      · exact hbmono _ (hybnd 0 (by norm_num))
/-! ## Assembly: the sorted clause list is satisfied -/

theorem litRange_getD (off j : Nat) (hj : j < 20) :
    (litRange off).getD j 0 = Int.ofNat (j + off) := by
  unfold litRange
  exact getD_map_range (fun k => Int.ofNat (k + off)) 0 20 j hj

theorem dLits_getD (j : Nat) (hj : j < 20) :
    dLits.getD j 0 = Int.ofNat (62 + 2 * j) := by
  unfold dLits
  exact getD_map_range (fun k => Int.ofNat (62 + 2 * k)) 0 20 j hj

theorem add_const_sub_one (j c : Nat) : j + (c + 1) - 1 = j + c := by
  rw [← Nat.add_assoc, Nat.add_sub_cancel]

theorem clausesOK_sorted (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcover : ∀ i < 155, allNot a (WperpList.getD i []) = true ∨
      allNot b (WperpList.getD i []) = true ∨
      allNot c (WperpList.getD i []) = true ∨
      allNot d (WperpList.getD i []) = true) :
    clausesOK (allVals a b c d) genClauses = true := by
  have hd : d = a ^^^ b ^^^ c := by
    have h' : (a ^^^ b ^^^ c) ^^^ d = 0 := hsum
    calc d = 0 ^^^ d := (Nat.zero_xor d).symm
      _ = ((a ^^^ b ^^^ c) ^^^ (a ^^^ b ^^^ c)) ^^^ d := by rw [Nat.xor_self]
      _ = (a ^^^ b ^^^ c) ^^^ ((a ^^^ b ^^^ c) ^^^ d) := by rw [Nat.xor_assoc]
      _ = (a ^^^ b ^^^ c) ^^^ 0 := by rw [h']
      _ = a ^^^ b ^^^ c := Nat.xor_zero _
  -- allVals in base prefix form
  have hbaseEq : allVals a b c d = baseVals a b c ++
      (cmpAllVals a b c d ++ (parValsFlat a b c ++ killVals a b c d)) := by
    simp only [allVals, PV, pre0, List.append_assoc]
  -- base clauses
  have hbase1 : dClauses.all (clauseOK (allVals a b c d)) = true := by
    rw [hbaseEq]
    exact dClauses_clauseOK a b c (cmpAllVals a b c d ++ (parValsFlat a b c ++ killVals a b c d))
  have hbase2 : ([litRange 1, litRange 21, litRange 41, dLits]).all
      (clauseOK (allVals a b c d)) = true := by
    rw [hbaseEq]
    exact nonZeroClauses_clauseOK a b c d
      (cmpAllVals a b c d ++ (parValsFlat a b c ++ killVals a b c d))
      ha0 halt hb0 hblt hc0 hclt hd hd0 hdlt
  -- comparator values and bounds
  have hbaseA : ∀ j < 20, litTrue (baseVals a b c) (Int.ofNat (j + 1)) = a.testBit j := by
    intro j hj
    exact litTrue_base_A (a := a) (b := b) (c := c) (rest := []) hj
  have hbaseB : ∀ j < 20, litTrue (baseVals a b c) (Int.ofNat (j + 21)) = b.testBit j := by
    intro j hj
    exact litTrue_base_B (a := a) (b := b) (c := c) (rest := []) hj
  have hbaseC : ∀ j < 20, litTrue (baseVals a b c) (Int.ofNat (j + 41)) = c.testBit j := by
    intro j hj
    exact litTrue_base_C (a := a) (b := b) (c := c) (rest := []) hj
  have hbaseD : ∀ j < 20, litTrue (baseVals a b c) (Int.ofNat (62 + 2 * j)) =
      ((a.testBit j != b.testBit j) != c.testBit j) := by
    intro j hj
    exact litTrue_base_D (a := a) (b := b) (c := c) (rest := []) hj
  have hbndA : ∀ j < 20, LitBound (baseVals a b c) (Int.ofNat (j + 1)) := by
    intro j hj
    refine (LitBound_ofNat_pos (by linarith)).mpr ?_
    rw [nat_add_one_sub_one, baseVals_length]
    linarith
  have hbndB : ∀ j < 20, LitBound (baseVals a b c) (Int.ofNat (j + 21)) := by
    intro j hj
    refine (LitBound_ofNat_pos (by linarith)).mpr ?_
    rw [add_const_sub_one, baseVals_length]
    linarith
  have hbndC : ∀ j < 20, LitBound (baseVals a b c) (Int.ofNat (j + 41)) := by
    intro j hj
    refine (LitBound_ofNat_pos (by linarith)).mpr ?_
    rw [add_const_sub_one, baseVals_length]
    linarith
  have hbndD : ∀ j < 20, LitBound (baseVals a b c) (Int.ofNat (62 + 2 * j)) := by
    intro j hj
    refine (LitBound_ofNat_pos (by linarith)).mpr ?_
    have hsub : 62 + 2 * j - 1 = 61 + 2 * j := by
      rw [show 62 + 2 * j = (61 + 2 * j) + 1 by ring, Nat.add_sub_cancel]
    rw [hsub, baseVals_length]
    linarith
  -- ltAB
  have hAB : (ltGroup (litRange 1) (litRange 21) 100).1.all
      (clauseOK (baseVals a b c ++ cmpVals a b)) = true := by
    apply ltGroup_clauseOK (xb := litRange 1) (yb := litRange 21) (x := a) (y := b)
      (vals := baseVals a b c) (v := 100)
    · exact (baseVals_length a b c).symm
    · intro j hj
      rw [litRange_getD 1 j hj]
      exact hbaseA j hj
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact hbaseB j hj
    · intro j hj
      rw [litRange_getD 1 j hj]
      exact hbndA j hj
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact hbndB j hj
    · intro j hj
      rw [litRange_getD 1 j hj]
      exact int_ofNat_pos (by linarith)
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact int_ofNat_pos (by linarith)
    · exact hab
    · exact halt
    · exact hblt
  have hABbnd := ltGroup_clause_bounds (litRange 1) (litRange 21) a b
    (baseVals a b c) 100 (baseVals_length a b c).symm
    (fun j hj => by rw [litRange_getD 1 j hj]; exact hbndA j hj)
    (fun j hj => by rw [litRange_getD 21 j hj]; exact hbndB j hj)
    (fun j hj => by rw [litRange_getD 1 j hj]; exact int_ofNat_pos (by linarith))
    (fun j hj => by rw [litRange_getD 21 j hj]; exact int_ofNat_pos (by linarith))
  have hABall : (ltGroup (litRange 1) (litRange 21) 100).1.all
      (clauseOK (allVals a b c d)) = true := by
    have heq : allVals a b c d = (baseVals a b c ++ cmpVals a b) ++
        (cmpVals b c ++ (cmpVals c d ++ (parValsFlat a b c ++ killVals a b c d))) := by
      simp only [allVals, PV, pre0, cmpAllVals, List.append_assoc]
    rw [heq]
    exact all_clauseOK_mono_append hABbnd hAB
  -- ltBC
  have hBC : (ltGroup (litRange 21) (litRange 41) 120).1.all
      (clauseOK ((baseVals a b c ++ cmpVals a b) ++ cmpVals b c)) = true := by
    apply ltGroup_clauseOK (xb := litRange 21) (yb := litRange 41) (x := b) (y := c)
      (vals := baseVals a b c ++ cmpVals a b) (v := 120)
    · rw [List.length_append, baseVals_length, cmpVals_length]
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact litTrue_base_B (a := a) (b := b) (c := c) (rest := cmpVals a b) hj
    · intro j hj
      rw [litRange_getD 41 j hj]
      exact litTrue_base_C (a := a) (b := b) (c := c) (rest := cmpVals a b) hj
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact LitBound_mono_append (extra := cmpVals a b) (hbndB j hj)
    · intro j hj
      rw [litRange_getD 41 j hj]
      exact LitBound_mono_append (extra := cmpVals a b) (hbndC j hj)
    · intro j hj
      rw [litRange_getD 21 j hj]
      exact int_ofNat_pos (by linarith)
    · intro j hj
      rw [litRange_getD 41 j hj]
      exact int_ofNat_pos (by linarith)
    · exact hbc
    · exact hblt
    · exact hclt
  have hBCbnd := ltGroup_clause_bounds (litRange 21) (litRange 41) b c
    (baseVals a b c ++ cmpVals a b) 120
    (by rw [List.length_append, baseVals_length, cmpVals_length])
    (fun j hj => by rw [litRange_getD 21 j hj]; exact LitBound_mono_append (extra := cmpVals a b) (hbndB j hj))
    (fun j hj => by rw [litRange_getD 41 j hj]; exact LitBound_mono_append (extra := cmpVals a b) (hbndC j hj))
    (fun j hj => by rw [litRange_getD 21 j hj]; exact int_ofNat_pos (by linarith))
    (fun j hj => by rw [litRange_getD 41 j hj]; exact int_ofNat_pos (by linarith))
  have hBCall : (ltGroup (litRange 21) (litRange 41) 120).1.all
      (clauseOK (allVals a b c d)) = true := by
    have heq : allVals a b c d = ((baseVals a b c ++ cmpVals a b) ++ cmpVals b c) ++
        (cmpVals c d ++ (parValsFlat a b c ++ killVals a b c d)) := by
      simp only [allVals, PV, pre0, cmpAllVals, List.append_assoc]
    rw [heq]
    exact all_clauseOK_mono_append hBCbnd hBC
  -- ltCD
  have hCD_vals : (baseVals a b c ++ cmpVals a b) ++ cmpVals b c =
      baseVals a b c ++ (cmpVals a b ++ cmpVals b c) := List.append_assoc _ _ _
  have hCD : (ltGroup (litRange 41) dLits 140).1.all
      (clauseOK (((baseVals a b c ++ cmpVals a b) ++ cmpVals b c) ++ cmpVals c d)) = true := by
    apply ltGroup_clauseOK (xb := litRange 41) (yb := dLits) (x := c) (y := d)
      (vals := (baseVals a b c ++ cmpVals a b) ++ cmpVals b c) (v := 140)
    · rw [List.length_append, List.length_append, baseVals_length, cmpVals_length, cmpVals_length]
    · intro j hj
      rw [litRange_getD 41 j hj]
      rw [hCD_vals]
      exact litTrue_base_C (a := a) (b := b) (c := c)
        (rest := cmpVals a b ++ cmpVals b c) hj
    · intro j hj
      rw [dLits_getD j hj]
      rw [hCD_vals]
      rw [litTrue_base_D (a := a) (b := b) (c := c)
        (rest := cmpVals a b ++ cmpVals b c) hj]
      rw [hd, testBit_xor3]
    · intro j hj
      rw [litRange_getD 41 j hj]
      exact LitBound_mono_append (extra := cmpVals b c)
        (LitBound_mono_append (extra := cmpVals a b) (hbndC j hj))
    · intro j hj
      rw [dLits_getD j hj]
      exact LitBound_mono_append (extra := cmpVals b c)
        (LitBound_mono_append (extra := cmpVals a b) (hbndD j hj))
    · intro j hj
      rw [litRange_getD 41 j hj]
      exact int_ofNat_pos (by linarith)
    · intro j hj
      rw [dLits_getD j hj]
      exact int_ofNat_pos (by linarith)
    · exact hcd
    · exact hclt
    · exact hdlt
  have hCDbnd := ltGroup_clause_bounds (litRange 41) dLits c d
    ((baseVals a b c ++ cmpVals a b) ++ cmpVals b c) 140
    (by rw [List.length_append, List.length_append, baseVals_length, cmpVals_length, cmpVals_length])
    (fun j hj => by
      rw [litRange_getD 41 j hj]
      exact LitBound_mono_append (extra := cmpVals b c)
        (LitBound_mono_append (extra := cmpVals a b) (hbndC j hj)))
    (fun j hj => by
      rw [dLits_getD j hj]
      exact LitBound_mono_append (extra := cmpVals b c)
        (LitBound_mono_append (extra := cmpVals a b) (hbndD j hj)))
    (fun j hj => by rw [litRange_getD 41 j hj]; exact int_ofNat_pos (by linarith))
    (fun j hj => by rw [dLits_getD j hj]; exact int_ofNat_pos (by linarith))
  have hCDall : (ltGroup (litRange 41) dLits 140).1.all
      (clauseOK (allVals a b c d)) = true := by
    have heq : allVals a b c d = (((baseVals a b c ++ cmpVals a b) ++ cmpVals b c) ++
        cmpVals c d) ++ (parValsFlat a b c ++ killVals a b c d) := by
      simp only [allVals, PV, pre0, cmpAllVals, List.append_assoc]
    rw [heq]
    exact all_clauseOK_mono_append hCDbnd hCD
  -- parity clauses
  have hpar : parClauses.all (clauseOK (allVals a b c d)) = true := by
    have hspec := parAux_maskList_spec a b c d
    have heq : allVals a b c d = PV a b c d ++ killVals a b c d := rfl
    rw [heq]
    exact all_clauseOK_mono_append (vals := PV a b c d) (extra := killVals a b c d)
      (cs := parClauses) hspec.2.2.1 hspec.1
  -- kill clauses
  have hmemW : ∀ P ∈ WperpList, ∀ u ∈ P, u ∈ maskList := by
    intro P hP u hu
    apply mem_maskList_of_mem_Wperp
    rw [List.mem_flatten]
    exact ⟨P, hP, hu⟩
  have hcovW : ∀ P ∈ WperpList, allNot a P = true ∨ allNot b P = true ∨
      allNot c P = true ∨ allNot d P = true := by
    intro P hP
    obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hP
    have hi' : i < 155 := hi
    have hdg : WperpList.getD i [] = P := by
      rw [List.getD_eq_getElem WperpList [] hi, hPi]
    rw [← hdg]
    exact hcover i hi'
  have hkill : killClauses.all (clauseOK (allVals a b c d)) = true := by
    have hk := (killAux_spec a b c d hd WperpList [] vAfterPar
      (by rw [PV_length]; simp only [List.length_nil, Nat.add_zero])
      hmemW hcovW).1
    exact hk
  -- combine
  unfold genClauses clausesOK
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hbase1, hbase2⟩, hABall⟩, hBCall⟩, hCDall⟩, hpar⟩, hkill⟩

end S0Mask
