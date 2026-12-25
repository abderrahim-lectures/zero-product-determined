import Research.Zpd.AffineRankMonomialS0Block

/-!
# Soundness of the bit-sliced universal certificates
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

lemma bool_not_eq_true_iff (b : Bool) : ((!b) = true) ↔ (b = false) := by
  cases b <;> simp

/-! ## Bit-table lemmas -/

lemma fullMask_testBit (n x : Nat) (hx : x < 2^n) :
    (fullMask n).testBit x = true := by
  unfold fullMask
  have h1 : (1 <<< n) = 2^n := by simp [Nat.shiftLeft_eq]
  have h2 : (1 <<< (1 <<< n)) = 2^(2^n) := by simp [Nat.shiftLeft_eq, h1]
  rw [h2, Nat.testBit_two_pow_sub_one]
  simp only [hx]
  rfl

lemma FULL16_testBit (y : Nat) (hy : y < 2^16) : FULL16.testBit y = true :=
  fullMask_testBit 16 y hy

lemma testBit_not_full (a y : Nat) (hy : y < 2^16) :
    (FULL16 ^^^ a).testBit y = (!a.testBit y) := by
  rw [Nat.testBit_xor, FULL16_testBit y hy]
  cases a.testBit y <;> rfl

lemma xorBitsRange_split (u x : Nat) :
    ∀ (j k l : Nat),
      xorBitsRange u x j (k + l) =
        xor (xorBitsRange u x j k) (xorBitsRange u x (j + k) l) := by
  intro j k
  induction k generalizing j with
  | zero =>
      intro l
      simp [xorBitsRange, Bool.xor_comm]
  | succ k ih =>
      intro l
      have hsucc : (k+1) + l = (k + l) + 1 := by ring
      rw [hsucc]
      simp only [xorBitsRange]
      rw [ih (j+1)]
      have hj : j + (k+1) = (j + 1) + k := by ring
      rw [hj]
      rw [Bool.xor_assoc]

lemma xorBitsRange_high_eq (hb u s y : Nat)
    (hs : s = hb * 2^16 + y) (hy : y < 2^16) :
    xorBitsRange u s 16 4 = hiParity hb u := by
  subst hs
  simp only [xorBitsRange, hiParity, Nat.testBit_shiftRight, Nat.testBit_and]
  have hbit : ∀ k : Nat, k < 4 →
      (hb * 2^16 + y).testBit (16 + k) = hb.testBit k := by
    intro k hk
    rw [Nat.mul_comm hb (2^16), Nat.testBit_two_pow_mul_add hb hy (16 + k)]
    have hge : 16 ≤ 16 + k := by linarith
    simp [hge]
  have h0 := hbit 0 (by norm_num)
  have h1 := hbit 1 (by norm_num)
  have h2 := hbit 2 (by norm_num)
  have h3 := hbit 3 (by norm_num)
  simp only [h0, h1, h2, h3, Nat.add_zero, Nat.reduceAdd, Bool.false_xor,
    Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

lemma xorBitsRange_congr (u x y j k : Nat)
    (h : ∀ t < k, x.testBit (j+t) = y.testBit (j+t)) :
    xorBitsRange u x j k = xorBitsRange u y j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      simp only [xorBitsRange]
      have h0 : x.testBit j = y.testBit j := by simpa using h 0 (by linarith)
      rw [h0]
      rw [ih (j+1) (fun t ht => by
        have ht' : j + (t+1) = (j+1)+t := by ring
        rw [← ht']
        exact h (t+1) (by linarith))]

lemma xorBitsRange_low_eq (u hb y : Nat) (hy : y < 2^16) :
    xorBitsRange u (hb * 2^16 + y) 0 16 = xorBitsRange u y 0 16 := by
  apply xorBitsRange_congr
  intro t ht
  have ht' : 0 + t = t := Nat.zero_add t
  rw [ht']
  rw [Nat.mul_comm hb (2^16), Nat.testBit_two_pow_mul_add hb hy t]
  have hlt : t < 16 := by linarith
  simp [hlt]

/-- `dotBit u x` is the mod-2 dot product of the twenty bit vectors `u, x`. -/
def dotBit (u x : Nat) : Bool := xorBits (u &&& x) 20

lemma parityBlock_testBit (hb u y : Nat) (hb16 : hb < 16) (hy : y < 2^16) :
    (parityBlock hb u).testBit y = dotBit u (hb * 2^16 + y) := by
  unfold parityBlock dotBit
  have hlow : (xorIndexed u 0 coordMasks16).testBit y =
      xorBitsRange u y 0 16 := by
    unfold coordMasks16 S0Bits.coordMasks
    exact testBit_xorIndexed_masksFrom u y 16 0 16 hy (by linarith)
  have hlowS : (xorIndexed u 0 coordMasks16).testBit y =
      xorBitsRange u (hb * 2^16 + y) 0 16 := by
    rw [hlow, ← xorBitsRange_low_eq u hb y hy]
  have hsplit := xorBitsRange_split u (hb * 2^16 + y) 0 16 4
  have h20 : xorBits (u &&& (hb * 2^16 + y)) 20 =
      xorBitsRange u (hb * 2^16 + y) 0 20 :=
    (xorBitsRange_eq_xorBits u (hb * 2^16 + y) 20).symm
  rw [h20, hsplit, xorBitsRange_high_eq hb u (hb * 2^16 + y) y rfl hy]
  by_cases hp : hiParity hb u = true
  · rw [if_pos hp, testBit_not_full _ y hy, hlowS, hp]
    cases xorBitsRange u (hb * 2^16 + y) 0 16 <;> rfl
  · have hpf : hiParity hb u = false := Bool.eq_false_iff.mpr hp
    rw [if_neg hp, hlowS, hpf]
    cases xorBitsRange u (hb * 2^16 + y) 0 16 <;> rfl


/-- All equations in `W` vanish at `x`. -/
def allNot (x : Nat) (W : List Nat) : Bool :=
  W.foldl (fun acc u => acc && (!(dotBit u x))) true

lemma foldl_kill_testBit (hb y : Nat) (W : List Nat) (hb16 : hb < 16) (hy : y < 2^16)
    (a : Nat) :
    (W.foldl (fun acc u => acc &&& (FULL16 ^^^ parityBlock hb u)) a).testBit y =
      W.foldl (fun acc u => acc && (!(dotBit u (hb * 2^16 + y))))
        (a.testBit y) := by
  induction W generalizing a with
  | nil => rfl
  | cons u us ih =>
      simp only [List.foldl_cons]
      rw [ih (a &&& (FULL16 ^^^ parityBlock hb u))]
      rw [Nat.testBit_and, testBit_not_full _ y hy,
          parityBlock_testBit hb u y hb16 hy]

lemma killsMask_testBit (hb y : Nat) (W : List Nat) (hb16 : hb < 16) (hy : y < 2^16) :
    (killsMask hb W).testBit y = allNot (hb * 2^16 + y) W := by
  unfold killsMask allNot
  rw [foldl_kill_testBit hb y W hb16 hy FULL16]
  rw [FULL16_testBit y hy]

/-! ## Boolean branch operations -/

def andBoolBr : Nat → List Bool → Bool
  | _, [] => true
  | br, b::bs =>
      (if br.testBit 0 then b else true) && andBoolBr (br >>> 1) bs

def xorBoolBr : Nat → List Bool → Bool
  | _, [] => false
  | br, b::bs =>
      (if br.testBit 0 then b else false) ^^ xorBoolBr (br >>> 1) bs

def badBranchBool (br : Nat) (ks : List Bool) (rows : List (List Bool)) : Bool :=
  let consistent := rows.foldl (fun acc row => acc && (!(xorBoolBr br row))) true
  let forbidden := andBoolBr br ks || andBoolBr (br ^^^ 31) ks
  consistent && (!forbidden)

def badBoolLoop (ks : List Bool) (rows : List (List Bool)) : Nat → Bool → Bool
  | 0, acc => acc
  | br+1, acc => badBoolLoop ks rows br (acc || badBranchBool br ks rows)

lemma andBr_testBit (br y : Nat) (tables : List Nat) (hy : y < 2^16) :
    (andBr br tables).testBit y =
      andBoolBr br (tables.map (fun t => t.testBit y)) := by
  induction tables generalizing br with
  | nil => simp [andBr, andBoolBr, FULL16_testBit y hy]
  | cons t ts ih =>
      simp only [andBr, andBoolBr, List.map_cons]
      rw [Nat.testBit_and, ih (br >>> 1)]
      split_ifs with hb
      · simp [FULL16_testBit y hy]
      · simp [FULL16_testBit y hy]

lemma xorBr_testBit (br y : Nat) (tables : List Nat) :
    (xorBr br tables).testBit y =
      xorBoolBr br (tables.map (fun t => t.testBit y)) := by
  induction tables generalizing br with
  | nil => simp [xorBr, xorBoolBr]
  | cons t ts ih =>
      simp only [xorBr, xorBoolBr, List.map_cons]
      rw [Nat.testBit_xor, ih (br >>> 1)]
      split_ifs with hb <;> simp

lemma foldl_consistent_testBit (br : Nat) (rows : List (List Nat))
    (y : Nat) (hy : y < 2^16) (a : Nat) :
    (rows.foldl (fun acc row => acc &&& (FULL16 ^^^ xorBr br row)) a).testBit y =
      rows.foldl
        (fun acc row => acc && (!(xorBoolBr br (row.map (fun t => t.testBit y)))))
        (a.testBit y) := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rs ih =>
      simp only [List.foldl_cons]
      rw [ih (a &&& (FULL16 ^^^ xorBr br row))]
      rw [Nat.testBit_and, testBit_not_full _ y hy, xorBr_testBit]

lemma badBranch_testBit (br : Nat) (ks : List Nat) (rows : List (List Nat))
    (y : Nat) (hy : y < 2^16) :
    (badBranch br ks rows).testBit y =
      badBranchBool br (ks.map (fun t => t.testBit y))
        (rows.map (fun row => row.map (fun t => t.testBit y))) := by
  unfold badBranch badBranchBool
  dsimp only
  rw [Nat.testBit_and, testBit_not_full _ y hy]
  rw [foldl_consistent_testBit br rows y hy FULL16, FULL16_testBit y hy]
  rw [List.foldl_map]
  rw [Nat.testBit_or, andBr_testBit br y ks hy, andBr_testBit (br ^^^ 31) y ks hy]

lemma badLoop_testBit (ks : List Nat) (rows : List (List Nat))
    (n : Nat) (acc y : Nat) (hy : y < 2^16) :
    (badLoop ks rows n acc).testBit y =
      badBoolLoop (ks.map (fun t => t.testBit y))
        (rows.map (fun row => row.map (fun t => t.testBit y)))
        n (acc.testBit y) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
      unfold badLoop
      rw [ih (acc ||| badBranch n ks rows)]
      rw [Nat.testBit_or, badBranch_testBit n ks rows y hy]
      rfl

/-- Semantic good-set condition for one certificate and a code `s`. -/
def GoodNat (c : SCert) (s : Nat) : Prop :=
  let ks := c.ws.map (fun W => allNot s W)
  let rows := c.dmask.map (fun row => row.map (fun dm => dotBit dm s))
  ∀ br < 32,
    rows.foldl (fun acc row => acc && (!(xorBoolBr br row))) true = true →
    (andBoolBr br ks = true ∨ andBoolBr (br ^^^ 31) ks = true)

lemma badBoolLoop_spec (ks : List Bool) (rows : List (List Bool)) :
    ∀ (n : Nat) (acc : Bool),
      badBoolLoop ks rows n acc = false ↔
        (acc = false ∧ ∀ br < n, badBranchBool br ks rows = false) := by
  intro n
  induction n with
  | zero =>
      intro acc
      simp [badBoolLoop]
  | succ n ih =>
      intro acc
      unfold badBoolLoop
      rw [ih (acc || badBranchBool n ks rows)]
      constructor
      · rintro ⟨hacc, hbr⟩
        have hnf : acc = false ∧ badBranchBool n ks rows = false :=
          Bool.or_eq_false_iff.mp hacc
        refine ⟨hnf.1, ?_⟩
        intro br hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
        · exact hbr br h
        · rw [heq]; exact hnf.2
      · rintro ⟨hacc, hbr⟩
        have hnf : (acc || badBranchBool n ks rows) = false := by
          have hn := hbr n (Nat.lt_succ_self n)
          rw [hacc, hn]
          rfl
        refine ⟨hnf, ?_⟩
        intro br hlt
        exact hbr br (Nat.lt_succ_of_lt hlt)

lemma badBranchBool_eq_false (br : Nat) (ks : List Bool) (rows : List (List Bool))
    (hcons : rows.foldl (fun acc row => acc && (!(xorBoolBr br row))) true = true) :
    badBranchBool br ks rows = false ↔
      (andBoolBr br ks = true ∨ andBoolBr (br ^^^ 31) ks = true) := by
  unfold badBranchBool
  rw [hcons]
  cases h1 : andBoolBr br ks <;> cases h2 : andBoolBr (br ^^^ 31) ks <;>
    simp [Bool.or_eq_true, h1, h2]

lemma validMaskCert_testBit (hb : Nat) (hb16 : hb < 16)
    (c : SCert) (y : Nat) (hy : y < 2^16) :
    (validMaskCert hb c).testBit y = true ↔ GoodNat c (hb * 2^16 + y) := by
  unfold validMaskCert
  have hmap1 : (c.ws.map (fun W => killsMask hb W)).map (fun t => t.testBit y) =
      c.ws.map (fun W => allNot (hb * 2^16 + y) W) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro W _
    exact killsMask_testBit hb y W hb16 hy
  have hmap2 :
      (c.dmask.map (fun row => row.map (parityBlock hb))).map
        (fun row => row.map (fun t => t.testBit y)) =
      c.dmask.map (fun row => row.map (fun dm => dotBit dm (hb * 2^16 + y))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row _
    show (row.map (parityBlock hb)).map (fun t => t.testBit y) =
      row.map (fun dm => dotBit dm (hb * 2^16 + y))
    rw [List.map_map]
    apply List.map_congr_left
    intro dm _
    exact parityBlock_testBit hb dm y hb16 hy
  rw [testBit_not_full _ y hy, badLoop_testBit _ _ 32 0 y hy, hmap1, hmap2]
  simp only [Nat.zero_testBit]
  rw [bool_not_eq_true_iff]
  rw [badBoolLoop_spec]
  constructor
  · rintro ⟨_, hbr⟩ br hlt hcons
    have hf := hbr br hlt
    exact (badBranchBool_eq_false br _ _ hcons).mp hf
  · intro hgood
    refine ⟨rfl, ?_⟩
    intro br hlt
    unfold GoodNat at hgood
    have hg := hgood br hlt
    by_cases hc : (List.foldl (fun acc row => acc && !xorBoolBr br row) true
        (List.map (fun row => List.map (fun dm => dotBit dm (hb * 2^16 + y)) row) c.dmask)) = true
    · have hf := hg hc
      unfold badBranchBool
      dsimp only
      rw [hc]
      rcases hf with h | h
      · rw [h, Bool.true_or, Bool.not_true]
        rfl
      · rw [h, Bool.or_true, Bool.not_true]
        rfl
    · have hcf : (List.foldl (fun acc row => acc && !xorBoolBr br row) true
          (List.map (fun row => List.map (fun dm => dotBit dm (hb * 2^16 + y)) row) c.dmask)) = false :=
        Bool.eq_false_iff.mpr hc
      unfold badBranchBool
      rw [hcf]
      rfl

end S0Finite
end Monomial
end ZpdAffineRank

