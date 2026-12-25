import Research.Zpd.AffineRankA4Main
import Mathlib.Tactic.Sat.FromLRAT
import Research.Zpd.AffineRankA4A3F2Cert

open Matrix ZpdAffineRank ZpdPaperAudit
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace A3F2Cert

/-! ## Merged from Small.lean -/

abbrev F2 := ZMod 2

/-! ## Basic algebra over `ZMod 2` -/

lemma zmod2_cases (a : F2) : a = 0 ∨ a = 1 := by
  have hval : a.val < 2 := ZMod.val_lt a
  have hcast : ((a.val : ℕ) : F2) = a := ZMod.natCast_zmod_val a
  interval_cases a.val
  · left
    rw [← hcast]
    rfl
  · right
    rw [← hcast]
    rfl

lemma zmod2_one_add_one : (1 : F2) + 1 = 0 := by
  have h1 : ((1 : ℕ) : F2) = (1 : F2) := Nat.cast_one
  have h2 : ((1 + 1 : ℕ) : F2) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self' 1
  rw [← h1]
  calc ((1 : ℕ) : F2) + ((1 : ℕ) : F2)
      = ((1 + 1 : ℕ) : F2) := by rw [Nat.cast_add]
    _ = 0 := h2

def f2b (b : Bool) : F2 := if b then 1 else 0

lemma f2b_false : f2b false = 0 := rfl

lemma f2b_true : f2b true = 1 := rfl

lemma f2b_add (a b : Bool) : f2b a + f2b b = f2b (a ^^ b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact zmod2_one_add_one

lemma f2b_mul (a b : Bool) : f2b a * f2b b = f2b (a && b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rfl

lemma f2b_inj {a b : Bool} (h : f2b a = f2b b) : a = b := by
  have h10 : (1 : F2) ≠ 0 := one_ne_zero
  have h01 : (0 : F2) ≠ 1 := fun h' => h10 h'.symm
  cases a <;> cases b
  · rfl
  · exact absurd h (by rw [f2b_false, f2b_true]; exact h01)
  · exact absurd h.symm (by rw [f2b_false, f2b_true]; exact h01)
  · rfl

lemma f2b_eq_zero_iff (b : Bool) : f2b b = 0 ↔ b = false := by
  cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor
    · intro h
      exact absurd h (by rw [f2b_true]; exact one_ne_zero)
    · intro h
      exact Bool.noConfusion h

def bitOf (a : F2) : Bool := if a = 0 then false else true

lemma f2b_bitOf (a : F2) : f2b (bitOf a) = a := by
  rcases zmod2_cases a with rfl | rfl
  · rfl
  · have h : (1 : F2) ≠ 0 := one_ne_zero
    unfold bitOf
    rw [if_neg h]
    rfl

lemma bitOf_eq_false_iff (a : F2) : bitOf a = false ↔ a = 0 := by
  rw [← f2b_eq_zero_iff, f2b_bitOf]

lemma bitOf_add (a b : F2) : bitOf (a + b) = (bitOf a ^^ bitOf b) := by
  apply f2b_inj
  rw [f2b_bitOf, ← f2b_add, f2b_bitOf, f2b_bitOf]

lemma bitOf_zero : bitOf (0 : F2) = false := by
  unfold bitOf
  rw [if_pos rfl]

lemma bitOf_one : bitOf (1 : F2) = true := by
  unfold bitOf
  rw [if_neg one_ne_zero]

/-! ## Boolean xor lists -/

def xorL (l : List Bool) : Bool := l.foldl (fun acc b => acc ^^ b) false

lemma foldl_xor_eq (l : List Bool) (x : Bool) :
    l.foldl (fun acc b => acc ^^ b) x = (x ^^ xorL l) := by
  induction l generalizing x with
  | nil =>
      unfold xorL
      rw [List.foldl_nil, List.foldl_nil, Bool.xor_false]
  | cons b bs ih =>
      rw [List.foldl_cons]
      have hb : xorL (b :: bs) = (b ^^ xorL bs) := by
        unfold xorL
        rw [List.foldl_cons, Bool.false_xor]
        exact ih b
      rw [hb, ih (x ^^ b), Bool.xor_assoc]

lemma xorL_nil : xorL [] = false := rfl

lemma xorL_cons (b : Bool) (bs : List Bool) :
    xorL (b :: bs) = (b ^^ xorL bs) := by
  unfold xorL
  rw [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_eq bs b

lemma xorL_append (l1 l2 : List Bool) :
    xorL (l1 ++ l2) = (xorL l1 ^^ xorL l2) := by
  unfold xorL
  rw [List.foldl_append]
  exact foldl_xor_eq l2 (xorL l1)

lemma f2b_sum_eq_xorL (l : List Bool) :
    (l.map f2b).sum = f2b (xorL l) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      rw [List.map_cons, List.sum_cons, ih, xorL_cons, f2b_add]

lemma sum_fin_f2b (n : Nat) : ∀ (b : Nat → Bool),
    (∑ j : Fin n, f2b (b j.val)) = f2b (xorL ((List.range n).map b)) := by
  induction n with
  | zero =>
      intro b
      simp only [Fin.sum_univ_zero, List.range_zero, List.map_nil, xorL_nil, f2b_false]
  | succ n ih =>
      intro b
      rw [Fin.sum_univ_succ]
      have h0 : f2b (b (0 : Fin (n + 1)).val) = f2b (b 0) := rfl
      have hshift : (∑ i : Fin n, f2b (b (Fin.succ i).val)) =
          ∑ i : Fin n, f2b (b (i.val + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rfl
      rw [h0, hshift, ih (fun j => b (j + 1))]
      rw [List.range_succ_eq_map, List.map_cons]
      have hmap : List.map b (List.map Nat.succ (List.range n)) =
          List.map (fun j => b (j + 1)) (List.range n) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        rfl
      rw [hmap, xorL_cons]
      exact f2b_add (b 0) (xorL (List.map (fun j => b (j + 1)) (List.range n)))

lemma xorL_and_filter (A B : Nat → Bool) : ∀ (l : List Nat),
    xorL (l.map (fun j => (A j && B j))) = xorL ((l.filter A).map B) := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : A a = true
      · simp only [List.map_cons, List.filter_cons, h, if_true, Bool.true_and,
          xorL_cons]
        rw [ih]
      · have hf : A a = false := by
          cases ha : A a with
          | false => rfl
          | true => exact absurd ha h
        simp only [List.map_cons, List.filter_cons, hf, Bool.false_eq_true, if_false,
          Bool.false_and, xorL_cons, Bool.false_xor]
        exact ih

lemma mod2_succ_eq_not (n : Nat) :
    ((n + 1) % 2 == 1) = (!(n % 2 == 1)) := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by
    by_cases h0 : n % 2 = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < n % 2 := Nat.pos_of_ne_zero h0
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hpos)
  rcases hcases with h0 | h1
  · have h : (n + 1) % 2 = 1 := by
      rw [Nat.add_mod, h0]
    rw [h, h0]
    rfl
  · have h : (n + 1) % 2 = 0 := by
      rw [Nat.add_mod, h1]
    rw [h, h1]
    rfl

lemma xorL_map_eq_odd (l : List Nat) (p : Nat → Bool) :
    xorL (l.map p) = ((l.filter p).length % 2 == 1) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      cases hp : p a with
      | false =>
          simp only [List.map_cons, List.filter_cons, hp, Bool.false_eq_true, if_false,
            xorL_cons, Bool.false_xor]
          exact ih
      | true =>
          simp only [List.map_cons, List.filter_cons, hp, if_true, xorL_cons,
            Bool.true_xor, List.length_cons, ih]
          exact (mod2_succ_eq_not (List.length (List.filter p rest))).symm

/-! ## Literal semantics -/

def litTrue (b : Nat → Bool) : Int → Bool
  | Int.ofNat 0 => b 0
  | Int.ofNat (k + 1) => b k
  | Int.negSucc k => !(b k)

lemma litTrue_ofNat_pos (b : Nat → Bool) {k : Nat} (hk : 0 < k) :
    litTrue b (Int.ofNat k) = b (k - 1) := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ j =>
      have hsub : j + 1 - 1 = j := by rfl
      rw [hsub]
      rfl

lemma litTrue_neg_pos (b : Nat → Bool) {x : Int} (hx : 0 < x) :
    litTrue b (-x) = !(litTrue b x) := by
  cases x with
  | ofNat k =>
      cases k with
      | zero => exact absurd hx (Int.lt_irrefl 0)
      | succ j =>
          have hneg : -Int.ofNat (j + 1) = Int.negSucc j := by
            rw [Int.negSucc_eq]
            rfl
          rw [hneg]
          rfl
  | negSucc j =>
      have hnot : ¬ ((0 : Int) < Int.negSucc j) := by
        exact Int.not_lt.mpr (le_of_lt (Int.negSucc_lt_zero j))
      exact absurd hx hnot

/-! ## Matrix masks -/

def basisMaskList : List Nat :=
  [2, 4, 8, 32, 64, 128, 512, 1024, 2048, 8192, 16384, 32768, 65536, 131072,
   1048576, 4194304, 8388608, 16777216, 67108864, 134217728, 3146496, 50343936,
   101056512]

def basisMaskN (j : Nat) : Nat := basisMaskList.getD j 0

def basisMask (j : Fin 23) : Nat := basisMaskN j.val

def matrixMaskOfCoeff (m : Nat) : Nat :=
  (List.range 23).foldl
    (fun acc j => if m.testBit j then acc ^^^ basisMaskN j else acc) 0

def orthBit (mm w r : Nat) : Bool :=
  xorL ((List.range 4).map (fun c => (mm.testBit (4 * r + c) && w.testBit c)))

def vecOrthZero (mm w : Nat) : Bool :=
  (List.range 7).all (fun r => !(orthBit mm w r))

def planeU : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
   5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7]

def planeV : List Nat :=
  [2, 4, 6, 8, 10, 12, 14, 4, 5, 8, 9, 12, 13, 4, 5, 8, 9, 12, 13, 8, 9, 10, 11,
   8, 9, 10, 11, 8, 9, 10, 11, 8, 9, 10, 11]

def KLmask : List (List Nat) :=
  [[2, 4, 16, 32, 128, 256, 1024, 2048, 32768, 65536, 262144, 524288],
   [1, 4, 8, 32, 64, 256, 512, 2048, 8192, 65536, 524288],
   [3, 4, 24, 32, 192, 256, 1536, 2048, 65536, 524288, 4194304],
   [1, 2, 8, 16, 64, 128, 512, 1024, 8192, 32768, 262144, 4194304],
   [2, 5, 16, 40, 128, 320, 1024, 2560, 32768, 262144, 4726784],
   [1, 6, 8, 48, 64, 384, 512, 3072, 8192, 98304, 786432],
   [3, 5, 24, 40, 192, 320, 1536, 2560, 98304, 786432, 4194304],
   [4, 32, 256, 2048, 4096, 16384, 65536, 131072, 524288],
   [4, 32, 256, 2048, 49152, 65536, 393216, 524288, 6305280],
   [2, 16, 128, 1024, 4096, 16384, 32768, 131072, 262144, 6300160],
   [2, 16, 128, 1024, 32768, 81920, 262144, 655360, 6433280],
   [6, 48, 384, 3072, 4096, 16384, 98304, 131072, 786432],
   [6, 48, 384, 3072, 49152, 81920, 393216, 655360, 6305280],
   [4, 32, 256, 2048, 12288, 65536, 524288, 1048576, 2097152],
   [4, 32, 256, 2048, 65536, 524288, 1081472, 2360320, 4329472],
   [2, 16, 128, 1024, 12288, 32768, 262144, 1048576, 2097152, 4329472],
   [2, 16, 128, 1024, 32768, 262144, 1114368, 2623488, 4857856],
   [6, 48, 384, 3072, 12288, 98304, 786432, 1048576, 2097152],
   [6, 48, 384, 3072, 98304, 786432, 1081472, 2360320, 4329472],
   [1, 8, 64, 512, 4096, 8192, 16384, 131072, 1048576, 2097152],
   [1, 8, 64, 512, 8192, 81920, 655360, 1065216, 2230272],
   [5, 40, 320, 2560, 4096, 16384, 131072, 1114176, 2621952],
   [5, 40, 320, 2560, 12288, 81920, 655360, 1048576, 2097152],
   [1, 8, 64, 512, 8192, 49152, 393216, 1065088, 2229248, 4329472],
   [1, 8, 64, 512, 8192, 114688, 917504, 1065344, 2231296],
   [5, 40, 320, 2560, 49152, 393216, 1130688, 2754048, 4861952],
   [5, 40, 320, 2560, 114688, 917504, 1081472, 2360320, 4329472],
   [3, 24, 192, 1536, 4096, 16384, 131072, 1081408, 2359808, 4194304],
   [3, 24, 192, 1536, 81920, 655360, 1098048, 2492928, 4194304],
   [7, 56, 448, 3584, 4096, 16384, 131072, 1146944, 2884096],
   [7, 56, 448, 3584, 81920, 655360, 1081472, 2360320, 4329472],
   [3, 24, 192, 1536, 12288, 49152, 393216, 1048576, 2097152, 4194304],
   [3, 24, 192, 1536, 114688, 917504, 1097984, 2492416, 4194304],
   [7, 56, 448, 3584, 49152, 393216, 1114304, 2622976, 4730880],
   [7, 56, 448, 3584, 12288, 114688, 917504, 1048576, 2097152]]

def allKLOrth : Bool :=
  (List.range 35).all (fun i =>
    (KLmask.getD i []).all (fun bv =>
      let mm := matrixMaskOfCoeff bv
      vecOrthZero mm (planeU.getD i 0) && vecOrthZero mm (planeV.getD i 0)))

lemma allKLOrth_true : allKLOrth = true := rfl

noncomputable def matOfCoeff (c : Fin 23 → F2) : Mat74 F2 :=
  ∑ j : Fin 23, c j • ZpdAffineA3.K3Data.K3Basis (K := F2) j

noncomputable def coeffOfMask (m : Nat) : Fin 23 → F2 :=
  fun j => f2b (m.testBit j.val)

noncomputable def matOfMask (m : Nat) : Mat74 F2 :=
  matOfCoeff (coeffOfMask m)

noncomputable def wvec (w : Nat) : Fin 4 → F2 :=
  fun c => f2b (w.testBit c.val)

noncomputable def entryOK (j : Fin 23) (r : Fin 7) (c : Fin 4) : Bool :=
  (ZpdAffineA3.K3Data.K3Basis (K := F2) j r c) == (f2b ((basisMask j).testBit (4 * r.val + c.val)))

noncomputable def checkEntry : Bool :=
  (List.finRange 23).all (fun j => (List.finRange 7).all (fun r => (List.finRange 4).all (fun c =>
    entryOK j r c)))

lemma checkEntry_true : checkEntry = true := rfl

lemma entryOK_true (j : Fin 23) (r : Fin 7) (c : Fin 4) : entryOK j r c = true := by
  have hc : checkEntry = true := checkEntry_true
  unfold checkEntry at hc
  have h1 := (List.all_eq_true.mp hc) j (List.mem_finRange j)
  have h2 := (List.all_eq_true.mp h1) r (List.mem_finRange r)
  exact (List.all_eq_true.mp h2) c (List.mem_finRange c)

lemma K3Basis_entry (j : Fin 23) (r : Fin 7) (c : Fin 4) :
    ZpdAffineA3.K3Data.K3Basis (K := F2) j r c =
      f2b ((basisMask j).testBit (4 * r.val + c.val)) := by
  have h := entryOK_true j r c
  unfold entryOK at h
  exact beq_iff_eq.mp h

lemma testBit_foldl_mask (m idx : Nat) :
    (matrixMaskOfCoeff m).testBit idx =
      xorL ((List.range 23).map (fun j => m.testBit j && (basisMaskN j).testBit idx)) := by
  have aux : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a j => if m.testBit j then a ^^^ basisMaskN j else a) acc).testBit idx =
        (acc.testBit idx ^^
          xorL (l.map (fun j => m.testBit j && (basisMaskN j).testBit idx))) := by
    intro l
    induction l with
    | nil =>
        intro acc
        simp only [List.foldl_nil, List.map_nil, xorL_nil, Bool.xor_false]
    | cons j js ih =>
        intro acc
        rw [List.foldl_cons, List.map_cons, xorL_cons]
        by_cases hm : m.testBit j = true
        · simp only [hm, if_true]
          rw [ih (acc ^^^ basisMaskN j), Nat.testBit_xor]
          simp only [hm, Bool.true_and]
          rw [Bool.xor_assoc]
        · have hf : m.testBit j = false := by
            cases hj : m.testBit j with
            | false => rfl
            | true => exact absurd hj hm
          simp only [hf, Bool.false_eq_true, if_false]
          rw [ih acc]
          simp only [hf, Bool.false_and, Bool.false_xor]
  have h := aux (List.range 23) 0
  rw [Nat.zero_testBit] at h
  unfold matrixMaskOfCoeff
  rw [h]
  simp only [Bool.false_xor]

lemma matOfMask_entry (m : Nat) (r : Fin 7) (c : Fin 4) :
    (matOfMask m) r c = f2b ((matrixMaskOfCoeff m).testBit (4 * r.val + c.val)) := by
  unfold matOfMask matOfCoeff coeffOfMask
  rw [Matrix.sum_apply]
  have hsum : (∑ j : Fin 23,
        (f2b (m.testBit j.val) • ZpdAffineA3.K3Data.K3Basis (K := F2) j) r c) =
      ∑ j : Fin 23,
        f2b (m.testBit j.val && (basisMask j).testBit (4 * r.val + c.val)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [K3Basis_entry, f2b_mul]
  rw [hsum]
  have hsum' : (∑ j : Fin 23,
        f2b (m.testBit j.val && (basisMask j).testBit (4 * r.val + c.val))) =
      ∑ j : Fin 23,
        f2b (m.testBit j.val && (basisMaskN j.val).testBit (4 * r.val + c.val)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [hsum', sum_fin_f2b 23
    (fun j => m.testBit j && (basisMaskN j).testBit (4 * r.val + c.val))]
  rw [← testBit_foldl_mask]

lemma mulVec_matOfMask (m w : Nat) (r : Fin 7) :
    (matOfMask m *ᵥ wvec w) r = f2b (orthBit (matrixMaskOfCoeff m) w r.val) := by
  simp only [Matrix.mulVec, dotProduct, wvec, orthBit]
  have hsum : (∑ c : Fin 4,
      (matOfMask m) r c * f2b (w.testBit c.val)) =
      ∑ c : Fin 4,
        f2b ((matrixMaskOfCoeff m).testBit (4 * r.val + c.val) && w.testBit c.val) := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [matOfMask_entry, f2b_mul]
  rw [hsum]
  rw [sum_fin_f2b 4 (fun c => (matrixMaskOfCoeff m).testBit (4 * r.val + c) && w.testBit c)]

lemma KLmask_orth (i : Fin 35) (bv : Nat) (hbv : bv ∈ KLmask.getD i.val []) :
    vecOrthZero (matrixMaskOfCoeff bv) (planeU.getD i.val 0) = true ∧
    vecOrthZero (matrixMaskOfCoeff bv) (planeV.getD i.val 0) = true := by
  have hall : allKLOrth = true := allKLOrth_true
  unfold allKLOrth at hall
  have h1 := (List.all_eq_true.mp hall) i.val (List.mem_range.mpr i.2)
  have h2 := (List.all_eq_true.mp h1) bv hbv
  simp only [Bool.and_eq_true] at h2
  exact h2

lemma eq_false_of_not_eq_true (b : Bool) (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact Bool.noConfusion h

lemma orthBit_false_of_vecOrthZero {mm w : Nat} (h : vecOrthZero mm w = true)
    {r : Nat} (hr : r < 7) : orthBit mm w r = false := by
  unfold vecOrthZero at h
  have h1 := (List.all_eq_true.mp h) r (List.mem_range.mpr hr)
  exact eq_false_of_not_eq_true _ h1

lemma matOfMask_mulVec_eq_zero (i : Fin 35) (bv : Nat) (hbv : bv ∈ KLmask.getD i.val [])
    (w : Nat) (hw : w = planeU.getD i.val 0 ∨ w = planeV.getD i.val 0) :
    matOfMask bv *ᵥ wvec w = 0 := by
  have horth := KLmask_orth i bv hbv
  have hzero : ∀ r : Fin 7, orthBit (matrixMaskOfCoeff bv) w r.val = false := by
    intro r
    rcases hw with rfl | rfl
    · exact orthBit_false_of_vecOrthZero horth.1 r.2
    · exact orthBit_false_of_vecOrthZero horth.2 r.2
  ext r
  rw [mulVec_matOfMask, hzero r]
  rfl


/-! ## Merged from Part1.lean -/

/-! ## Plane data checks -/

lemma f2_add_self (a : F2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl
  · rfl
  · exact zmod2_one_add_one

lemma fun_add_self (z : Fin 4 → F2) : z + z = 0 := by
  funext c
  exact f2_add_self (z c)

def planeCheck : Bool :=
  (List.range 35).all (fun i =>
    let u := planeU.getD i 0
    let v := planeV.getD i 0
    Nat.blt 0 u && (Nat.blt u v && Nat.blt v 16))

lemma planeCheck_true : planeCheck = true := rfl

lemma plane_bounds (i : Fin 35) :
    0 < planeU.getD i.val 0 ∧ planeU.getD i.val 0 < planeV.getD i.val 0 ∧
      planeV.getD i.val 0 < 16 := by
  have h := planeCheck_true
  unfold planeCheck at h
  have h1 := (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.2)
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2⟩

lemma exists_testBit_true_of_pos_lt {a n : Nat} (ha0 : 0 < a) (hlt : a < 2 ^ n) :
    ∃ j, j < n ∧ a.testBit j = true := by
  by_contra h
  have hall : ∀ j < n, a.testBit j = false := by
    intro j hj
    cases hb : a.testBit j with
    | false => rfl
    | true => exact absurd ⟨j, hj, hb⟩ h
  have hzero : a = 0 := by
    apply Nat.zero_of_testBit_eq_false
    intro i
    by_cases hi : i < n
    · exact hall i hi
    · have hge : n ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hpow)
  rw [hzero] at ha0
  exact Nat.lt_irrefl 0 ha0

lemma wvec_ne_zero {w : Nat} (h0 : 0 < w) (hlt : w < 16) : wvec w ≠ 0 := by
  intro hw
  have hltpow : w < 2 ^ 4 := by
    have h16 : (2 : Nat) ^ 4 = 16 := by norm_num
    rw [h16]
    exact hlt
  obtain ⟨j, hj, hb⟩ := exists_testBit_true_of_pos_lt h0 hltpow
  have hval := congrFun hw ⟨j, hj⟩
  simp only [wvec, Pi.zero_apply] at hval
  rw [hb, f2b_true] at hval
  exact one_ne_zero hval

lemma wvec_inj_of_lt {u v : Nat} (hu : u < 16) (hv : v < 16)
    (h : wvec u = wvec v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 4
  · have hcong := congrFun h ⟨j, hj⟩
    simp only [wvec] at hcong
    exact f2b_inj hcong
  · have hge : 4 ≤ j := Nat.le_of_not_lt hj
    have hpow : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
    have h16 : (2 : Nat) ^ 4 = 16 := by norm_num
    rw [h16] at hpow
    have hu' := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hu hpow)
    have hv' := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv hpow)
    rw [hu', hv']

/-! ## Rank bound from annihilating two independent vectors -/

noncomputable def mulVecRight (w : Fin 4 → F2) : Mat74 F2 →ₗ[F2] (Fin 7 → F2) where
  toFun A := A *ᵥ w
  map_add' A B := by
    funext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' a A := by
    funext r
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma rank_le_two_of_annihilate {u v : Nat}
    (hu0 : wvec u ≠ 0) (hv0 : wvec v ≠ 0) (hne : wvec u ≠ wvec v)
    {A : Mat74 F2} (hu : A *ᵥ wvec u = 0) (hv : A *ᵥ wvec v = 0) :
    Matrix.rank A ≤ 2 := by
  let s : (Fin 2 → F2) →ₗ[F2] (Fin 4 → F2) := {
    toFun := fun (a : Fin 2 → F2) => a 0 • wvec u + a 1 • wvec v
    map_add' := fun (a b : Fin 2 → F2) => by
      funext c
      simp only [Pi.add_apply, add_smul, smul_add, add_assoc]
      abel
    map_smul' := fun (r : F2) (a : Fin 2 → F2) => by
      funext c
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]
      ring }
  have hker : LinearMap.ker s = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    have hzero : a 0 • wvec u + a 1 • wvec v = 0 := by
      have hmem := LinearMap.mem_ker.mp ha
      exact hmem
    have h0 : a 0 = 0 := by
      rcases zmod2_cases (a 0) with h0 | h0
      · exact h0
      · exfalso
        rw [h0] at hzero
        rcases zmod2_cases (a 1) with h1 | h1
        · rw [h1, zero_smul, add_zero, one_smul] at hzero
          exact hu0 hzero
        · rw [h1, one_smul, one_smul] at hzero
          apply hne
          have hsum : wvec u + wvec v = 0 := hzero
          calc wvec u = wvec u + 0 := (add_zero _).symm
            _ = wvec u + (wvec u + wvec v) := by rw [hsum]
            _ = (wvec u + wvec u) + wvec v := by abel
            _ = 0 + wvec v := by rw [fun_add_self (wvec u)]
            _ = wvec v := zero_add _
    have h1 : a 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hzero
      rcases zmod2_cases (a 1) with h1 | h1
      · exact h1
      · exfalso
        rw [h1, one_smul] at hzero
        exact hv0 hzero
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hrn := LinearMap.finrank_range_add_finrank_ker s
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  have hrange_le : LinearMap.range s ≤ LinearMap.ker A.mulVecLin := by
    rintro z ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    have hs : s a = a 0 • wvec u + a 1 • wvec v := rfl
    rw [hs, map_add, map_smul, map_smul, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, hu, hv]
    simp only [smul_zero, zero_add]
  have hker_ge : 2 ≤ Module.finrank F2 (LinearMap.ker A.mulVecLin) := by
    have hmono := Submodule.finrank_mono hrange_le
    rw [hrn] at hmono
    exact hmono
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hnull
  linarith

lemma plane_rank_le_two (i : Fin 35) {A : Mat74 F2}
    (hu : A *ᵥ wvec (planeU.getD i.val 0) = 0)
    (hv : A *ᵥ wvec (planeV.getD i.val 0) = 0) :
    Matrix.rank A ≤ 2 := by
  rcases plane_bounds i with ⟨h0, hlt, hv16⟩
  have hu0 : wvec (planeU.getD i.val 0) ≠ 0 :=
    wvec_ne_zero h0 (Nat.lt_trans hlt hv16)
  have hv0 : wvec (planeV.getD i.val 0) ≠ 0 :=
    wvec_ne_zero (Nat.lt_trans h0 hlt) hv16
  have hne : wvec (planeU.getD i.val 0) ≠ wvec (planeV.getD i.val 0) := by
    intro h
    have heq := wvec_inj_of_lt (Nat.lt_trans hlt hv16) hv16 h
    exact Nat.ne_of_lt hlt heq
  exact rank_le_two_of_annihilate hu0 hv0 hne hu hv

/-! ## Subspace of elements annihilating a plane -/

noncomputable def KLSub (u v : Nat) : Submodule F2 (paperK3 (K := F2)) :=
  (LinearMap.ker ((mulVecRight (wvec u)).comp (paperK3 (K := F2)).subtype)) ⊓
    (LinearMap.ker ((mulVecRight (wvec v)).comp (paperK3 (K := F2)).subtype))

lemma mem_KLSub_iff (u v : Nat) (x : paperK3 (K := F2)) :
    x ∈ KLSub u v ↔ x.val *ᵥ wvec u = 0 ∧ x.val *ᵥ wvec v = 0 := by
  unfold KLSub
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.subtype_apply]
  change (mulVecRight (wvec u) x.val = 0 ∧ mulVecRight (wvec v) x.val = 0) ↔
    (x.val *ᵥ wvec u = 0 ∧ x.val *ᵥ wvec v = 0)
  rfl

lemma matOfCoeff_mem_kerK3 (c : Fin 23 → F2) :
    matOfCoeff c ∈ paperK3 (K := F2) := by
  unfold matOfCoeff
  change (∑ j : Fin 23, c j • ZpdAffineA3.K3Data.K3Basis (K := F2) j) ∈
    ZpdAffineA3.kerK3 (K := F2)
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (ZpdAffineA3.K3Data.K3Basis_mem_kerK3 (K := F2) j))

lemma matOfMask_mem_kerK3 (m : Nat) : matOfMask m ∈ paperK3 (K := F2) :=
  matOfCoeff_mem_kerK3 (coeffOfMask m)


/-! ## Merged from Part2.lean -/

/-! ## Affine codimension-three subspaces of `K_3` as fibres -/

lemma exists_affine_fibre_K3
    (T : AffineSubspace F2 (Mat74 F2))
    (hTcont : AffContained T (paperK3 (K := F2)))
    (hcodim : AffCodim (paperK3 (K := F2)) T = 3) :
    ∃ (π : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
      Function.Surjective π ∧
      ∀ A : Mat74 F2,
        (∃ hA : A ∈ paperK3 (K := F2), π ⟨A, hA⟩ = b) ↔ A ∈ T := by
  classical
  have hV : Module.finrank F2 (paperK3 (K := F2)) = 23 := by
    change Module.finrank F2 (ZpdAffineA3.kerK3 (K := F2)) = 23
    exact ZpdAffineA3.finrank_kerK3
  have hne : (↑T : Set (Mat74 F2)).Nonempty := by
    by_contra hne
    have hbot : T = ⊥ := by
      by_contra hnebot
      exact hne ((AffineSubspace.nonempty_iff_ne_bot T).mpr hnebot)
    unfold AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero] at hcodim
    rw [hV] at hcodim
    norm_num at hcodim
  obtain ⟨p, hpS⟩ := hne
  have hpV : p ∈ paperK3 (K := F2) := hTcont p hpS
  let Dv : Submodule F2 (paperK3 (K := F2)) :=
    Submodule.comap (paperK3 (K := F2)).subtype T.direction
  have hDleV : T.direction ≤ paperK3 (K := F2) := by
    intro d hd
    have hmem : d +ᵥ p ∈ T := AffineSubspace.vadd_mem_of_mem_direction hd hpS
    have hsumV : d + p ∈ paperK3 (K := F2) := hTcont _ hmem
    have hsub : d + p - p = d := by abel
    rw [← hsub]
    exact Submodule.sub_mem (paperK3 (K := F2)) hsumV hpV
  have hDv_eq : Module.finrank F2 Dv = Module.finrank F2 T.direction := by
    let e : Dv ≃ₗ[F2] T.direction := {
      toFun := fun x => ⟨((x : paperK3 (K := F2)) : Mat74 F2), x.2⟩
      invFun := fun y =>
        ⟨⟨((y : T.direction) : Mat74 F2), hDleV y.2⟩, y.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
    exact e.finrank_eq
  have hquot_dim : Module.finrank F2 (paperK3 (K := F2) ⧸ Dv) = 3 := by
    have hrn := Submodule.finrank_quotient_add_finrank (R := F2)
      (M := paperK3 (K := F2)) (N := Dv)
    rw [hDv_eq, hV] at hrn
    have hcod : Module.finrank F2 T.direction ≤ 23 := by
      rw [← hV]
      exact Submodule.finrank_mono hDleV
    have hVeq : (23 : ℕ) = 3 + Module.finrank F2 T.direction := by
      have hc : (23 : ℕ) - Module.finrank F2 T.direction = 3 := by
        unfold AffCodim at hcodim
        rw [hV] at hcodim
        exact hcodim
      exact Nat.eq_add_of_sub_eq hcod hc
    have hsum : Module.finrank F2 (paperK3 (K := F2) ⧸ Dv) +
        Module.finrank F2 T.direction =
        3 + Module.finrank F2 T.direction := by
      rw [hrn, hVeq]
    exact Nat.add_right_cancel hsum
  let eQ : (paperK3 (K := F2) ⧸ Dv) ≃ₗ[F2] (Fin 3 → F2) :=
    LinearEquiv.ofFinrankEq (R := F2) (M := paperK3 (K := F2) ⧸ Dv)
      (M' := Fin 3 → F2) (by
        rw [hquot_dim, Module.finrank_fin_fun])
  let π : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2) :=
    eQ.toLinearMap.comp Dv.mkQ
  let b : Fin 3 → F2 := π ⟨p, hpV⟩
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨q, hq⟩ := eQ.surjective y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Dv q
    refine ⟨x, ?_⟩
    change eQ (Dv.mkQ x) = y
    rw [hx, hq]
  refine ⟨π, b, hπsurj, ?_⟩
  intro A
  constructor
  · rintro ⟨hAV, hπA⟩
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      apply eQ.injective
      exact hπA
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [map_sub, hmk_eq, sub_self]
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : paperK3 (K := F2)) ∈ Dv := by
      have hmemker : (⟨A, hAV⟩ - ⟨p, hpV⟩ : paperK3 (K := F2)) ∈
          LinearMap.ker Dv.mkQ := LinearMap.mem_ker.mpr hker0
      rwa [Submodule.ker_mkQ] at hmemker
    have hdiffS : A - p ∈ T.direction := hdiffDv
    have hmem : (A - p) +ᵥ p ∈ T :=
      AffineSubspace.vadd_mem_of_mem_direction hdiffS hpS
    have hAeq : (A - p) + p = A := by abel
    rw [vadd_eq_add, hAeq] at hmem
    exact hmem
  · intro hAS
    have hAV : A ∈ paperK3 (K := F2) := hTcont A hAS
    refine ⟨hAV, ?_⟩
    have hdiffS : A -ᵥ p ∈ T.direction :=
      AffineSubspace.vsub_mem_direction hAS hpS
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : paperK3 (K := F2)) ∈ Dv := by
      change A - p ∈ T.direction
      rwa [vsub_eq_sub] at hdiffS
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hdiffDv
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      have hsub : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) =
          Dv.mkQ ⟨A, hAV⟩ - Dv.mkQ ⟨p, hpV⟩ := by rw [map_sub]
      rw [hsub] at hker0
      exact sub_eq_zero.mp hker0
    change eQ (Dv.mkQ ⟨A, hAV⟩) = b
    rw [hmk_eq]
    rfl

/-! ## Normalising a nonzero target vector to `e_0` -/

lemma swap_i0_invol (i k : Fin 3) :
    Equiv.swap i 0 (Equiv.swap i 0 k) = k := by
  have h := congrArg (fun e : Equiv.Perm (Fin 3) => e k)
    (Equiv.swap_swap (α := Fin 3) i 0)
  simpa only [Equiv.trans_apply, Equiv.refl_apply] using h

lemma exists_norm_linearMap (b : Fin 3 → F2) (hb : b ≠ 0) :
    ∃ C : (Fin 3 → F2) →ₗ[F2] (Fin 3 → F2),
      C b = Pi.single 0 1 ∧ Function.Injective C := by
  have hex : ∃ i : Fin 3, b i ≠ 0 := by
    by_contra h
    apply hb
    funext i
    by_contra hbi
    exact h ⟨i, hbi⟩
  obtain ⟨i, hbi⟩ := hex
  let σ : Fin 3 → Fin 3 := Equiv.swap i 0
  let v : Fin 3 → F2 := fun k => b (σ k)
  have hσ0 : σ 0 = i := by
    unfold σ
    exact Equiv.swap_apply_right i 0
  have hv0 : v 0 ≠ 0 := by
    change b (σ 0) ≠ 0
    rw [hσ0]
    exact hbi
  have hσinv : ∀ k : Fin 3, σ (σ k) = k := swap_i0_invol i
  let C : (Fin 3 → F2) →ₗ[F2] (Fin 3 → F2) := {
    toFun := fun z k =>
      if k = 0 then (v 0)⁻¹ * z (σ 0)
      else z (σ k) - v k * (v 0)⁻¹ * z (σ 0)
    map_add' := fun z w => by
      funext k
      by_cases hk : k = 0
      · subst k
        simp only [Pi.add_apply, if_pos rfl, ↓reduceIte]
        ring
      · simp only [Pi.add_apply, hk, if_false]
        ring
    map_smul' := fun r z => by
      funext k
      by_cases hk : k = 0
      · subst k
        simp only [Pi.smul_apply, if_pos rfl, ↓reduceIte, RingHom.id_apply]
        ring
      · simp only [Pi.smul_apply, hk, if_false, RingHom.id_apply]
        ring }
  refine ⟨C, ?_, ?_⟩
  · funext k
    by_cases hk : k = 0
    · subst k
      simp only [C, if_pos rfl, Pi.single_eq_same]
      change (v 0)⁻¹ * v 0 = 1
      exact inv_mul_cancel₀ hv0
    · have hCk : C b k = (if k = 0 then (v 0)⁻¹ * b (σ 0) else b (σ k) - v k * (v 0)⁻¹ * b (σ 0)) := rfl
      rw [hCk, if_neg hk]
      simp only [Pi.single_apply, hk, if_false]
      change v k - v k * (v 0)⁻¹ * v 0 = 0
      rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, sub_self]
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hCz : C z = 0 := LinearMap.mem_ker.mp hz
    have hσ0z : z (σ 0) = 0 := by
      have h0 := congrFun hCz 0
      simp only [C, if_pos rfl, Pi.zero_apply] at h0
      have hinv : (v 0)⁻¹ ≠ 0 := inv_ne_zero hv0
      exact (mul_eq_zero.mp h0).resolve_left hinv
    have hσz : ∀ k : Fin 3, z (σ k) = 0 := by
      intro k
      by_cases hk : k = 0
      · subst k
        exact hσ0z
      · have hkz := congrFun hCz k
        have hCk : C z k = (if k = 0 then (v 0)⁻¹ * z (σ 0) else z (σ k) - v k * (v 0)⁻¹ * z (σ 0)) := rfl
        rw [hCk, if_neg hk, hσ0z, mul_zero, sub_zero] at hkz
        exact hkz
    funext k
    have hinv := hσinv k
    rw [← hinv]
    exact hσz (σ k)

/-! ## Spanning of `K_3` by the basis in subtype form -/

noncomputable def basisV (j : Fin 23) : paperK3 (K := F2) :=
  ⟨ZpdAffineA3.K3Data.K3Basis (K := F2) j, by
    change ZpdAffineA3.K3Data.K3Basis (K := F2) j ∈ ZpdAffineA3.kerK3 (K := F2)
    exact ZpdAffineA3.K3Data.K3Basis_mem_kerK3 (K := F2) j⟩

lemma span_basisV :
    Submodule.span F2 (Set.range (basisV)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hsum := ZpdAffineA3.K3Data.sum_K3Coeff_smul_K3Basis (K := F2) x.val x.2
  have hxeq : x = ∑ j : Fin 23,
      ZpdAffineA3.K3Data.K3Coeff (K := F2) x.val j • basisV j := by
    apply Subtype.ext
    have hcoe : (∑ j : Fin 23,
        ZpdAffineA3.K3Data.K3Coeff (K := F2) x.val j • basisV j).val =
        ∑ j : Fin 23,
          ZpdAffineA3.K3Data.K3Coeff (K := F2) x.val j •
            ZpdAffineA3.K3Data.K3Basis (K := F2) j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, basisV]
    rw [hcoe]
    exact hsum.symm
  rw [hxeq]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

lemma linMap_eq_zero_of_basisV (L : paperK3 (K := F2) →ₗ[F2] F2)
    (hL : ∀ j : Fin 23, L (basisV j) = 0) : L = 0 := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span F2 (Set.range (basisV)) := by
    rw [span_basisV]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact hL j
  | zero => exact map_zero L
  | add y z hy hz ihy ihz =>
      rw [map_add, ihy, ihz, map_add]
  | smul a y hy ihy =>
      rw [map_smul, ihy, map_smul]


/-! ## Merged from Part3.lean -/

/-! ## Generator definitions -/

def xvar (k j : Nat) : Int := Int.ofNat (1 + 23 * k + j)
def yPairVar (t j : Nat) : Int := Int.ofNat (70 + 23 * t + j)
def yTripleVar (j : Nat) : Int := Int.ofNat (139 + j)
def selVar (i a : Nat) : Int := Int.ofNat (162 + 4 * i + a)

def combVar (S j : Nat) : Int :=
  if S = 1 then xvar 0 j
  else if S = 2 then xvar 1 j
  else if S = 4 then xvar 2 j
  else if S = 3 then yPairVar 0 j
  else if S = 5 then yPairVar 1 j
  else if S = 6 then yPairVar 2 j
  else yTripleVar j

def xor4 (a b' z : Int) : List (List Int) :=
  [[-a, -b', -z], [a, b', -z], [a, -b', z], [-a, b', z]]

def supportOf (b : Nat) : List Nat :=
  (List.range 23).filter (fun j => b.testBit j)

def oddBits (m n : Nat) : Bool :=
  ((List.range m).filter (fun t => n.testBit t)).length % 2 == 1

def parityClauses (i a : Nat) (b : Nat) : List (List Int) :=
  let supp := supportOf b
  let m := supp.length
  let S := [1, 3, 5, 7].getD a 0
  ((List.range (2 ^ m)).filter (fun n => oddBits m n)).map (fun n =>
    [-selVar i a] ++ ((List.range m).map (fun t =>
      let j := supp.getD t 0
      if n.testBit t then -(combVar S j) else combVar S j)))

def indepClauses : List (List Int) :=
  ([1, 2, 4, 3, 5, 6, 7] : List Nat).map (fun S =>
    (List.range 23).map (fun j => combVar S j))

def gateClauses : List (List Int) :=
  (List.range 23).flatMap (fun j =>
    xor4 (xvar 0 j) (xvar 1 j) (yPairVar 0 j) ++
    xor4 (xvar 0 j) (xvar 2 j) (yPairVar 1 j) ++
    xor4 (xvar 1 j) (xvar 2 j) (yPairVar 2 j) ++
    xor4 (yPairVar 0 j) (xvar 2 j) (yTripleVar j))

def optClauses : List (List Int) :=
  (List.range 35).flatMap (fun i =>
    [[selVar i 0, selVar i 1, selVar i 2, selVar i 3]] ++
      (List.range 4).flatMap (fun a =>
        (KLmask.getD i []).flatMap (fun b => parityClauses i a b)))

def genCNF : List (List Int) :=
  indepClauses ++ gateClauses ++ optClauses

def clauseSat (b : Nat → Bool) (c : List Int) : Bool := c.any (litTrue b)

/-! ## Assignment -/

def selNat (sel : Fin 35 → Fin 4 → Bool) (i a : Nat) : Bool :=
  if hi : i < 35 then (if ha : a < 4 then sel ⟨i, hi⟩ ⟨a, ha⟩ else false) else false

def assign (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) : Nat → Bool :=
  fun n =>
    if h1 : n < 23 then y 0 n
    else if h2 : n < 46 then y 1 (n - 23)
    else if h3 : n < 69 then y 2 (n - 46)
    else if h4 : n < 92 then (y 0 (n - 69) ^^ y 1 (n - 69))
    else if h5 : n < 115 then (y 0 (n - 92) ^^ y 2 (n - 92))
    else if h6 : n < 138 then (y 1 (n - 115) ^^ y 2 (n - 115))
    else if h7 : n < 161 then (y 0 (n - 138) ^^ y 1 (n - 138) ^^ y 2 (n - 138))
    else if h8 : n < 301 then selNat sel ((n - 161) / 4) ((n - 161) % 4)
    else false

lemma assign_F0 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel j = y 0 j := by
  unfold assign
  rw [dif_pos hj]

lemma assign_F1 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (23 + j) = y 1 j := by
  unfold assign
  have h1 : ¬ (23 + j < 23) := by linarith
  have h2 : 23 + j < 46 := by linarith
  rw [dif_neg h1, dif_pos h2]
  have hsub : 23 + j - 23 = j := by rw [Nat.add_comm 23 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_F2 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (46 + j) = y 2 j := by
  unfold assign
  have h1 : ¬ (46 + j < 23) := by linarith
  have h2 : ¬ (46 + j < 46) := by linarith
  have h3 : 46 + j < 69 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_pos h3]
  have hsub : 46 + j - 46 = j := by rw [Nat.add_comm 46 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_pair0 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (69 + j) = (y 0 j ^^ y 1 j) := by
  unfold assign
  have h1 : ¬ (69 + j < 23) := by linarith
  have h2 : ¬ (69 + j < 46) := by linarith
  have h3 : ¬ (69 + j < 69) := by linarith
  have h4 : 69 + j < 92 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  have hsub : 69 + j - 69 = j := by rw [Nat.add_comm 69 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_pair1 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (92 + j) = (y 0 j ^^ y 2 j) := by
  unfold assign
  have h1 : ¬ (92 + j < 23) := by linarith
  have h2 : ¬ (92 + j < 46) := by linarith
  have h3 : ¬ (92 + j < 69) := by linarith
  have h4 : ¬ (92 + j < 92) := by linarith
  have h5 : 92 + j < 115 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
  have hsub : 92 + j - 92 = j := by rw [Nat.add_comm 92 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_pair2 (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (115 + j) = (y 1 j ^^ y 2 j) := by
  unfold assign
  have h1 : ¬ (115 + j < 23) := by linarith
  have h2 : ¬ (115 + j < 46) := by linarith
  have h3 : ¬ (115 + j < 69) := by linarith
  have h4 : ¬ (115 + j < 92) := by linarith
  have h5 : ¬ (115 + j < 115) := by linarith
  have h6 : 115 + j < 138 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6]
  have hsub : 115 + j - 115 = j := by rw [Nat.add_comm 115 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_triple (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {j : Nat} (hj : j < 23) :
    assign y sel (138 + j) = (y 0 j ^^ y 1 j ^^ y 2 j) := by
  unfold assign
  have h1 : ¬ (138 + j < 23) := by linarith
  have h2 : ¬ (138 + j < 46) := by linarith
  have h3 : ¬ (138 + j < 69) := by linarith
  have h4 : ¬ (138 + j < 92) := by linarith
  have h5 : ¬ (138 + j < 115) := by linarith
  have h6 : ¬ (138 + j < 138) := by linarith
  have h7 : 138 + j < 161 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_pos h7]
  have hsub : 138 + j - 138 = j := by rw [Nat.add_comm 138 j, Nat.add_sub_cancel]
  rw [hsub]

lemma assign_sel (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) {i a : Nat} (hi : i < 35) (ha : a < 4) :
    assign y sel (161 + 4 * i + a) = sel ⟨i, hi⟩ ⟨a, ha⟩ := by
  unfold assign
  have h1 : ¬ (161 + 4 * i + a < 23) := by linarith
  have h2 : ¬ (161 + 4 * i + a < 46) := by linarith
  have h3 : ¬ (161 + 4 * i + a < 69) := by linarith
  have h4 : ¬ (161 + 4 * i + a < 92) := by linarith
  have h5 : ¬ (161 + 4 * i + a < 115) := by linarith
  have h6 : ¬ (161 + 4 * i + a < 138) := by linarith
  have h7 : ¬ (161 + 4 * i + a < 161) := by linarith
  have h8 : 161 + 4 * i + a < 301 := by linarith
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6,
    dif_neg h7, dif_pos h8]
  have hsub : 161 + 4 * i + a - 161 = 4 * i + a := by
    rw [show 161 + 4 * i + a = 161 + (4 * i + a) by linarith,
      Nat.add_sub_cancel_left]
  have hdiv : (4 * i + a) / 4 = i := by
    rw [Nat.mul_add_div (by norm_num : 0 < 4) i a, Nat.div_eq_of_lt ha, add_zero]
  have hmod : (4 * i + a) % 4 = a := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  rw [hsub, hdiv, hmod]
  unfold selNat
  rw [dif_pos hi, dif_pos ha]

/-! ## Literal lookup -/

lemma litTrue_ofNat_sub_eq (b : Nat → Bool) {n m : Nat} (hn : 0 < n) (h : n - 1 = m) :
    litTrue b (Int.ofNat n) = b m := by
  rw [litTrue_ofNat_pos b hn, h]

lemma litTrue_xvar_assign (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (k : Fin 3) (j : Fin 23) :
    litTrue (assign y sel) (xvar k.val j.val) = y k j.val := by
  fin_cases k
  · change litTrue (assign y sel) (xvar 0 j.val) = y 0 j.val
    unfold xvar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 1 + 23 * 0 + j.val = j.val + 1 by ring, Nat.add_sub_cancel])]
    exact assign_F0 y sel j.2
  · change litTrue (assign y sel) (xvar 1 j.val) = y 1 j.val
    unfold xvar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 1 + 23 * 1 + j.val = (23 + j.val) + 1 by ring, Nat.add_sub_cancel])]
    exact assign_F1 y sel j.2
  · change litTrue (assign y sel) (xvar 2 j.val) = y 2 j.val
    unfold xvar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 1 + 23 * 2 + j.val = (46 + j.val) + 1 by ring, Nat.add_sub_cancel])]
    exact assign_F2 y sel j.2

lemma litTrue_pair_assign (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (t : Fin 3) (j : Fin 23) :
    litTrue (assign y sel) (yPairVar t.val j.val) =
      (if t = 0 then (y 0 j.val ^^ y 1 j.val)
       else if t = 1 then (y 0 j.val ^^ y 2 j.val)
       else (y 1 j.val ^^ y 2 j.val)) := by
  fin_cases t
  · change litTrue (assign y sel) (yPairVar 0 j.val) = (y 0 j.val ^^ y 1 j.val)
    unfold yPairVar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 70 + 23 * 0 + j.val = (69 + j.val) + 1 by ring, Nat.add_sub_cancel])]
    exact assign_pair0 y sel j.2
  · change litTrue (assign y sel) (yPairVar 1 j.val) = (y 0 j.val ^^ y 2 j.val)
    unfold yPairVar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 70 + 23 * 1 + j.val = (92 + j.val) + 1 by ring, Nat.add_sub_cancel])]
    exact assign_pair1 y sel j.2
  · change litTrue (assign y sel) (yPairVar 2 j.val) = (y 1 j.val ^^ y 2 j.val)
    unfold yPairVar
    rw [litTrue_ofNat_sub_eq _ (by positivity) (by
      rw [show 70 + 23 * 2 + j.val = (115 + j.val) + 1 by ring, Nat.add_sub_cancel])]
    exact assign_pair2 y sel j.2

lemma litTrue_triple_assign (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (j : Fin 23) :
    litTrue (assign y sel) (yTripleVar j.val) =
      (y 0 j.val ^^ y 1 j.val ^^ y 2 j.val) := by
  unfold yTripleVar
  rw [litTrue_ofNat_sub_eq _ (by positivity) (by
    rw [show 139 + j.val = (138 + j.val) + 1 by ring, Nat.add_sub_cancel])]
  exact assign_triple y sel j.2

lemma litTrue_sel_assign (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (i : Fin 35) (a : Fin 4) :
    litTrue (assign y sel) (selVar i.val a.val) = sel i a := by
  unfold selVar
  rw [litTrue_ofNat_sub_eq _ (by positivity) (by
    rw [show 162 + 4 * i.val + a.val =
      (161 + 4 * i.val + a.val) + 1 by ring, Nat.add_sub_cancel])]
  rw [assign_sel y sel i.2 a.2]

lemma combVar_one (j : Nat) : combVar 1 j = xvar 0 j := rfl
lemma combVar_two (j : Nat) : combVar 2 j = xvar 1 j := rfl
lemma combVar_four (j : Nat) : combVar 4 j = xvar 2 j := rfl
lemma combVar_three (j : Nat) : combVar 3 j = yPairVar 0 j := rfl
lemma combVar_five (j : Nat) : combVar 5 j = yPairVar 1 j := rfl
lemma combVar_six (j : Nat) : combVar 6 j = yPairVar 2 j := rfl
lemma combVar_seven (j : Nat) : combVar 7 j = yTripleVar j := rfl

/-! ## Positive literals -/

lemma xvar_pos (k j : Nat) : 0 < xvar k j := by
  unfold xvar
  exact Int.natCast_pos.mpr (by positivity)

lemma yPairVar_pos (t j : Nat) : 0 < yPairVar t j := by
  unfold yPairVar
  exact Int.natCast_pos.mpr (by positivity)

lemma yTripleVar_pos (j : Nat) : 0 < yTripleVar j := by
  unfold yTripleVar
  exact Int.natCast_pos.mpr (by positivity)

lemma selVar_pos (i a : Nat) : 0 < selVar i a := by
  unfold selVar
  exact Int.natCast_pos.mpr (by positivity)

lemma combVar_pos (S j : Nat) : 0 < combVar S j := by
  unfold combVar
  split_ifs
  · exact xvar_pos 0 j
  · exact xvar_pos 1 j
  · exact xvar_pos 2 j
  · exact yPairVar_pos 0 j
  · exact yPairVar_pos 1 j
  · exact yPairVar_pos 2 j
  · exact yTripleVar_pos j

/-! ## Semantic combination values -/

def combComp (yy : Fin 3 → Fin 23 → F2) : Nat → Fin 23 → F2
  | 1, j => yy 0 j
  | 2, j => yy 1 j
  | 4, j => yy 2 j
  | 3, j => yy 0 j + yy 1 j
  | 5, j => yy 0 j + yy 2 j
  | 6, j => yy 1 j + yy 2 j
  | _, j => yy 0 j + yy 1 j + yy 2 j

def comboSlotList : List Nat := [1, 3, 5, 7]
def comboSlot (a : Fin 4) : Nat := comboSlotList.getD a.val 0

def slotComp (yy : Fin 3 → Fin 23 → F2) (a : Fin 4) (j : Fin 23) : F2 :=
  match a.val with
  | 0 => yy 0 j
  | 1 => yy 0 j + yy 1 j
  | 2 => yy 0 j + yy 2 j
  | _ => yy 0 j + yy 1 j + yy 2 j

lemma slotComp_eq_combComp (yy : Fin 3 → Fin 23 → F2) (a : Fin 4) (j : Fin 23) :
    slotComp yy a j = combComp yy (comboSlot a) j := by
  fin_cases a <;> rfl

lemma litTrue_combVar_sem (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (S : Nat) (hS : S ∈ [1, 2, 4, 3, 5, 6, 7]) (j : Fin 23) :
    litTrue (assign y sel) (combVar S j.val) = bitOf (combComp yy S j) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [combVar_one]
    change litTrue (assign y sel) (xvar (0 : Fin 3).val j.val) = bitOf (yy 0 j)
    rw [litTrue_xvar_assign y sel]
    exact hy 0 j
  · rw [combVar_two]
    change litTrue (assign y sel) (xvar (1 : Fin 3).val j.val) = bitOf (yy 1 j)
    rw [litTrue_xvar_assign y sel]
    exact hy 1 j
  · rw [combVar_four]
    change litTrue (assign y sel) (xvar (2 : Fin 3).val j.val) = bitOf (yy 2 j)
    rw [litTrue_xvar_assign y sel]
    exact hy 2 j
  · rw [combVar_three]
    change litTrue (assign y sel) (yPairVar (0 : Fin 3).val j.val) = bitOf (yy 0 j + yy 1 j)
    rw [litTrue_pair_assign y sel]
    simp only [if_pos rfl, ↓reduceIte]
    rw [hy 0 j, hy 1 j, ← bitOf_add]
  · rw [combVar_five]
    change litTrue (assign y sel) (yPairVar (1 : Fin 3).val j.val) = bitOf (yy 0 j + yy 2 j)
    rw [litTrue_pair_assign y sel]
    simp only [if_neg (by norm_num : ¬ (1 : Fin 3) = 0), if_pos rfl, ↓reduceIte]
    rw [hy 0 j, hy 2 j, ← bitOf_add]
  · rw [combVar_six]
    change litTrue (assign y sel) (yPairVar (2 : Fin 3).val j.val) = bitOf (yy 1 j + yy 2 j)
    rw [litTrue_pair_assign y sel]
    simp only [if_neg (by norm_num : ¬ (2 : Fin 3) = 0),
      if_neg (by norm_num : ¬ (2 : Fin 3) = 1), ↓reduceIte]
    rw [hy 1 j, hy 2 j, ← bitOf_add]
  · rw [combVar_seven, litTrue_triple_assign]
    change (y 0 j.val ^^ y 1 j.val ^^ y 2 j.val) =
      bitOf (yy 0 j + yy 1 j + yy 2 j)
    rw [hy 0 j, hy 1 j, hy 2 j, ← bitOf_add, ← bitOf_add]

/-! ## Clause helpers -/

lemma all_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).all p = l.all (fun x => (f x).all p) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.all_append, List.all_cons, ih]

lemma bool_bne_eq_xor (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

lemma xor4_clauseSat (b : Nat → Bool) (a b' z : Int)
    (ha : 0 < a) (hb : 0 < b') (hzpos : 0 < z)
    (hval : litTrue b z = (litTrue b a != litTrue b b')) :
    (xor4 a b' z).all (clauseSat b) = true := by
  rw [List.all_eq_true]
  intro c hc
  have hna : litTrue b (-a) = !(litTrue b a) := litTrue_neg_pos b ha
  have hnb : litTrue b (-b') = !(litTrue b b') := litTrue_neg_pos b hb
  have hnz : litTrue b (-z) = !(litTrue b z) := litTrue_neg_pos b hzpos
  simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · unfold clauseSat
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hna, hnb, hnz, hval]
    cases litTrue b a <;> cases litTrue b b' <;> rfl
  · unfold clauseSat
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hnz, hval]
    cases litTrue b a <;> cases litTrue b b' <;> rfl
  · unfold clauseSat
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hnb, hval]
    cases litTrue b a <;> cases litTrue b b' <;> rfl
  · unfold clauseSat
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hna, hval]
    cases litTrue b a <;> cases litTrue b b' <;> rfl

lemma gateClauses_clauseSat (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j)) :
    gateClauses.all (clauseSat (assign y sel)) = true := by
  unfold gateClauses
  rw [all_flatMap]
  rw [List.all_eq_true]
  intro j hj
  have hj23 : j < 23 := List.mem_range.mp hj
  have h1 : litTrue (assign y sel) (xvar 0 j) = bitOf (yy 0 ⟨j, hj23⟩) := by
    have h := litTrue_xvar_assign y sel 0 ⟨j, hj23⟩
    rw [← hy 0 ⟨j, hj23⟩]
    exact h
  have h2 : litTrue (assign y sel) (xvar 1 j) = bitOf (yy 1 ⟨j, hj23⟩) := by
    have h := litTrue_xvar_assign y sel 1 ⟨j, hj23⟩
    rw [← hy 1 ⟨j, hj23⟩]
    exact h
  have h3 : litTrue (assign y sel) (xvar 2 j) = bitOf (yy 2 ⟨j, hj23⟩) := by
    have h := litTrue_xvar_assign y sel 2 ⟨j, hj23⟩
    rw [← hy 2 ⟨j, hj23⟩]
    exact h
  have hp0 : litTrue (assign y sel) (yPairVar 0 j) =
      (bitOf (yy 0 ⟨j, hj23⟩) ^^ bitOf (yy 1 ⟨j, hj23⟩)) := by
    have h := litTrue_pair_assign y sel 0 ⟨j, hj23⟩
    simpa only [Fin.val_zero, if_pos rfl, ↓reduceIte,
      hy 0 ⟨j, hj23⟩, hy 1 ⟨j, hj23⟩] using h
  have hp1 : litTrue (assign y sel) (yPairVar 1 j) =
      (bitOf (yy 0 ⟨j, hj23⟩) ^^ bitOf (yy 2 ⟨j, hj23⟩)) := by
    have h := litTrue_pair_assign y sel 1 ⟨j, hj23⟩
    rw [show (1 : Fin 3).val = 1 from rfl] at h
    simpa only [if_neg (by norm_num : ¬ (1 : Fin 3) = 0), if_pos rfl,
      ↓reduceIte, hy 0 ⟨j, hj23⟩, hy 2 ⟨j, hj23⟩] using h
  have hp2 : litTrue (assign y sel) (yPairVar 2 j) =
      (bitOf (yy 1 ⟨j, hj23⟩) ^^ bitOf (yy 2 ⟨j, hj23⟩)) := by
    have h := litTrue_pair_assign y sel 2 ⟨j, hj23⟩
    simpa only [Fin.val_two, if_neg (by norm_num : ¬ (2 : Fin 3) = 0),
      if_neg (by norm_num : ¬ (2 : Fin 3) = 1), ↓reduceIte,
      hy 1 ⟨j, hj23⟩, hy 2 ⟨j, hj23⟩] using h
  have ht : litTrue (assign y sel) (yTripleVar j) =
      (bitOf (yy 0 ⟨j, hj23⟩) ^^ bitOf (yy 1 ⟨j, hj23⟩) ^^
        bitOf (yy 2 ⟨j, hj23⟩)) := by
    have h := litTrue_triple_assign y sel ⟨j, hj23⟩
    simpa only [hy 0 ⟨j, hj23⟩, hy 1 ⟨j, hj23⟩, hy 2 ⟨j, hj23⟩] using h
  rw [List.all_append, Bool.and_eq_true]
  rw [List.all_append, Bool.and_eq_true]
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply xor4_clauseSat
    · exact xvar_pos 0 j
    · exact xvar_pos 1 j
    · exact yPairVar_pos 0 j
    · rw [hp0, h1, h2, bool_bne_eq_xor]
  · apply xor4_clauseSat
    · exact xvar_pos 0 j
    · exact xvar_pos 2 j
    · exact yPairVar_pos 1 j
    · rw [hp1, h1, h3, bool_bne_eq_xor]
  · apply xor4_clauseSat
    · exact xvar_pos 1 j
    · exact xvar_pos 2 j
    · exact yPairVar_pos 2 j
    · rw [hp2, h2, h3, bool_bne_eq_xor]
  · apply xor4_clauseSat
    · exact yPairVar_pos 0 j
    · exact xvar_pos 2 j
    · exact yTripleVar_pos j
    · rw [ht, hp0, h3, bool_bne_eq_xor]

/-! ## Parity clause satisfaction -/

lemma map_range_getD {α : Type} (l : List α) (f : α → Bool) (d : α) :
    (List.range l.length).map (fun t => f (l.getD t d)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
      have hcongr : List.map (fun t => f ((a :: rest).getD t d))
          (List.map Nat.succ (List.range rest.length)) =
          List.map (fun t => f (rest.getD t d)) (List.range rest.length) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro t ht
        simp only [Function.comp, List.getD_cons_succ]
      rw [hcongr, ih]
      rfl

lemma parityClauses_clauseSat (b : Nat → Bool) (i a bv : Nat) (S : Nat)
    (hS : S = [1, 3, 5, 7].getD a 0)
    (hsel : litTrue b (-(selVar i a)) = false)
    (hdot : xorL ((supportOf bv).map (fun j => litTrue b (combVar S j))) = false) :
    ∀ c ∈ parityClauses i a bv, clauseSat b c = true := by
  intro c hc
  unfold parityClauses at hc
  obtain ⟨n, hnmem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hnrange, hodd⟩ := List.mem_filter.mp hnmem
  have hnlt : n < 2 ^ (supportOf bv).length := List.mem_range.mp hnrange
  have hm : (supportOf bv).length < 2 ^ 23 := by
    have hle : (supportOf bv).length ≤ 23 := by
      unfold supportOf
      exact List.length_filter_le _ _
    exact Nat.lt_of_le_of_lt hle (by norm_num)
  have htail : ((List.range (supportOf bv).length).map (fun t =>
      let j := (supportOf bv).getD t 0
      if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
      else combVar ([1, 3, 5, 7].getD a 0) j)).any (litTrue b) = true := by
    by_contra hfalse
    have hall := List.any_eq_false.mp (Bool.eq_false_iff.mpr hfalse)
    have heq : ∀ t < (supportOf bv).length,
        litTrue b (combVar S ((supportOf bv).getD t 0)) = n.testBit t := by
      intro t ht
      let j := (supportOf bv).getD t 0
      have hmem : (if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
          else combVar ([1, 3, 5, 7].getD a 0) j) ∈
          (List.range (supportOf bv).length).map (fun t =>
            let j := (supportOf bv).getD t 0
            if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
            else combVar ([1, 3, 5, 7].getD a 0) j) := by
        exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
      have hlit := hall _ hmem
      have hlitf : litTrue b (if n.testBit t then -(combVar S j) else combVar S j) = false := by
        rw [hS]
        exact Bool.eq_false_iff.mpr hlit
      cases hnbit : n.testBit t with
      | true =>
          simp only [hnbit, if_true] at hlitf
          rw [litTrue_neg_pos b (combVar_pos S j)] at hlitf
          cases hc : litTrue b (combVar S j) with
          | false => rw [hc] at hlitf; exact Bool.noConfusion hlitf
          | true => rfl
      | false =>
          simp only [hnbit, Bool.false_eq_true, if_false] at hlitf
          exact hlitf
    have hmapEq : (List.range (supportOf bv).length).map
        (fun t => litTrue b (combVar S ((supportOf bv).getD t 0))) =
        List.map (fun t => n.testBit t) (List.range (supportOf bv).length) := by
      apply List.map_congr_left
      intro t ht
      exact heq t (List.mem_range.mp ht)
    have hleft := congrArg xorL hmapEq
    rw [map_range_getD (supportOf bv)
      (fun j => litTrue b (combVar S j)) 0] at hleft
    have hright : xorL (List.map (fun t => n.testBit t)
        (List.range (supportOf bv).length)) = true := by
      rw [xorL_map_eq_odd]
      exact hodd
    rw [hdot, hright] at hleft
    exact Bool.noConfusion hleft
  unfold clauseSat
  change ([-selVar i a] ++ ((List.range (supportOf bv).length).map (fun t =>
    let j := (supportOf bv).getD t 0
    if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
    else combVar ([1, 3, 5, 7].getD a 0) j))).any (litTrue b) = true
  have hcons : [-selVar i a] ++ ((List.range (supportOf bv).length).map (fun t =>
      let j := (supportOf bv).getD t 0
      if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
      else combVar ([1, 3, 5, 7].getD a 0) j)) =
      (-selVar i a) :: ((List.range (supportOf bv).length).map (fun t =>
      let j := (supportOf bv).getD t 0
      if n.testBit t then -(combVar ([1, 3, 5, 7].getD a 0) j)
      else combVar ([1, 3, 5, 7].getD a 0) j)) := rfl
  rw [hcons, List.any_cons, hsel, Bool.false_or]
  exact htail


/-! ## Merged from Part4.lean -/

/-! ## Boolean and linear algebra utilities -/

lemma bitOf_eq_true_iff (a : F2) : bitOf a = true ↔ a ≠ 0 := by
  constructor
  · intro ht h0
    rw [h0, bitOf_zero] at ht
    exact Bool.noConfusion ht
  · intro hne
    cases hb : bitOf a with
    | true => rfl
    | false => exact absurd ((bitOf_eq_false_iff a).mp hb) hne

lemma linMap_eval_single (f : (Fin 3 → F2) →ₗ[F2] F2) (z : Fin 3 → F2) :
    f z = ∑ k : Fin 3, f (Pi.single k 1) * z k := by
  have hz : z = ∑ k : Fin 3, z k • Pi.single k (1 : F2) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t]
    · simp only [if_pos rfl, ↓reduceIte, mul_one]
    · intro b hb hbt
      rw [if_neg (Ne.symm hbt), mul_zero]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  calc f z = f (∑ k : Fin 3, z k • Pi.single k 1) := congrArg f hz
    _ = ∑ k : Fin 3, f (z k • Pi.single k 1) := by rw [map_sum]
    _ = ∑ k : Fin 3, z k * f (Pi.single k 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [map_smul, smul_eq_mul]
    _ = ∑ k : Fin 3, f (Pi.single k 1) * z k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_comm]

def slotLin (a : Fin 4) (z : Fin 3 → F2) : F2 :=
  match a.val with
  | 0 => z 0
  | 1 => z 0 + z 1
  | 2 => z 0 + z 2
  | _ => z 0 + z 1 + z 2

lemma exists_slot_of_f (f : (Fin 3 → F2) →ₗ[F2] F2)
    (hf : f (Pi.single 0 1) ≠ 0) :
    ∃ a : Fin 4, ∀ z : Fin 3 → F2, f z = slotLin a z := by
  have hc0 : f (Pi.single (0 : Fin 3) 1) = 1 := by
    rcases zmod2_cases (f (Pi.single (0 : Fin 3) 1)) with h | h
    · exfalso
      apply hf
      exact h
    · exact h
  have hc1 := zmod2_cases (f (Pi.single (1 : Fin 3) 1))
  have hc2 := zmod2_cases (f (Pi.single (2 : Fin 3) 1))
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · refine ⟨0, fun z => ?_⟩
    rw [linMap_eval_single]
    rw [Fin.sum_univ_three]
    change f (Pi.single (0 : Fin 3) 1) * z 0 +
      f (Pi.single (1 : Fin 3) 1) * z 1 +
      f (Pi.single (2 : Fin 3) 1) * z 2 = z 0
    rw [hc0, h1, h2]
    ring
  · refine ⟨2, fun z => ?_⟩
    rw [linMap_eval_single]
    rw [Fin.sum_univ_three]
    change f (Pi.single (0 : Fin 3) 1) * z 0 +
      f (Pi.single (1 : Fin 3) 1) * z 1 +
      f (Pi.single (2 : Fin 3) 1) * z 2 = z 0 + z 2
    rw [hc0, h1, h2]
    ring
  · refine ⟨1, fun z => ?_⟩
    rw [linMap_eval_single]
    rw [Fin.sum_univ_three]
    change f (Pi.single (0 : Fin 3) 1) * z 0 +
      f (Pi.single (1 : Fin 3) 1) * z 1 +
      f (Pi.single (2 : Fin 3) 1) * z 2 = z 0 + z 1
    rw [hc0, h1, h2]
    ring
  · refine ⟨3, fun z => ?_⟩
    rw [linMap_eval_single]
    rw [Fin.sum_univ_three]
    change f (Pi.single (0 : Fin 3) 1) * z 0 +
      f (Pi.single (1 : Fin 3) 1) * z 1 +
      f (Pi.single (2 : Fin 3) 1) * z 2 = z 0 + z 1 + z 2
    rw [hc0, h1, h2]
    ring

lemma slotLin_pi'_basis (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (a : Fin 4) (j : Fin 23) :
    slotLin a (pi' (basisV j)) =
      slotComp (fun (k : Fin 3) (j : Fin 23) => (pi' (basisV j)) k) a j := by
  fin_cases a <;> rfl

/-! ## Linear combinations associated with the seven mask classes -/

noncomputable def combMap (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2)) :
    Nat → paperK3 (K := F2) →ₗ[F2] F2
  | 1 => (LinearMap.proj (0 : Fin 3)).comp pi'
  | 2 => (LinearMap.proj (1 : Fin 3)).comp pi'
  | 4 => (LinearMap.proj (2 : Fin 3)).comp pi'
  | 3 => (LinearMap.proj (0 : Fin 3)).comp pi' + (LinearMap.proj (1 : Fin 3)).comp pi'
  | 5 => (LinearMap.proj (0 : Fin 3)).comp pi' + (LinearMap.proj (2 : Fin 3)).comp pi'
  | 6 => (LinearMap.proj (1 : Fin 3)).comp pi' + (LinearMap.proj (2 : Fin 3)).comp pi'
  | _ => (LinearMap.proj (0 : Fin 3)).comp pi' + (LinearMap.proj (1 : Fin 3)).comp pi' +
      (LinearMap.proj (2 : Fin 3)).comp pi'

lemma combMap_basis (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (S : Nat) (hS : S ∈ [1, 2, 4, 3, 5, 6, 7]) (j : Fin 23) :
    combMap pi' S (basisV j) =
      combComp (fun (k : Fin 3) (j : Fin 23) => (pi' (basisV j)) k) S j := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [combMap, combComp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]

lemma single_zero_zero : (Pi.single (0 : Fin 3) (1 : F2) : Fin 3 → F2) 0 = 1 := by
  rw [Pi.single_eq_same]

lemma single_zero_one : (Pi.single (0 : Fin 3) (1 : F2) : Fin 3 → F2) 1 = 0 := by
  rw [Pi.single_eq_of_ne (by norm_num : (1 : Fin 3) ≠ 0)]

lemma single_zero_two : (Pi.single (0 : Fin 3) (1 : F2) : Fin 3 → F2) 2 = 0 := by
  rw [Pi.single_eq_of_ne (by norm_num : (2 : Fin 3) ≠ 0)]

lemma single_one_zero : (Pi.single (1 : Fin 3) (1 : F2) : Fin 3 → F2) 0 = 0 := by
  rw [Pi.single_eq_of_ne (by norm_num : (0 : Fin 3) ≠ 1)]

lemma single_one_one : (Pi.single (1 : Fin 3) (1 : F2) : Fin 3 → F2) 1 = 1 := by
  rw [Pi.single_eq_same]

lemma single_one_two : (Pi.single (1 : Fin 3) (1 : F2) : Fin 3 → F2) 2 = 0 := by
  rw [Pi.single_eq_of_ne (by norm_num : (2 : Fin 3) ≠ 1)]

lemma combMap_ne_zero (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (hsurj : Function.Surjective pi')
    (S : Nat) (hS : S ∈ [1, 2, 4, 3, 5, 6, 7]) : combMap pi' S ≠ 0 := by
  intro hzero
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
  have hcontra : ∀ (x : paperK3 (K := F2)),
      (combMap pi' S) x = 0 → (combMap pi' S) x = 1 → False := by
    intro x h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (0 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 0 = 1
      rw [hx, single_zero_zero]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (1 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 1 = 1
      rw [hx, single_one_one]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (2 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 2 = 1
      rw [hx]
      rw [Pi.single_eq_same]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (0 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 0 + (pi' x) 1 = 1
      rw [hx, single_zero_zero, single_zero_one, add_zero]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (0 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 0 + (pi' x) 2 = 1
      rw [hx, single_zero_zero, single_zero_two, add_zero]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (1 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 1 + (pi' x) 2 = 1
      rw [hx, single_one_one, single_one_two, add_zero]
  · obtain ⟨x, hx⟩ := hsurj (Pi.single (0 : Fin 3) (1 : F2))
    apply hcontra x
    · exact (LinearMap.congr_fun hzero x)
    · change (pi' x) 0 + (pi' x) 1 + (pi' x) 2 = 1
      rw [hx, single_zero_zero, single_zero_one, single_zero_two, add_zero, add_zero]

lemma indep_clause_sat (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (hsurj : Function.Surjective pi')
    (hyy : yy = fun (k : Fin 3) (j : Fin 23) => (pi' (basisV j)) k)
    (S : Nat) (hS : S ∈ [1, 2, 4, 3, 5, 6, 7]) :
    clauseSat (assign y sel) ((List.range 23).map (fun j => combVar S j)) = true := by
  by_contra hnot
  have hfalse : clauseSat (assign y sel)
      ((List.range 23).map (fun j => combVar S j)) = false := by
    cases hc : clauseSat (assign y sel)
      ((List.range 23).map (fun j => combVar S j)) with
    | false => rfl
    | true => exact absurd hc hnot
  have hall := List.any_eq_false.mp hfalse
  have hzero : ∀ j : Fin 23, combComp yy S j = 0 := by
    intro j
    have hmem : combVar S j.val ∈ (List.range 23).map (fun j => combVar S j) :=
      List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.2, rfl⟩
    have hlit : litTrue (assign y sel) (combVar S j.val) = false := Bool.eq_false_iff.mpr (hall _ hmem)
    have hsem := litTrue_combVar_sem y sel yy hy S hS j
    rw [hsem] at hlit
    exact (bitOf_eq_false_iff _).mp hlit
  have hL : combMap pi' S = 0 := by
    apply linMap_eq_zero_of_basisV
    intro j
    rw [combMap_basis pi' S hS j]
    rw [← hyy]
    exact hzero j
  exact combMap_ne_zero pi' hsurj S hS hL

lemma indepClauses_clauseSat (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (hsurj : Function.Surjective pi')
    (hyy : yy = fun (k : Fin 3) (j : Fin 23) => (pi' (basisV j)) k) :
    indepClauses.all (clauseSat (assign y sel)) = true := by
  unfold indepClauses
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
  exact indep_clause_sat y sel yy hy pi' hsurj hyy S hS

/-! ## Slot bit functions -/

def slotBit (yy : Fin 3 → Fin 23 → F2) (a : Fin 4) (j : Nat) : Bool :=
  if h : j < 23 then bitOf (slotComp yy a ⟨j, h⟩) else false

lemma slotBit_eq (yy : Fin 3 → Fin 23 → F2) (a : Fin 4) (j : Fin 23) :
    slotBit yy a j.val = bitOf (slotComp yy a j) := by
  unfold slotBit
  rw [dif_pos j.2]

def SlotDot (yy : Fin 3 → Fin 23 → F2) (i : Fin 35) (a : Fin 4) : Prop :=
  ∀ bv ∈ KLmask.getD i.val [], xorL ((supportOf bv).map (slotBit yy a)) = false

lemma comboSlot_or (a : Fin 4) :
    comboSlot a = 1 ∨ comboSlot a = 2 ∨ comboSlot a = 4 ∨ comboSlot a = 3 ∨
      comboSlot a = 5 ∨ comboSlot a = 6 ∨ comboSlot a = 7 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

lemma mem_seven_of_disj {S : Nat} :
    (S = 1 ∨ S = 2 ∨ S = 4 ∨ S = 3 ∨ S = 5 ∨ S = 6 ∨ S = 7) →
      S ∈ [1, 2, 4, 3, 5, 6, 7] := by
  intro h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inl trivial
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inl trivial)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inr (Or.inl trivial))
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial)))))

lemma slotDot_litTrue_map (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (a : Fin 4) (bv : Nat) :
    xorL ((supportOf bv).map
      (fun j => litTrue (assign y sel) (combVar (comboSlot a) j))) =
    xorL ((supportOf bv).map (slotBit yy a)) := by
  apply congrArg xorL
  apply List.map_congr_left
  intro j hj
  have hjlt : j < 23 := by
    unfold supportOf at hj
    exact List.mem_range.mp (List.mem_filter.mp hj).1
  have hjfin : (⟨j, hjlt⟩ : Fin 23).val = j := rfl
  rw [← hjfin]
  have hmem : comboSlot a ∈ [1, 2, 4, 3, 5, 6, 7] :=
    mem_seven_of_disj (comboSlot_or a)
  rw [litTrue_combVar_sem y sel yy hy (comboSlot a) hmem ⟨j, hjlt⟩]
  rw [slotBit_eq yy a ⟨j, hjlt⟩]
  rw [slotComp_eq_combComp]

/-! ## Existence of a slot separating a plane -/

lemma exists_slotDot (T : AffineSubspace F2 (Mat74 F2))
    (havoid : ∀ A ∈ T, 3 ≤ A.rank)
    (pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2))
    (hpi'fib : ∀ A : Mat74 F2,
      (∃ hA : A ∈ paperK3 (K := F2), pi' ⟨A, hA⟩ = Pi.single 0 1) ↔ A ∈ T)
    (i : Fin 35) :
    ∃ a : Fin 4, SlotDot (fun (k : Fin 3) (j : Fin 23) =>
      (pi' (basisV j)) k) i a := by
  let yy : Fin 3 → Fin 23 → F2 := fun k j => (pi' (basisV j)) k
  let u : Nat := planeU.getD i.val 0
  let v : Nat := planeV.getD i.val 0
  let KLi : Submodule F2 (paperK3 (K := F2)) := KLSub u v
  let g : KLi →ₗ[F2] (Fin 3 → F2) := pi'.comp KLi.subtype
  have he0_not : (Pi.single (0 : Fin 3) (1 : F2)) ∉ LinearMap.range g := by
    intro hr
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hr
    have hpi : pi' z.val = Pi.single (0 : Fin 3) (1 : F2) := hz
    have hzT : z.val.val ∈ T := by
      rw [← hpi'fib z.val.val]
      exact ⟨z.val.2, hpi⟩
    have hann := (mem_KLSub_iff u v z.val).mp z.2
    have hrank := plane_rank_le_two i hann.1 hann.2
    have hge := havoid z.val.val hzT
    linarith
  obtain ⟨f, hfe0, hker⟩ := Submodule.exists_le_ker_of_notMem he0_not
  obtain ⟨a, hfa⟩ := exists_slot_of_f f hfe0
  refine ⟨a, ?_⟩
  intro bv hbv
  let x : paperK3 (K := F2) := ⟨matOfMask bv, matOfMask_mem_kerK3 bv⟩
  have hxKL : x ∈ KLi := by
    rw [mem_KLSub_iff u v x]
    exact ⟨matOfMask_mulVec_eq_zero i bv hbv u (Or.inl rfl),
      matOfMask_mulVec_eq_zero i bv hbv v (Or.inr rfl)⟩
  have hgmem : g ⟨x, hxKL⟩ ∈ LinearMap.range g :=
    LinearMap.mem_range.mpr ⟨⟨x, hxKL⟩, rfl⟩
  have hfker : f (g ⟨x, hxKL⟩) = 0 := by
    have hmem := hker hgmem
    exact LinearMap.mem_ker.mp hmem
  have hfpi : f (pi' x) = 0 := by
    change f (g ⟨x, hxKL⟩) = 0
    exact hfker
  have hxsum : x = ∑ j : Fin 23, coeffOfMask bv j • basisV j := by
    apply Subtype.ext
    have hcoe : (∑ j : Fin 23, coeffOfMask bv j • basisV j).val =
        ∑ j : Fin 23, coeffOfMask bv j •
          ZpdAffineA3.K3Data.K3Basis (K := F2) j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, basisV]
    rw [hcoe]
    rfl
  have hfsum : f (pi' x) =
      ∑ j : Fin 23, coeffOfMask bv j * slotComp yy a j := by
    rw [hxsum]
    have hpi_sum : pi' (∑ j : Fin 23, coeffOfMask bv j • basisV j) =
        ∑ j : Fin 23, coeffOfMask bv j • pi' (basisV j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
    rw [hpi_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, smul_eq_mul]
    have hfj : f (pi' (basisV j)) = slotComp yy a j := by
      rw [hfa (pi' (basisV j))]
      exact slotLin_pi'_basis pi' a j
    rw [hfj]
  have hf2 : f (pi' x) = f2b (xorL ((List.range 23).map
      (fun j => bv.testBit j && slotBit yy a j))) := by
    rw [hfsum]
    have hcongr : (∑ j : Fin 23, coeffOfMask bv j * slotComp yy a j) =
        ∑ j : Fin 23, f2b (bv.testBit j.val && slotBit yy a j.val) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold coeffOfMask
      rw [← f2b_bitOf (slotComp yy a j), f2b_mul, slotBit_eq]
    rw [hcongr]
    rw [sum_fin_f2b 23 (fun j => bv.testBit j && slotBit yy a j)]
  have hzero : f2b (xorL ((List.range 23).map
      (fun j => bv.testBit j && slotBit yy a j))) = 0 := by
    rw [← hf2]
    exact hfpi
  have hxorf : xorL ((List.range 23).map
      (fun j => bv.testBit j && slotBit yy a j)) = false :=
    (f2b_eq_zero_iff _).mp hzero
  unfold supportOf
  rw [← xorL_and_filter (fun j => bv.testBit j) (slotBit yy a) (List.range 23)]
  exact hxorf

/-! ## Parity and selector clause satisfaction -/

lemma parity_clause_sat_chosen (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (i : Fin 35) (a : Fin 4) (bv : Nat)
    (hbv : bv ∈ KLmask.getD i.val [])
    (hsel : sel i a = true)
    (hdot : xorL ((supportOf bv).map (slotBit yy a)) = false) :
    ∀ c ∈ parityClauses i.val a.val bv, clauseSat (assign y sel) c = true := by
  have hcomb : comboSlot a = [1, 3, 5, 7].getD a.val 0 := rfl
  have hdot' : xorL ((supportOf bv).map
      (fun j => litTrue (assign y sel) (combVar ([1, 3, 5, 7].getD a.val 0) j))) = false := by
    rw [← hcomb, slotDot_litTrue_map y sel yy hy a bv]
    exact hdot
  apply parityClauses_clauseSat (assign y sel) i.val a.val bv
    ([1, 3, 5, 7].getD a.val 0) rfl
  · rw [litTrue_neg_pos _ (selVar_pos i.val a.val)]
    rw [litTrue_sel_assign y sel i a]
    rw [hsel]
    rfl
  · exact hdot'

lemma parity_clause_sat_other (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool) (i : Fin 35) (a : Fin 4) (bv : Nat)
    (hsel : sel i a = false) :
    ∀ c ∈ parityClauses i.val a.val bv, clauseSat (assign y sel) c = true := by
  intro c hc
  have hneg : litTrue (assign y sel) (-(selVar i.val a.val)) = true := by
    rw [litTrue_neg_pos _ (selVar_pos i.val a.val)]
    rw [litTrue_sel_assign y sel i a]
    rw [hsel]
    rfl
  unfold parityClauses at hc
  obtain ⟨n, hnmem, rfl⟩ := List.mem_map.mp hc
  unfold clauseSat
  have hcons : [-selVar i.val a.val] ++ ((List.range (supportOf bv).length).map (fun t =>
      let j := (supportOf bv).getD t 0
      if n.testBit t then -(combVar ([1, 3, 5, 7].getD a.val 0) j)
      else combVar ([1, 3, 5, 7].getD a.val 0) j)) =
      (-selVar i.val a.val) :: ((List.range (supportOf bv).length).map (fun t =>
      let j := (supportOf bv).getD t 0
      if n.testBit t then -(combVar ([1, 3, 5, 7].getD a.val 0) j)
      else combVar ([1, 3, 5, 7].getD a.val 0) j)) := rfl
  rw [hcons, List.any_cons, hneg]
  rfl

lemma optClauses_clauseSat (y : Fin 3 → Nat → Bool) (sel : Fin 35 → Fin 4 → Bool)
    (yy : Fin 3 → Fin 23 → F2)
    (hy : ∀ (k : Fin 3) (j : Fin 23), y k j.val = bitOf (yy k j))
    (choice : Fin 35 → Fin 4)
    (hselEq : ∀ (i : Fin 35) (a : Fin 4), sel i a = (if a = choice i then true else false))
    (hchoice : ∀ i : Fin 35, SlotDot yy i (choice i)) :
    optClauses.all (clauseSat (assign y sel)) = true := by
  unfold optClauses
  rw [all_flatMap]
  rw [List.all_eq_true]
  intro i hi
  have hi35 : i < 35 := List.mem_range.mp hi
  let ifin : Fin 35 := ⟨i, hi35⟩
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    unfold clauseSat
    have h0 : litTrue (assign y sel) (selVar i 0) = sel ifin 0 :=
      litTrue_sel_assign y sel ifin 0
    have h1 : litTrue (assign y sel) (selVar i 1) = sel ifin 1 :=
      litTrue_sel_assign y sel ifin 1
    have h2 : litTrue (assign y sel) (selVar i 2) = sel ifin 2 :=
      litTrue_sel_assign y sel ifin 2
    have h3 : litTrue (assign y sel) (selVar i 3) = sel ifin 3 :=
      litTrue_sel_assign y sel ifin 3
    rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil, Bool.or_false]
    rw [h0, h1, h2, h3]
    rw [hselEq ifin 0, hselEq ifin 1, hselEq ifin 2, hselEq ifin 3]
    generalize hch : choice ifin = ach
    fin_cases ach <;> rfl
  · rw [all_flatMap]
    rw [List.all_eq_true]
    intro a ha
    have ha4 : a < 4 := List.mem_range.mp ha
    let afin : Fin 4 := ⟨a, ha4⟩
    rw [all_flatMap]
    rw [List.all_eq_true]
    intro bv hbv
    rw [List.all_eq_true]
    intro c hc
    have hbvf : bv ∈ KLmask.getD ifin.val [] := hbv
    by_cases heq : afin = choice ifin
    · have hseltrue : sel ifin afin = true := by
        rw [hselEq ifin afin]
        simp only [heq, if_pos]
      have hdot := hchoice ifin bv hbvf
      rw [← heq] at hdot
      have hcl := parity_clause_sat_chosen y sel yy hy ifin afin bv hbvf hseltrue hdot c hc
      exact hcl
    · have hselfalse : sel ifin afin = false := by
        rw [hselEq ifin afin]
        simp only [heq, if_false]
      exact parity_clause_sat_other y sel ifin afin bv hselfalse c hc

/-! ## Main theorem -/

theorem A3F2S0_of_no_val (hno : ∀ b : Nat → Bool, genCNF.all (clauseSat b) ≠ true) :
    A3F2S0 := by
  intro T hTcont hcodim
  by_contra hnot
  have havoid : ∀ A ∈ T, 3 ≤ A.rank := by
    intro A hA
    have hle : ¬ A.rank ≤ 2 := fun hle => hnot ⟨A, hA, hle⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
  obtain ⟨π, b0, hπsurj, hfib⟩ := exists_affine_fibre_K3 T hTcont hcodim
  have hb0 : b0 ≠ 0 := by
    intro hb
    have h0mem : (0 : Mat74 F2) ∈ paperK3 (K := F2) := by
      change (0 : Mat74 F2) ∈ ZpdAffineA3.kerK3 (K := F2)
      exact Submodule.zero_mem _
    have h0T : (0 : Mat74 F2) ∈ T := by
      rw [← hfib 0]
      refine ⟨h0mem, ?_⟩
      have hz : (⟨(0 : Mat74 F2), h0mem⟩ : paperK3 (K := F2)) = 0 := rfl
      rw [hz, LinearMap.map_zero, hb]
    have hrank0 : Matrix.rank (0 : Mat74 F2) = 0 := Matrix.rank_zero
    have hge := havoid 0 h0T
    rw [hrank0] at hge
    norm_num at hge
  obtain ⟨C, hCb, hCinj⟩ := exists_norm_linearMap b0 hb0
  have hCsurj : Function.Surjective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := C)
      (by rw [Module.finrank_fin_fun])).mp hCinj
  let pi' : paperK3 (K := F2) →ₗ[F2] (Fin 3 → F2) := C.comp π
  have hpi'surj : Function.Surjective pi' := hCsurj.comp hπsurj
  have hpi'fib : ∀ A : Mat74 F2,
      (∃ hA : A ∈ paperK3 (K := F2), pi' ⟨A, hA⟩ = Pi.single 0 1) ↔ A ∈ T := by
    intro A
    have hCiff : ∀ x : paperK3 (K := F2), C (π x) = Pi.single 0 1 ↔ π x = b0 := by
      intro x
      constructor
      · intro h
        apply hCinj
        rw [h, hCb]
      · intro h
        rw [h, hCb]
    rw [← hfib A]
    constructor
    · rintro ⟨hA, hval⟩
      exact ⟨hA, (hCiff ⟨A, hA⟩).mp hval⟩
    · rintro ⟨hA, hval⟩
      exact ⟨hA, (hCiff ⟨A, hA⟩).mpr hval⟩
  let yy : Fin 3 → Fin 23 → F2 := fun k j => (pi' (basisV j)) k
  let yNat : Fin 3 → Nat → Bool := fun k n =>
    if h : n < 23 then bitOf (yy k ⟨n, h⟩) else false
  have hy : ∀ (k : Fin 3) (j : Fin 23), yNat k j.val = bitOf (yy k j) := by
    intro k j
    unfold yNat
    rw [dif_pos j.2]
  have hselExists : ∀ i : Fin 35, ∃ a : Fin 4, SlotDot yy i a :=
    fun i => exists_slotDot T havoid pi' hpi'fib i
  let choice : Fin 35 → Fin 4 := fun i => Classical.choose (hselExists i)
  have hchoice : ∀ i : Fin 35, SlotDot yy i (choice i) :=
    fun i => Classical.choose_spec (hselExists i)
  let sel : Fin 35 → Fin 4 → Bool := fun i a => if a = choice i then true else false
  have hselEq : ∀ (i : Fin 35) (a : Fin 4),
      sel i a = (if a = choice i then true else false) := fun _ _ => rfl
  have hindep : indepClauses.all (clauseSat (assign yNat sel)) = true :=
    indepClauses_clauseSat yNat sel yy hy pi' hpi'surj rfl
  have hgate : gateClauses.all (clauseSat (assign yNat sel)) = true :=
    gateClauses_clauseSat yNat sel yy hy
  have hopt : optClauses.all (clauseSat (assign yNat sel)) = true :=
    optClauses_clauseSat yNat sel yy hy choice hselEq hchoice
  have hgen : genCNF.all (clauseSat (assign yNat sel)) = true := by
    unfold genCNF
    rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hindep, hgate⟩, hopt⟩
  exact hno (assign yNat sel) hgen

/-! ## Reflection to `Sat.Valuation` -/

def vOf (b : Nat → Bool) : Sat.Valuation := fun n => b n = true

lemma vneg_ofInt (b : Nat → Bool) (i : Int) :
    (vOf b).neg (Sat.Literal.ofInt i) ↔ ¬ (litTrue b i = true) := by
  cases i with
  | ofNat k =>
      cases k with
      | zero =>
          have h0 : ¬ ((0 : Int) < 0) := by norm_num
          have hz : Sat.Literal.ofInt (Int.ofNat 0) = Sat.Literal.pos 0 := by
            unfold Sat.Literal.ofInt
            change (if (0 : Int) < 0 then Sat.Literal.neg (-(0 : Int) - 1).toNat
              else Sat.Literal.pos ((0 : Int) - 1).toNat) = Sat.Literal.pos 0
            rw [if_neg h0]
            norm_num
          rw [hz]
          rfl
      | succ j =>
          have hpos : ¬ (Int.ofNat (j + 1) < (0 : Int)) :=
            Int.not_lt.mpr (Int.natCast_nonneg _)
          have hsub : ((Int.ofNat (j + 1) - 1).toNat) = j := by
            have h1 : Int.ofNat (j + 1) - 1 = (j : Int) := by
              simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one,
                add_sub_cancel_right]
            rw [h1, Int.toNat_natCast]
          have hz : Sat.Literal.ofInt (Int.ofNat (j + 1)) = Sat.Literal.pos j := by
            unfold Sat.Literal.ofInt
            rw [if_neg hpos, hsub]
          rw [hz]
          rfl
  | negSucc j =>
      have hneg : Int.negSucc j < (0 : Int) := Int.negSucc_lt_zero j
      have hsub : (-Int.negSucc j - 1).toNat = j := by
        have h1 : -Int.negSucc j - 1 = (j : Int) := by
          rw [Int.negSucc_eq]
          have h2 : -(-((j : Int) + 1)) = (j : Int) + 1 := by ring
          rw [h2, add_sub_cancel_right]
        rw [h1, Int.toNat_natCast]
      have hz : Sat.Literal.ofInt (Int.negSucc j) = Sat.Literal.neg j := by
        unfold Sat.Literal.ofInt
        rw [if_pos hneg, hsub]
      rw [hz]
      change (b j = true) ↔ ¬ ((! b j) = true)
      cases b j with
      | false => exact ⟨fun h => fun _ => Bool.noConfusion h, fun h => absurd rfl h⟩
      | true => exact ⟨fun _ => fun h => Bool.noConfusion h, fun _ => rfl⟩

lemma satisfies_of_clauseSat (b : Nat → Bool) (c : List Int)
    (h : clauseSat b c = true) :
    (vOf b).satisfies (c.map Sat.Literal.ofInt) := by
  unfold clauseSat at h
  induction c with
  | nil => simp only [List.any_nil, Bool.false_eq_true] at h
  | cons x xs ih =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      rw [List.map_cons]
      change (vOf b).neg (Sat.Literal.ofInt x) →
        (vOf b).satisfies (xs.map Sat.Literal.ofInt)
      intro hneg
      have hx : ¬ (litTrue b x = true) := (vneg_ofInt b x).mp hneg
      rcases h with h1 | h2
      · exact absurd h1 hx
      · exact ih h2

lemma satisfiesFmla_of_all (b : Nat → Bool) (cs : List (List Int))
    (h : ∀ c ∈ cs, clauseSat b c = true) :
    (vOf b).satisfies_fmla (cs.map (fun c => c.map Sat.Literal.ofInt)) := by
  constructor
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact satisfies_of_clauseSat b c' (h c' hc')

def genFmlaLink : Sat.Fmla := genCNF.map (fun c => c.map Sat.Literal.ofInt)

def litEqLink (a b : Sat.Literal) : Bool :=
  match a, b with
  | .pos i, .pos j => i == j
  | .neg i, .neg j => i == j
  | _, _ => false

def clauseEqLink : List Sat.Literal → List Sat.Literal → Bool
  | [], [] => true
  | x :: xs, y :: ys => litEqLink x y && clauseEqLink xs ys
  | _, _ => false

def fmlaEqLink : List Sat.Clause → List Sat.Clause → Bool
  | [], [] => true
  | x :: xs, y :: ys => clauseEqLink x y && fmlaEqLink xs ys
  | _, _ => false

lemma litEqLink_iff (a b : Sat.Literal) : litEqLink a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [litEqLink, beq_iff_eq, true_iff, false_iff,
    Sat.Literal.pos.injEq, Sat.Literal.neg.injEq, reduceCtorEq]

lemma clauseEqLink_iff (a b : List Sat.Literal) :
    clauseEqLink a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp only [clauseEqLink, true_iff]
      | cons y ys => simp only [clauseEqLink, Bool.false_eq_true, false_iff]; exact fun h => List.cons_ne_nil y ys h.symm
  | cons x xs ih =>
      cases b with
      | nil => simp only [clauseEqLink, Bool.false_eq_true, false_iff]; exact List.cons_ne_nil x xs
      | cons y ys =>
          constructor
          · intro h
            rw [clauseEqLink, Bool.and_eq_true] at h
            rw [(litEqLink_iff x y).mp h.1, (ih ys).mp h.2]
          · intro h
            cases h
            rw [clauseEqLink, Bool.and_eq_true]
            exact ⟨(litEqLink_iff x x).mpr rfl, (ih xs).mpr rfl⟩

lemma fmlaEqLink_iff (a b : Sat.Fmla) : fmlaEqLink a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp only [fmlaEqLink, true_iff]
      | cons y ys => simp only [fmlaEqLink, Bool.false_eq_true, false_iff]; exact fun h => List.cons_ne_nil y ys h.symm
  | cons x xs ih =>
      cases b with
      | nil => simp only [fmlaEqLink, Bool.false_eq_true, false_iff]; exact List.cons_ne_nil x xs
      | cons y ys =>
          constructor
          · intro h
            rw [fmlaEqLink, Bool.and_eq_true] at h
            rw [(clauseEqLink_iff x y).mp h.1, (ih ys).mp h.2]
          · intro h
            cases h
            rw [fmlaEqLink, Bool.and_eq_true]
            exact ⟨(clauseEqLink_iff x x).mpr rfl, (ih xs).mpr rfl⟩

lemma ctx_link : certCtx = genFmlaLink := rfl

theorem cert_unsat : ∀ (v : Sat.Valuation), v.satisfies_fmla genFmlaLink → False := by
  intro v hv
  apply cert_refute v
  rw [ctx_link]
  exact hv

theorem A3F2S0_proved : A3F2S0 := by
  apply A3F2S0_of_no_val
  intro b hb
  exact cert_unsat (vOf b) (satisfiesFmla_of_all b genCNF
    (fun c hc => List.all_eq_true.mp hb c hc))




end A3F2Cert
