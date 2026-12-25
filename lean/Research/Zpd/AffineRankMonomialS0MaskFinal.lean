/- Final SAT-valuation bridge lemmas for the S0 mask certificate. -/
import Research.Zpd.AffineRankMonomialS0MaskLink

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace S0Mask
open ZpdAffineRank.Monomial.S0Finite
open ZpdAffineRank.Monomial.S0Bits
open S0MaskGen
open Sat

def vOf (vals : List Bool) : Sat.Valuation := fun i => vals.getD i false = true

theorem not_true_iff_false (b : Bool) : (¬ (b = true)) ↔ (b = false) := by
  cases b with
  | false =>
      constructor
      · intro _; rfl
      · intro _ h; exact Bool.noConfusion h
  | true =>
      constructor
      · intro h; exact absurd rfl h
      · intro h; exact Bool.noConfusion h

theorem true_iff_not_false (b : Bool) : (b = true) ↔ (Bool.not b = false) := by
  cases b with
  | false =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact Bool.noConfusion h
  | true =>
      constructor <;> intro _ <;> rfl

theorem vneg_ofInt_zero (vals : List Bool) :
    (vOf vals).neg (zlitOfIntLink 0) ↔ (litTrue vals 0 = false) := by
  have hz0 : ¬ ((0 : Int) < 0) := by norm_num
  have hto : ((0 : Int) - 1).toNat = 0 := rfl
  have hz : zlitOfIntLink 0 = Sat.Literal.pos 0 := by
    unfold zlitOfIntLink Sat.Literal.ofInt
    rw [if_neg hz0, hto]
  rw [hz]
  unfold Sat.Valuation.neg vOf litTrue
  dsimp only
  rw [if_neg (by norm_num : ¬ ((0 : Int) < 0))]
  exact not_true_iff_false (vals.getD 0 false)

theorem vneg_ofInt_pos (vals : List Bool) {k : Nat} (hk : 0 < k) :
    (vOf vals).neg (zlitOfIntLink (Int.ofNat k)) ↔ (litTrue vals (Int.ofNat k) = false) := by
  have hnotneg : ¬ ((Int.ofNat k) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
  have hidx : ((Int.ofNat k - 1).toNat) = k - 1 := by
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ j =>
        change ((((j + 1 : Nat) : Int) - 1).toNat) = j
        have h1 : (((j + 1 : Nat) : Int) - 1) = (j : Int) := by
          rw [Int.natCast_add, Int.natCast_one]
          exact Int.add_sub_cancel (j : Int) 1
        rw [h1, Int.toNat_natCast]
  have hz : zlitOfIntLink (Int.ofNat k) = Sat.Literal.pos (k - 1) := by
    unfold zlitOfIntLink Sat.Literal.ofInt
    rw [if_neg hnotneg, hidx]
  rw [hz]
  rw [litTrue_ofNat_pos vals hk]
  unfold Sat.Valuation.neg vOf
  dsimp only
  exact not_true_iff_false (vals.getD (k - 1) false)

theorem vneg_ofInt_negSucc (vals : List Bool) (j : Nat) :
    (vOf vals).neg (zlitOfIntLink (Int.negSucc j)) ↔
      (litTrue vals (Int.negSucc j) = false) := by
  have hneg : Int.negSucc j < 0 := Int.negSucc_lt_zero j
  have hsub : (-Int.negSucc j - 1).toNat = j := by
    have h1 : -Int.negSucc j - 1 = (j : Int) := by
      rw [Int.negSucc_eq, neg_neg]
      exact Int.add_sub_cancel (j : Int) 1
    rw [h1, Int.toNat_natCast]
  have hz : zlitOfIntLink (Int.negSucc j) = Sat.Literal.neg j := by
    unfold zlitOfIntLink Sat.Literal.ofInt
    rw [if_pos hneg, hsub]
  rw [hz]
  have hl : litTrue vals (Int.negSucc j) = Bool.not (vals.getD j false) := by
    unfold litTrue
    rw [if_pos hneg]
    have h1 : -Int.negSucc j = ((j + 1 : Nat) : Int) := by
      rw [Int.negSucc_eq, neg_neg, Int.natCast_add, Int.natCast_one]
    have h2 : (-Int.negSucc j).toNat - 1 = j := by
      rw [h1, Int.toNat_natCast]
      exact Nat.add_sub_cancel j 1
    rw [h2]
  rw [hl]
  unfold Sat.Valuation.neg vOf
  dsimp only
  exact true_iff_not_false (vals.getD j false)

theorem vneg_ofInt_iff (vals : List Bool) (x : Int) :
    (vOf vals).neg (zlitOfIntLink x) ↔ (litTrue vals x = false) := by
  cases x with
  | ofNat k =>
      cases k with
      | zero => exact vneg_ofInt_zero vals
      | succ j => exact vneg_ofInt_pos vals (Nat.succ_pos j)
  | negSucc j => exact vneg_ofInt_negSucc vals j

theorem satisfies_of_clauseOK (vals : List Bool) (c : List Int)
    (h : clauseOK vals c = true) :
    (vOf vals).satisfies (zclauseLink c) := by
  unfold clauseOK at h
  induction c with
  | nil =>
      simp only [List.any_nil, Bool.false_eq_true] at h
  | cons x xs ih =>
      rw [List.any_cons] at h
      rw [zclauseLink, List.map_cons]
      change (vOf vals).neg (zlitOfIntLink x) → (vOf vals).satisfies (zclauseLink xs)
      intro hneg
      have hxf : litTrue vals x = false := (vneg_ofInt_iff vals x).mp hneg
      rw [hxf] at h
      simp only [Bool.false_or] at h
      exact ih h

theorem satisfies_fmla_of_clausesOK (vals : List Bool) (cs : List (List Int))
    (h : clausesOK vals cs = true) :
    (vOf vals).satisfies_fmla (cs.map zclauseLink) := by
  refine ⟨?_⟩
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  exact satisfies_of_clauseOK vals c0 (List.all_eq_true.mp h c0 hc0)

end S0Mask
namespace S0Mask
open ZpdAffineRank.Monomial.S0Finite
open S0MaskGen

theorem eq_four_of_length_four {α : Type} :
    ∀ (l : List α), l.length = 4 → ∃ x1 x2 x3 x4, l = [x1, x2, x3, x4] := by
  intro l
  match l with
  | [] => intro h; simp only [List.length_nil] at h; exact absurd h (by norm_num)
  | x1 :: r1 =>
      match r1 with
      | [] => intro h; simp only [List.length_cons, List.length_nil] at h; exact absurd h (by norm_num)
      | x2 :: r2 =>
          match r2 with
          | [] => intro h; simp only [List.length_cons, List.length_nil] at h; exact absurd h (by norm_num)
          | x3 :: r3 =>
              match r3 with
              | [] => intro h; simp only [List.length_cons, List.length_nil] at h; exact absurd h (by norm_num)
              | x4 :: r4 =>
                  match r4 with
                  | [] => intro _; exact ⟨x1, x2, x3, x4, rfl⟩
                  | x5 :: r5 =>
                      intro h
                      simp only [List.length_cons] at h
                      linarith

theorem foldl_xor_perm {l1 l2 : List Nat} (h : List.Perm l1 l2) :
    ∀ (a : Nat), l1.foldl (fun acc y => acc ^^^ y) a =
      l2.foldl (fun acc y => acc ^^^ y) a := by
  induction h with
  | nil => intro a; rfl
  | cons x _ ih =>
      intro a
      simp only [List.foldl_cons]
      exact ih (a ^^^ x)
  | swap x y l =>
      intro a
      simp only [List.foldl_cons]
      have hstart : (a ^^^ x) ^^^ y = (a ^^^ y) ^^^ x := by
        rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm x y]
      rw [hstart]
  | trans _ _ ih1 ih2 =>
      intro a
      rw [ih1 a, ih2 a]

theorem mem_four_1 (a b c d : Nat) : a ∈ [a, b, c, d] :=
  List.mem_cons_self ..
theorem mem_four_2 (a b c d : Nat) : b ∈ [a, b, c, d] :=
  List.mem_cons_of_mem a (List.mem_cons_self ..)
theorem mem_four_3 (a b c d : Nat) : c ∈ [a, b, c, d] :=
  List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..))
theorem mem_four_4 (a b c d : Nat) : d ∈ [a, b, c, d] :=
  List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c
    (List.mem_cons_self ..)))

theorem mask_exists_of_sorted
    (sorted : ∀ a b c d : Nat, a ≠ 0 → a < 2^20 → b ≠ 0 → b < 2^20 →
       c ≠ 0 → c < 2^20 → d ≠ 0 → d < 2^20 →
       a ^^^ b ^^^ c ^^^ d = 0 → a ≤ b → b ≤ c → c ≤ d →
       ∃ i < 155, allNot a (WperpList.getD i []) = false ∧
         allNot b (WperpList.getD i []) = false ∧
         allNot c (WperpList.getD i []) = false ∧
         allNot d (WperpList.getD i []) = false)
    (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0) :
    ∃ i < 155, allNot a (WperpList.getD i []) = false ∧
      allNot b (WperpList.getD i []) = false ∧
      allNot c (WperpList.getD i []) = false ∧
      allNot d (WperpList.getD i []) = false := by
  set s := List.insertionSort (fun x y : Nat => x ≤ y) [a, b, c, d] with hsdef
  have hperm : s.Perm [a, b, c, d] := by
    rw [hsdef]; exact List.perm_insertionSort (fun x y : Nat => x ≤ y) [a, b, c, d]
  have hsort : s.SortedLE := by
    rw [hsdef]; exact List.sortedLE_insertionSort (l := ([a, b, c, d] : List Nat))
  have hlen : s.length = 4 := by
    rw [hsdef, List.length_insertionSort]; rfl
  obtain ⟨x1, x2, x3, x4, hs⟩ := eq_four_of_length_four s hlen
  rw [hs] at hperm hsort
  have hpair := List.sortedLE_iff_pairwise.mp hsort
  rw [List.pairwise_cons] at hpair
  obtain ⟨h1all, hpair2⟩ := hpair
  rw [List.pairwise_cons] at hpair2
  obtain ⟨h2all, hpair3⟩ := hpair2
  rw [List.pairwise_cons] at hpair3
  obtain ⟨h3all, _⟩ := hpair3
  have hp12 : x1 ≤ x2 := h1all x2 (List.mem_cons_self ..)
  have hp23 : x2 ≤ x3 := h2all x3 (List.mem_cons_self ..)
  have hp34 : x3 ≤ x4 := h3all x4 (List.mem_cons_self ..)
  have hxor : x1 ^^^ x2 ^^^ x3 ^^^ x4 = 0 := by
    have hfold := foldl_xor_perm (l1 := [x1, x2, x3, x4]) (l2 := [a, b, c, d]) hperm 0
    have hl : ([x1, x2, x3, x4] : List Nat).foldl (fun acc y => acc ^^^ y) 0 =
        x1 ^^^ x2 ^^^ x3 ^^^ x4 := by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
    have hr : ([a, b, c, d] : List Nat).foldl (fun acc y => acc ^^^ y) 0 = 0 := by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
      exact hsum
    rw [← hl, hfold, hr]
  have hmem_prop : ∀ z ∈ [x1, x2, x3, x4], z ≠ 0 ∧ z < 2^20 := by
    intro z hz
    have hz2 : z ∈ [a, b, c, d] := hperm.mem_iff.mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | rfl | rfl | rfl
    · exact ⟨ha0, halt⟩
    · exact ⟨hb0, hblt⟩
    · exact ⟨hc0, hclt⟩
    · exact ⟨hd0, hdlt⟩
  have hx1 := hmem_prop x1 (mem_four_1 x1 x2 x3 x4)
  have hx2 := hmem_prop x2 (mem_four_2 x1 x2 x3 x4)
  have hx3 := hmem_prop x3 (mem_four_3 x1 x2 x3 x4)
  have hx4 := hmem_prop x4 (mem_four_4 x1 x2 x3 x4)
  obtain ⟨i, hi, hf1, hf2, hf3, hf4⟩ :=
    sorted x1 x2 x3 x4 hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2 hx4.1 hx4.2
      hxor hp12 hp23 hp34
  have hall : ∀ z ∈ [a, b, c, d], allNot z (WperpList.getD i []) = false := by
    intro z hz
    have hz' : z ∈ [x1, x2, x3, x4] := hperm.mem_iff.mpr hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf4
  exact ⟨i, hi, hall a (mem_four_1 a b c d), hall b (mem_four_2 a b c d),
    hall c (mem_four_3 a b c d), hall d (mem_four_4 a b c d)⟩

end S0Mask

namespace S0Mask
open ZpdAffineRank.Monomial.S0Finite
open ZpdAffineRank.Monomial.S0Bits
open S0MaskGen
open Sat

def genFmla : Sat.Fmla := genFmlaLink

theorem ctx_eq_gen : s0minCtx = genFmla := ctx_eq_genLink

theorem sorted_false (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcover : ∀ i < 155, allNot a (WperpList.getD i []) = true ∨
      allNot b (WperpList.getD i []) = true ∨
      allNot c (WperpList.getD i []) = true ∨
      allNot d (WperpList.getD i []) = true) : False := by
  have hOK : clausesOK (allVals a b c d) genClauses = true :=
    clausesOK_sorted a b c d ha0 halt hb0 hblt hc0 hclt hd0 hdlt hsum hab hbc hcd hcover
  have hsat : (vOf (allVals a b c d)).satisfies_fmla s0minCtx := by
    rw [ctx_eq_gen]
    exact satisfies_fmla_of_clausesOK (allVals a b c d) genClauses hOK
  exact s0minProof (vOf (allVals a b c d)) hsat

theorem mask_exists_sorted (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ i < 155, allNot a (WperpList.getD i []) = false ∧
      allNot b (WperpList.getD i []) = false ∧
      allNot c (WperpList.getD i []) = false ∧
      allNot d (WperpList.getD i []) = false := by
  by_contra h
  apply sorted_false a b c d ha0 halt hb0 hblt hc0 hclt hd0 hdlt hsum hab hbc hcd
  intro i hi
  by_contra hc
  apply h
  refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
  · cases hb : allNot a (WperpList.getD i []) with
    | false => rfl
    | true => exact absurd (Or.inl hb) hc
  · cases hb : allNot b (WperpList.getD i []) with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inl hb)) hc
  · cases hb : allNot c (WperpList.getD i []) with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inr (Or.inl hb))) hc
  · cases hb : allNot d (WperpList.getD i []) with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inr (Or.inr hb))) hc

theorem mask_exists (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0) :
    ∃ i < 155, allNot a (WperpList.getD i []) = false ∧
      allNot b (WperpList.getD i []) = false ∧
      allNot c (WperpList.getD i []) = false ∧
      allNot d (WperpList.getD i []) = false :=
  mask_exists_of_sorted mask_exists_sorted a b c d ha0 halt hb0 hblt
    hc0 hclt hd0 hdlt hsum

theorem mask_exists_not_true (a b c d : Nat)
    (ha0 : a ≠ 0) (halt : a < 2^20) (hb0 : b ≠ 0) (hblt : b < 2^20)
    (hc0 : c ≠ 0) (hclt : c < 2^20) (hd0 : d ≠ 0) (hdlt : d < 2^20)
    (hsum : a ^^^ b ^^^ c ^^^ d = 0) :
    ∃ i < 155, (¬ allNot a (WperpList.getD i []) = true) ∧
      (¬ allNot b (WperpList.getD i []) = true) ∧
      (¬ allNot c (WperpList.getD i []) = true) ∧
      (¬ allNot d (WperpList.getD i []) = true) := by
  obtain ⟨i, hi, h1, h2, h3, h4⟩ :=
    mask_exists a b c d ha0 halt hb0 hblt hc0 hclt hd0 hdlt hsum
  refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
  · rw [h1]; intro h; exact Bool.noConfusion h
  · rw [h2]; intro h; exact Bool.noConfusion h
  · rw [h3]; intro h; exact Bool.noConfusion h
  · rw [h4]; intro h; exact Bool.noConfusion h

end S0Mask
