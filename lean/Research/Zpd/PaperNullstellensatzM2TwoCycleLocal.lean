import Research.Zpd.PaperNullstellensatzM2TwoCycleJoin

/-!
# Exact local products for the two-cycle matrix gadgets

The nonterminal matrices of `singleCycle` form a matrix-unit path.  This file
computes that path exactly and derives the three surviving endpoint
evaluations.  All results are unconditional and hold over every field.
-/

open scoped BigOperators
open Matrix
open Classical
open Equiv

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- The product of the first `k` staircase matrices, in increasing order. -/
def stairProd {d : ℕ} (v : ℕ → Fin d) (k : ℕ) : Matrix (Fin d) (Fin d) F :=
  ((List.range k).map (stairMatrix (F := F) v)).prod

lemma stairProd_zero {d : ℕ} (v : ℕ → Fin d) :
    stairProd (F := F) v 0 = 1 := by
  rfl

lemma stairProd_succ {d : ℕ} (v : ℕ → Fin d) (k : ℕ) :
    stairProd (F := F) v (k + 1) = stairProd (F := F) v k * stairMatrix v k := by
  exact List.prod_range_succ (stairMatrix (F := F) v) k

/-- A nonempty initial staircase path joins its first vertex to vertex `k / 2`. -/
theorem stairProd_eq_mu {d : ℕ} (v : ℕ → Fin d) {k : ℕ} (hk : 1 ≤ k) :
    stairProd (F := F) v k = mu F d (v 0) (v (k / 2)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [show (1 : ℕ) = 0 + 1 by rfl, stairProd_succ, stairProd_zero, one_mul]
      have hdiv : 1 / 2 = 0 := by omega
      rw [hdiv]
      unfold stairMatrix
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
  | succ k hk ih =>
      rw [stairProd_succ, ih]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      rcases hmod with heven | hodd
      · have hrow : k / 2 = k / 2 := rfl
        rw [stairMatrix, if_pos heven, mu_mul, if_pos rfl]
        congr 2
        exact (by omega)
      · have hnext : k / 2 + 1 = (k + 1) / 2 := by omega
        rw [stairMatrix, if_neg (by omega : ¬ k % 2 = 0), mu_mul, if_pos rfl]
        rw [hnext]

/-- The ordered product of all nonterminal matrices in `singleCycle`. -/
def cyclePath {d : ℕ} (n : ℕ) (v : ℕ → Fin d) : Matrix (Fin d) (Fin d) F :=
  stairProd (F := F) v (n - 2) * stairMatrix v (2 * (n / 2) - 1)

/-- The full nonterminal path joins vertex zero to vertex `n / 2`. -/
theorem cyclePath_eq_mu {d : ℕ} (v : ℕ → Fin d) {n : ℕ} (hn : 2 ≤ n) :
    cyclePath (F := F) n v = mu F d (v 0) (v (n / 2)) := by
  by_cases hk : n - 2 = 0
  · have hn2 : n = 2 := by omega
    subst n
    unfold cyclePath
    rw [show 2 - 2 = 0 by rfl, stairProd_zero, one_mul]
    have hidx : 2 * (2 / 2) - 1 = 1 := by omega
    rw [hidx]
    have hq : 2 / 2 = 1 := by omega
    rw [hq]
    unfold stairMatrix
    simp only [Nat.one_mod]
    rw [if_neg (by omega : ¬ (1 : ℕ) = 0)]
  · have hkpos : 1 ≤ n - 2 := by omega
    unfold cyclePath
    rw [stairProd_eq_mu v hkpos]
    have hpar : (2 * (n / 2) - 1) % 2 = 1 := by omega
    rw [stairMatrix, if_neg (by omega : ¬ (2 * (n / 2) - 1) % 2 = 0)]
    have hrow : (n - 2) / 2 = (2 * (n / 2) - 1) / 2 := by omega
    have hrowv : v ((n - 2) / 2) = v ((2 * (n / 2) - 1) / 2) := congrArg v hrow
    rw [Zpd.PaperM2.mu_mul, if_pos hrowv]
    congr 2
    exact (by omega)

/-- Row index of a nonterminal matrix unit. -/
def pathRow {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (i : Fin n) : Fin d :=
  v (stairIndex n i.val / 2)

/-- Column index of a nonterminal matrix unit. -/
def pathCol {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (i : Fin n) : Fin d :=
  v (stairIndex n i.val / 2 + stairIndex n i.val % 2)

/-- A nonterminal matrix, before identifying it with `singleCycle`. -/
def pathUnit {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (i : Fin n) :
    Matrix (Fin d) (Fin d) F :=
  stairMatrix v (stairIndex n i.val)

lemma pathUnit_eq_mu {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (i : Fin n) :
    pathUnit (F := F) n v i = mu F d (pathRow n v i) (pathCol n v i) := by
  unfold pathUnit stairMatrix pathRow pathCol
  split_ifs with h
  · simp only [h, Nat.add_zero]
  · have hodd : stairIndex n i.val % 2 = 1 := by omega
    simp only [hodd]

lemma pathRow_le {d : ℕ} (n : ℕ) (v : ℕ → Fin d) {i : Fin n}
    (hn : 2 ≤ n) (hi : i.val + 1 < n) : (stairIndex n i.val) / 2 ≤ n / 2 :=
  stairIndex_div_two_le hn hi

lemma pathCol_le {d : ℕ} (n : ℕ) (v : ℕ → Fin d) {i : Fin n}
    (hn : 2 ≤ n) (hi : i.val + 1 < n) :
    stairIndex n i.val / 2 + stairIndex n i.val % 2 ≤ n / 2 := by
  have hbound := stairIndex_div_two_add_one_le hn hi
  have hmod : stairIndex n i.val % 2 < 2 := Nat.mod_lt _ (by omega)
  exact (by omega)

/-- `stairIndex` is strictly increasing on the nonterminal labels. -/
lemma stairIndex_lt_stairIndex {n : ℕ} {a b : Fin n}
    (ha : a.val + 1 < n) (hb : b.val + 1 < n) (hab : a.val < b.val) :
    stairIndex n a.val < stairIndex n b.val := by
  unfold stairIndex
  split_ifs with ha' hb' <;> omega

lemma eq_of_stairIndex_eq {n : ℕ} {a b : Fin n}
    (ha : a.val + 1 < n) (hb : b.val + 1 < n)
    (h : stairIndex n a.val = stairIndex n b.val) : a = b := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := stairIndex_lt_stairIndex ha hb hlt
    exact (by omega)
  · have hstrict := stairIndex_lt_stairIndex hb ha hgt
    exact (by omega)

lemma lt_of_stairIndex_lt {n : ℕ} {a b : Fin n}
    (ha : a.val + 1 < n) (hb : b.val + 1 < n)
    (h : stairIndex n a.val < stairIndex n b.val) : a.val < b.val := by
  by_contra hnot
  have hba : b.val ≤ a.val := by omega
  rcases hba.eq_or_lt with heq | hlt
  · have hab : a = b := Fin.ext heq.symm
    subst b
    exact (by omega)
  · have hstrict := stairIndex_lt_stairIndex hb ha hlt
    exact (by omega)

/-- Compatibility of two distinct nonterminal units forces their label order. -/
theorem lt_of_pathUnit_mul_ne_zero {d : ℕ} (n : ℕ) (v : ℕ → Fin d)
    {a b : Fin n} (hn : 2 ≤ n) (ha : a.val + 1 < n) (hb : b.val + 1 < n)
    (hv : Set.InjOn v (Set.Iic (n / 2))) (hab : a ≠ b)
    (hmul : pathUnit (F := F) n v a * pathUnit (F := F) n v b ≠ 0) :
    a.val < b.val := by
  have hcomp : pathCol n v a = pathRow n v b := by
    by_contra hne
    apply hmul
    rw [pathUnit_eq_mu, pathUnit_eq_mu, Zpd.PaperM2.mu_mul, if_neg hne]
  have hca : stairIndex n a.val / 2 + stairIndex n a.val % 2 ≤ n / 2 :=
    pathCol_le n v hn ha
  have hrb : stairIndex n b.val / 2 ≤ n / 2 := pathRow_le n v hn hb
  have hindices : stairIndex n a.val / 2 + stairIndex n a.val % 2 =
      stairIndex n b.val / 2 := hv hca hrb hcomp
  have hja : stairIndex n a.val % 2 = 0 ∨ stairIndex n a.val % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  have hle : stairIndex n a.val ≤ stairIndex n b.val := by
    rcases hja with heven | hodd <;> omega
  rcases hle.eq_or_lt with heq | hlt
  · exact (hab (eq_of_stairIndex_eq ha hb heq)).elim
  · exact lt_of_stairIndex_lt ha hb hlt

/-- Every nonzero nonterminal product is strictly sorted by its labels. -/
theorem sortedLT_of_pathUnit_prod_ne_zero {d : ℕ} (n : ℕ) (v : ℕ → Fin d)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (l : List (Fin n)) (hnonterminal : ∀ i ∈ l, i.val + 1 < n)
    (hnodup : l.Nodup) (hprod : (l.map (pathUnit (F := F) n v)).prod ≠ 0) :
    l.SortedLT := by
  rw [List.sortedLT_iff_isChain]
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
      cases t with
      | nil => exact List.isChain_singleton a
      | cons b u =>
          rw [List.isChain_cons_cons]
          have htail : ((b :: u).map (pathUnit (F := F) n v)).prod ≠ 0 := by
            intro hzero
            apply hprod
            change pathUnit (F := F) n v a *
              ((b :: u).map (pathUnit (F := F) n v)).prod = 0
            rw [hzero, mul_zero]
          have habmul : pathUnit (F := F) n v a * pathUnit (F := F) n v b ≠ 0 := by
            intro hzero
            apply hprod
            simp only [List.map_cons, List.prod_cons]
            rw [← mul_assoc, hzero, zero_mul]
          have hab : a ≠ b := by
            intro heq
            subst b
            exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
          refine ⟨lt_of_pathUnit_mul_ne_zero n v hn
            (hnonterminal a List.mem_cons_self)
            (hnonterminal b (List.mem_cons_of_mem a List.mem_cons_self)) hv hab habmul, ?_⟩
          apply ih
          · intro i hi
            exact hnonterminal i (List.mem_cons_of_mem a hi)
          · exact (List.nodup_cons.mp hnodup).2
          · exact htail

/-- The terminal label, represented without a dependent cast. -/
def terminalLabel (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- The zero label, represented without a dependent cast. -/
def zeroLabel (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The nonterminal labels in their increasing order. -/
def earlyLabels (n : ℕ) (hn : 2 ≤ n) : List (Fin n) :=
  List.ofFn fun i : Fin (n - 1) => ⟨i.val, by omega⟩

/-- The labels strictly between the zero and terminal labels. -/
def tailLabels (n : ℕ) (hn : 2 ≤ n) : List (Fin n) :=
  List.ofFn fun i : Fin (n - 2) => ⟨i.val + 1, by omega⟩

/-- Identity word: all labels in increasing order. -/
def identityLabels (n : ℕ) (hn : 2 ≤ n) : List (Fin n) :=
  earlyLabels n hn ++ [terminalLabel n hn]

/-- Full-cycle word: the terminal label followed by all other labels. -/
def fullLabels (n : ℕ) (hn : 2 ≤ n) : List (Fin n) :=
  terminalLabel n hn :: earlyLabels n hn

/-- Lens word: the terminal label is inserted immediately after label zero. -/
def lensLabels (n : ℕ) (hn : 2 ≤ n) : List (Fin n) :=
  zeroLabel n hn :: terminalLabel n hn :: tailLabels n hn

lemma singleCycle_terminal {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 2 ≤ n) :
    singleCycle n v γ (terminalLabel n hn) =
      mu F d (v (n / 2)) (v (n / 2)) + γ • mu F d (v 0) (v 0) := by
  unfold singleCycle
  rw [if_neg (by simp only [terminalLabel]; omega)]

lemma singleCycle_zero {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 3 ≤ n) :
    singleCycle n v γ (zeroLabel n (by omega)) = mu F d (v 0) (v 0) := by
  unfold singleCycle
  rw [if_pos (by simp only [zeroLabel]; omega)]
  have hindex : stairIndex n 0 = 0 := by
    unfold stairIndex
    rw [if_pos (by omega)]
  change stairMatrix v (stairIndex n 0) = mu F d (v 0) (v 0)
  rw [hindex]
  unfold stairMatrix
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]

/-- A regular prefix at fixed gadget length is the corresponding staircase product. -/
lemma regularPrefix_prod {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n k : ℕ} (hk : k + 2 ≤ n) :
    (List.ofFn fun i : Fin k =>
      singleCycle n v γ ⟨i.val, by omega⟩).prod = stairProd (F := F) v k := by
  induction k with
  | zero =>
      exact stairProd_zero v |>.symm
  | succ k ih =>
      rw [List.ofFn_succ', List.prod_concat]
      have hprefix :
          (List.ofFn fun i : Fin k =>
            singleCycle n v γ ⟨i.castSucc.val, by omega⟩).prod =
              stairProd (F := F) v k := ih (by omega)
      rw [hprefix, stairProd_succ]
      congr 1
      change singleCycle n v γ ⟨k, by omega⟩ = stairMatrix v k
      unfold singleCycle
      rw [if_pos (by change k + 1 < n; omega)]
      change stairMatrix v (stairIndex n k) = stairMatrix v k
      have hindex : stairIndex n k = k := by
        unfold stairIndex
        rw [if_pos (by omega)]
      rw [hindex]

/-- The increasing product of the nonterminal matrices is exactly `cyclePath`. -/
theorem earlyLabels_prod {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 2 ≤ n) :
    ((earlyLabels n hn).map (singleCycle n v γ)).prod = cyclePath (F := F) n v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold earlyLabels
  rw [List.ofFn_succ', List.map_concat, List.prod_concat]
  have hregular :
      (List.ofFn (singleCycle (k + 2) v γ ∘ fun i : Fin k =>
        ⟨i.castSucc.val, by omega⟩)).prod = stairProd (F := F) v k :=
    regularPrefix_prod v γ (n := k + 2) (k := k) (by omega)
  rw [List.map_ofFn, hregular]
  unfold cyclePath
  congr 1
  change singleCycle (k + 2) v γ ⟨k, by omega⟩ =
    stairMatrix v (2 * ((k + 2) / 2) - 1)
  unfold singleCycle
  rw [if_pos (by change k + 1 < k + 2; omega)]
  change stairMatrix v (stairIndex (k + 2) k) =
    stairMatrix v (2 * ((k + 2) / 2) - 1)
  have hindex : stairIndex (k + 2) k = 2 * ((k + 2) / 2) - 1 := by
    unfold stairIndex
    rw [if_neg (by omega)]
  rw [hindex]

lemma earlyLabels_eq_zero_tail {n : ℕ} (hn : 3 ≤ n) :
    earlyLabels n (by omega) = zeroLabel n (by omega) :: tailLabels n (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold earlyLabels tailLabels zeroLabel
  simp only [show k + 3 - 1 = k + 1 + 1 by omega]
  rw [List.ofFn_succ]
  congr 1

/-- Identity evaluation of the single-cycle list. -/
theorem identityLabels_eval {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 2 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    ((identityLabels n hn).map (singleCycle n v γ)).prod =
      mu F d (v 0) (v (n / 2)) := by
  unfold identityLabels
  rw [List.map_append, List.prod_append, earlyLabels_prod, cyclePath_eq_mu v hn]
  simp only [List.map_singleton, List.prod_singleton, singleCycle_terminal]
  rw [mul_add, Zpd.PaperM2.mu_mul, if_pos rfl, add_eq_left]
  rw [mul_smul_comm, Zpd.PaperM2.mu_mul, if_neg (Ne.symm hv), smul_zero]

/-- Full-cycle evaluation; its coefficient is exactly `γ`. -/
theorem fullLabels_eval {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 2 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    ((fullLabels n hn).map (singleCycle n v γ)).prod =
      γ • mu F d (v 0) (v (n / 2)) := by
  unfold fullLabels
  rw [List.map_cons, List.prod_cons, singleCycle_terminal,
    earlyLabels_prod, cyclePath_eq_mu v hn, add_mul]
  rw [Zpd.PaperM2.mu_mul, if_neg (Ne.symm hv), zero_add, smul_mul_assoc,
    Zpd.PaperM2.mu_mul, if_pos rfl]

/-- Lens evaluation; it has the same matrix unit and scalar as the full cycle. -/
theorem lensLabels_eval {d : ℕ} (v : ℕ → Fin d) (γ : F)
    {n : ℕ} (hn : 3 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    ((lensLabels n (by omega)).map (singleCycle n v γ)).prod =
      γ • mu F d (v 0) (v (n / 2)) := by
  have healy := earlyLabels_prod v γ (show 2 ≤ n by omega)
  rw [earlyLabels_eq_zero_tail hn, List.map_cons, List.prod_cons,
    singleCycle_zero v γ hn] at healy
  unfold lensLabels
  rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
    singleCycle_zero v γ hn, singleCycle_terminal]
  rw [← mul_assoc, mul_add, Zpd.PaperM2.mu_mul, if_neg hv, zero_add,
    mul_smul_comm, Zpd.PaperM2.mu_mul, if_pos rfl]
  rw [smul_mul_assoc]
  rw [show mu F d (v 0) (v 0) *
      ((tailLabels n (by omega)).map (singleCycle n v γ)).prod =
      cyclePath (F := F) n v from healy]
  rw [cyclePath_eq_mu v (by omega)]

lemma singleCycle_eq_pathUnit {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    {i : Fin n} (hi : i.val + 1 < n) :
    singleCycle n v γ i = pathUnit (F := F) n v i := by
  unfold singleCycle pathUnit
  rw [if_pos hi]

lemma map_singleCycle_eq_pathUnit {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    {l : List (Fin n)} (hl : ∀ i ∈ l, i.val + 1 < n) :
    l.map (singleCycle n v γ) = l.map (pathUnit (F := F) n v) :=
  List.map_congr_left fun a ha => singleCycle_eq_pathUnit n v γ (hl a ha)

lemma nonterminal_of_ne_terminal {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ terminalLabel n hn) : i.val + 1 < n := by
  have hval : i.val ≠ n - 1 := by
    intro heq
    apply hi
    apply Fin.ext
    exact heq
  exact (by omega)

lemma mem_earlyLabels_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ∈ earlyLabels n hn ↔ i ≠ terminalLabel n hn := by
  constructor
  · intro hi hterm
    rw [earlyLabels, List.mem_ofFn] at hi
    obtain ⟨j, hj⟩ := hi
    have hval := congrArg Fin.val (hj.trans hterm)
    have htermval : (terminalLabel n hn).val = n - 1 := rfl
    rw [htermval] at hval
    have hjval : (⟨j.val, by omega⟩ : Fin n).val = j.val := rfl
    rw [hjval] at hval
    have hjbound := j.isLt
    exact (by omega)
  · intro hi
    have hnon := nonterminal_of_ne_terminal hn hi
    rw [earlyLabels, List.mem_ofFn]
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    apply Fin.ext
    rfl

lemma mem_tailLabels_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ∈ tailLabels n hn ↔ i ≠ terminalLabel n hn ∧ i ≠ zeroLabel n hn := by
  constructor
  · intro hi
    rw [tailLabels, List.mem_ofFn] at hi
    obtain ⟨j, hj⟩ := hi
    have hval := congrArg Fin.val hj
    have hjval : (⟨j.val + 1, by omega⟩ : Fin n).val = j.val + 1 := rfl
    rw [hjval] at hval
    have hjbound := j.isLt
    constructor
    · intro hterm
      have ht := congrArg Fin.val hterm
      have htv : (terminalLabel n hn).val = n - 1 := rfl
      rw [htv] at ht
      exact (by omega)
    · intro hzero
      have hz := congrArg Fin.val hzero
      have hzv : (zeroLabel n hn).val = 0 := rfl
      rw [hzv] at hz
      exact (by omega)
  · rintro ⟨hit, hiz⟩
    have hnon := nonterminal_of_ne_terminal hn hit
    have hival : i.val ≠ 0 := by
      intro hzero
      apply hiz
      apply Fin.ext
      exact hzero
    rw [tailLabels, List.mem_ofFn]
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hval : i.val - 1 + 1 = i.val := by omega
    exact hval

lemma earlyLabels_sortedLT {n : ℕ} (hn : 2 ≤ n) :
    (earlyLabels n hn).SortedLT := by
  unfold earlyLabels
  rw [List.sortedLT_ofFn_iff]
  intro a b hab
  exact hab

lemma tailLabels_sortedLT {n : ℕ} (hn : 2 ≤ n) :
    (tailLabels n hn).SortedLT := by
  unfold tailLabels
  rw [List.sortedLT_ofFn_iff]
  intro a b hab
  exact Nat.add_lt_add_right hab 1

/-- No nonterminal matrix can follow the terminal diagonal at vertex `n / 2`. -/
theorem eq_nil_of_terminalLast_product_ne_zero {d : ℕ} (n : ℕ) (v : ℕ → Fin d)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    {pre post : List (Fin n)} (hpost : ∀ i ∈ post, i.val + 1 < n)
    (hprod : (pre.map (pathUnit (F := F) n v)).prod *
      mu F d (v (n / 2)) (v (n / 2)) *
        (post.map (pathUnit (F := F) n v)).prod ≠ 0) : post = [] := by
  cases post with
  | nil => rfl
  | cons b u =>
      exfalso
      have hb := hpost b List.mem_cons_self
      have hj := stairIndex_lt_two_mul hn hb
      have hrowlt : stairIndex n b.val / 2 < n / 2 := by omega
      have hneq : v (n / 2) ≠ pathRow n v b := by
        intro heq
        have hindex : n / 2 = stairIndex n b.val / 2 :=
          hv (Nat.le_refl _) (Nat.le_of_lt hrowlt) heq
        exact (by omega)
      have hzero : mu F d (v (n / 2)) (v (n / 2)) *
          pathUnit (F := F) n v b = 0 := by
        rw [pathUnit_eq_mu, Zpd.PaperM2.mu_mul, if_neg hneq]
      apply hprod
      simp only [List.map_cons, List.prod_cons]
      calc
        (pre.map (pathUnit (F := F) n v)).prod *
            mu F d (v (n / 2)) (v (n / 2)) *
            (pathUnit (F := F) n v b * (u.map (pathUnit (F := F) n v)).prod) =
          (pre.map (pathUnit (F := F) n v)).prod *
            ((mu F d (v (n / 2)) (v (n / 2)) * pathUnit (F := F) n v b) *
              (u.map (pathUnit (F := F) n v)).prod) := by
                exact (mul_assoc _ _ _).trans
                  (congrArg (fun X => _ * X) (mul_assoc _ _ _).symm)
        _ = 0 := by rw [hzero, zero_mul, mul_zero]

/-- If the zero-terminal summand survives a nonempty sorted prefix, that prefix
is exactly the singleton containing label zero. -/
theorem eq_zero_singleton_of_terminalZero_product_ne_zero {d : ℕ}
    (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    {pre post : List (Fin n)} (hpre : ∀ i ∈ pre, i.val + 1 < n)
    (hsorted : pre.SortedLT) (hnil : pre ≠ [])
    (hprod : (pre.map (pathUnit (F := F) n v)).prod *
      (γ • mu F d (v 0) (v 0)) * (post.map (pathUnit (F := F) n v)).prod ≠ 0) :
    pre = [zeroLabel n hn] := by
  obtain ⟨pre', a, rfl⟩ := (List.eq_nil_or_concat pre).resolve_left hnil
  have ha : a.val + 1 < n := by
    apply hpre
    rw [List.concat_eq_append]
    exact List.mem_concat_self
  have hca : stairIndex n a.val / 2 + stairIndex n a.val % 2 ≤ n / 2 :=
    pathCol_le n v hn ha
  have hcol : stairIndex n a.val / 2 + stairIndex n a.val % 2 = 0 := by
    by_contra hne
    have hneq : pathCol n v a ≠ v 0 := by
      intro heq
      have hindex : stairIndex n a.val / 2 + stairIndex n a.val % 2 = 0 :=
        hv hca (Nat.zero_le _) heq
      exact hne hindex
    have hzero : pathUnit (F := F) n v a * (γ • mu F d (v 0) (v 0)) = 0 := by
      rw [pathUnit_eq_mu, mul_smul_comm, Zpd.PaperM2.mu_mul, if_neg hneq, smul_zero]
    apply hprod
    rw [List.map_concat, List.prod_concat]
    calc
      (((pre'.map (pathUnit (F := F) n v)).prod * pathUnit (F := F) n v a) *
          (γ • mu F d (v 0) (v 0))) * (post.map (pathUnit (F := F) n v)).prod =
        ((pre'.map (pathUnit (F := F) n v)).prod *
          (pathUnit (F := F) n v a * (γ • mu F d (v 0) (v 0)))) *
            (post.map (pathUnit (F := F) n v)).prod := by noncomm_ring
      _ = 0 := by rw [hzero, mul_zero, zero_mul]
  have hja : stairIndex n a.val = 0 := by omega
  have hazero : a = zeroLabel n hn := by
    apply Fin.ext
    change a.val = 0
    unfold stairIndex at hja
    split_ifs at hja <;> omega
  subst a
  cases pre' with
  | nil => rfl
  | cons b u =>
      exfalso
      have hlt : b < zeroLabel n hn := by
        have hp := hsorted.pairwise
        rw [List.concat_eq_append, List.pairwise_append] at hp
        exact hp.2.2 b List.mem_cons_self (zeroLabel n hn) List.mem_cons_self
      have hval : b.val < 0 := hlt
      exact (by omega)

/-- **Local ordered-word classification.**  Splitting a complete nodup word at
its terminal label leaves exactly the identity, full-cycle, and lens words. -/
theorem eq_identity_or_full_or_lens_of_split {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (pre post : List (Fin n))
    (hnodup : (pre ++ terminalLabel n hn :: post).Nodup)
    (hall : ∀ i, i ∈ pre ++ terminalLabel n hn :: post)
    (hprod : ((pre ++ terminalLabel n hn :: post).map
      (singleCycle n v γ)).prod ≠ 0) :
    pre ++ terminalLabel n hn :: post = identityLabels n hn ∨
      pre ++ terminalLabel n hn :: post = fullLabels n hn ∨
        pre ++ terminalLabel n hn :: post = lensLabels n hn := by
  have hparts := List.nodup_append.mp hnodup
  have hpreNodup := hparts.1
  have hpostNodup := (List.nodup_cons.mp hparts.2.1).2
  have hpreNe : ∀ i ∈ pre, i ≠ terminalLabel n hn := by
    intro i hi
    exact hparts.2.2 i hi (terminalLabel n hn) List.mem_cons_self
  have hpostNe : ∀ i ∈ post, i ≠ terminalLabel n hn := by
    intro i hi hterm
    subst i
    exact (List.nodup_cons.mp hparts.2.1).1 hi
  have hpre : ∀ i ∈ pre, i.val + 1 < n := by
    intro i hi
    exact nonterminal_of_ne_terminal hn (hpreNe i hi)
  have hpost : ∀ i ∈ post, i.val + 1 < n := by
    intro i hi
    exact nonterminal_of_ne_terminal hn (hpostNe i hi)
  have hprepost : ∀ i, i ≠ terminalLabel n hn → i ∈ pre ∨ i ∈ post := by
    intro i hi
    have hmem := hall i
    rw [List.mem_append] at hmem
    rcases hmem with hip | hit
    · exact Or.inl hip
    · rcases List.mem_cons.mp hit with heq | hipost
      · exact (hi heq).elim
      · exact Or.inr hipost
  have hmapPre := map_singleCycle_eq_pathUnit n v γ hpre
  have hmapPost := map_singleCycle_eq_pathUnit n v γ hpost
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    singleCycle_terminal] at hprod
  have hprodAssoc : (pre.map (pathUnit (F := F) n v)).prod *
      (mu F d (v (n / 2)) (v (n / 2)) + γ • mu F d (v 0) (v 0)) *
        (post.map (pathUnit (F := F) n v)).prod ≠ 0 := by
    rw [← hmapPre, ← hmapPost, mul_assoc]
    exact hprod
  have hpreProd : (pre.map (pathUnit (F := F) n v)).prod ≠ 0 := by
    intro hzero
    apply hprodAssoc
    rw [hzero, zero_mul, zero_mul]
  have hpostProd : (post.map (pathUnit (F := F) n v)).prod ≠ 0 := by
    intro hzero
    apply hprodAssoc
    rw [hzero, mul_zero]
  have hpreSorted := sortedLT_of_pathUnit_prod_ne_zero n v hn hv pre hpre hpreNodup hpreProd
  have hpostSorted := sortedLT_of_pathUnit_prod_ne_zero n v hn hv post hpost hpostNodup hpostProd
  have hprodSum := hprodAssoc
  rw [mul_add, add_mul] at hprodSum
  by_cases hlast : (pre.map (pathUnit (F := F) n v)).prod *
      mu F d (v (n / 2)) (v (n / 2)) *
        (post.map (pathUnit (F := F) n v)).prod ≠ 0
  · have hpostNil := eq_nil_of_terminalLast_product_ne_zero n v hn hv hpost hlast
    have hpreEarly : pre = earlyLabels n hn := by
      apply hpreSorted.eq_of_mem_iff (earlyLabels_sortedLT hn)
      intro i
      constructor
      · intro hip
        exact (mem_earlyLabels_iff hn i).2 (hpreNe i hip)
      · intro hie
        have hit := (mem_earlyLabels_iff hn i).1 hie
        rcases hprepost i hit with hip | hipost
        · exact hip
        · rw [hpostNil] at hipost
          nomatch hipost
    left
    rw [hpreEarly, hpostNil]
    rfl
  · push_neg at hlast
    have hzeroTerm : (pre.map (pathUnit (F := F) n v)).prod *
        (γ • mu F d (v 0) (v 0)) * (post.map (pathUnit (F := F) n v)).prod ≠ 0 := by
      intro hzero
      apply hprodSum
      rw [hlast, hzero, add_zero]
    by_cases hpreNil : pre = []
    · have hpostEarly : post = earlyLabels n hn := by
        apply hpostSorted.eq_of_mem_iff (earlyLabels_sortedLT hn)
        intro i
        constructor
        · intro hip
          exact (mem_earlyLabels_iff hn i).2 (hpostNe i hip)
        · intro hie
          have hit := (mem_earlyLabels_iff hn i).1 hie
          rcases hprepost i hit with hip | hipost
          · rw [hpreNil] at hip
            nomatch hip
          · exact hipost
      right
      left
      rw [hpreNil, hpostEarly]
      rfl
    · have hpreZero := eq_zero_singleton_of_terminalZero_product_ne_zero
        n v γ hn hv hpre hpreSorted hpreNil hzeroTerm
      have hpostTail : post = tailLabels n hn := by
        apply hpostSorted.eq_of_mem_iff (tailLabels_sortedLT hn)
        intro i
        constructor
        · intro hipost
          have hzpre : zeroLabel n hn ∈ pre := by
            rw [hpreZero]
            exact List.mem_cons_self
          have hzi : zeroLabel n hn ≠ i := hparts.2.2 (zeroLabel n hn) hzpre i
            (List.mem_cons_of_mem (terminalLabel n hn) hipost)
          exact (mem_tailLabels_iff hn i).2 ⟨hpostNe i hipost, Ne.symm hzi⟩
        · intro hitail
          obtain ⟨hit, hiz⟩ := (mem_tailLabels_iff hn i).1 hitail
          rcases hprepost i hit with hip | hipost
          · rw [hpreZero, List.mem_singleton] at hip
            exact (hiz hip).elim
          · exact hipost
      right
      right
      rw [hpreZero, hpostTail]
      rfl

/-- Arbitrary complete nodup words have the same three normal forms. -/
theorem eq_identity_or_full_or_lens_of_prod_ne_zero {d : ℕ}
    (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (w : List (Fin n)) (hw : w.Perm (List.finRange n))
    (hprod : (w.map (singleCycle n v γ)).prod ≠ 0) :
    w = identityLabels n hn ∨ w = fullLabels n hn ∨ w = lensLabels n hn := by
  have hterm : terminalLabel n hn ∈ w := by
    exact hw.mem_iff.mpr (List.mem_finRange (terminalLabel n hn))
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hterm
  apply eq_identity_or_full_or_lens_of_split n v γ hn hv pre post
  · exact hw.nodup_iff.mpr (List.nodup_finRange n)
  · intro i
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact hw.mem_iff.mpr hi
  · exact hprod

/-- Canonical permutation evaluation is the product of its ordered label list. -/
lemma wordEvalPm_singleCycle_eq_listProd {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (σ : Equiv.Perm (Fin n)) :
    wordEvalPm F n d σ (singleCycle n v γ) =
      (((List.ofFn σ).map (singleCycle n v γ)).prod) := by
  unfold wordEvalPm
  rw [← listProd_ofFn_eq_wordProd, List.map_ofFn]
  rfl

/-- A canonical permutation word outside the three normal forms evaluates to zero. -/
theorem wordEvalPm_singleCycle_eq_zero_of_ne {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (σ : Equiv.Perm (Fin n))
    (hid : List.ofFn σ ≠ identityLabels n hn)
    (hfull : List.ofFn σ ≠ fullLabels n hn)
    (hlens : List.ofFn σ ≠ lensLabels n hn) :
    wordEvalPm F n d σ (singleCycle n v γ) = 0 := by
  rw [wordEvalPm_singleCycle_eq_listProd]
  by_contra hprod
  have hperm : (List.ofFn σ).Perm (List.finRange n) := by
    rw [List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm σ
  rcases eq_identity_or_full_or_lens_of_prod_ne_zero n v γ hn hv (List.ofFn σ) hperm hprod with
    h | h | h
  · exact hid h
  · exact hfull h
  · exact hlens h

/-- The standard consecutive vertices are injective on every used initial segment. -/
theorem vertex_injOn {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : q < d) :
    Set.InjOn (vertex hd) (Set.Iic q) := by
  intro a ha b hb heq
  change a ≤ q at ha
  change b ≤ q at hb
  have haD : a < d := by omega
  have hbD : b < d := by omega
  have hval := congrArg Fin.val heq
  change a % d = b % d at hval
  rw [Nat.mod_eq_of_lt haD, Nat.mod_eq_of_lt hbD] at hval
  exact hval

/-- Injectivity of a shifted consecutive-vertex interval on its used labels. -/
theorem vertex_shift_injOn {d : ℕ} (hd : 0 < d) {s q : ℕ} (hq : s + q < d) :
    Set.InjOn (fun k => vertex hd (s + k)) (Set.Iic q) := by
  intro a ha b hb heq
  change a ≤ q at ha
  change b ≤ q at hb
  have hsa : s + a ≤ s + q := Nat.add_le_add_left ha s
  have hsb : s + b ≤ s + q := Nat.add_le_add_left hb s
  have hab := vertex_injOn hd hq hsa hsb heq
  exact Nat.add_left_cancel hab

/-- The standard single-cycle gadget has only its three explicit nonzero words. -/
theorem wordEvalPm_standard_singleCycle_eq_zero_of_ne {d n : ℕ}
    (hd : 0 < d) (γ : F) (hn : 2 ≤ n) (hq : n / 2 < d)
    (σ : Equiv.Perm (Fin n))
    (hid : List.ofFn σ ≠ identityLabels n hn)
    (hfull : List.ofFn σ ≠ fullLabels n hn)
    (hlens : List.ofFn σ ≠ lensLabels n hn) :
    wordEvalPm F n d σ (singleCycle n (vertex hd) γ) = 0 := by
  exact wordEvalPm_singleCycle_eq_zero_of_ne (vertex hd) γ hn (vertex_injOn hd hq) σ hid hfull hlens

/-- The rectangular part added by `portedSingleCycle`. -/
def portConnector {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (entry : Fin d) (i : Fin n) : Matrix (Fin d) (Fin d) F :=
  (if i.val = 0 then mu F d entry (v 0) else 0) +
    if i.val = n - 1 then γ • mu F d entry (v 0) else 0

lemma portedSingleCycle_eq_add_connector {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (entry : Fin d) (i : Fin n) :
    portedSingleCycle n v γ entry i = singleCycle n v γ i + portConnector n v γ entry i := by
  unfold portedSingleCycle portConnector
  rw [add_assoc]

lemma rowsWithin_zero {d : ℕ} (S : Finset (Fin d)) :
    RowsWithin S (0 : Matrix (Fin d) (Fin d) F) := by
  intro i j _hi
  rfl

lemma portConnector_rowsWithin {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (entry : Fin d) (i : Fin n) :
    RowsWithin {entry} (portConnector n v γ entry i) := by
  unfold portConnector
  apply rowsWithin_add
  · split_ifs
    · exact rowsWithin_mu _ _ _ (Finset.mem_singleton_self entry)
    · exact rowsWithin_zero _
  · split_ifs
    · apply rowsWithin_smul
      exact rowsWithin_mu _ _ _ (Finset.mem_singleton_self entry)
    · exact rowsWithin_zero _

lemma portConnector_colsWithin {d : ℕ} {n : ℕ} (hn : 2 ≤ n) (v : ℕ → Fin d) (γ : F)
    (entry : Fin d) (i : Fin n) :
    ColsWithin (cycleVertices n v) (portConnector n v γ entry i) := by
  unfold portConnector
  apply colsWithin_add
  · split_ifs
    · exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
    · exact colsWithin_zero _
  · split_ifs
    · apply colsWithin_smul
      exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
    · exact colsWithin_zero _

lemma colsWithin_mul_right {d : ℕ} {S : Finset (Fin d)}
    {X Y : Matrix (Fin d) (Fin d) F} (hY : ColsWithin S Y) :
    ColsWithin S (X * Y) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _hk
  rw [hY k j hj, mul_zero]

/-- Once a product has its columns inside a cycle, all later rectangular
connectors vanish.  The remaining ported matrices can therefore be replaced
by their unported versions. -/
theorem mul_ported_tail_eq_mul_single_tail {d : ℕ} {n : ℕ} (hn : 2 ≤ n)
    (v : ℕ → Fin d) (γ : F) (entry : Fin d)
    (hentry : entry ∉ cycleVertices n v)
    (rest : List (Fin n)) {X : Matrix (Fin d) (Fin d) F}
    (hX : ColsWithin (cycleVertices n v) X) :
    X * (rest.map (portedSingleCycle n v γ entry)).prod =
      X * (rest.map (singleCycle n v γ)).prod := by
  induction rest generalizing X with
  | nil => rfl
  | cons c rest ih =>
      have hdisjoint : Disjoint ({entry} : Finset (Fin d)) (cycleVertices n v) := by
        rw [Finset.disjoint_left]
        intro x hxentry hxcycle
        rw [Finset.mem_singleton] at hxentry
        subst x
        exact hentry hxcycle
      have hkill : X * portConnector n v γ entry c = 0 :=
        mul_eq_zero_of_colsWithin_of_rowsWithin hX
          (portConnector_rowsWithin n v γ entry c) hdisjoint
      have hXsingle : ColsWithin (cycleVertices n v) (X * singleCycle n v γ c) :=
        colsWithin_mul_right (singleCycle_colsWithin hn γ c)
      have hXconn : ColsWithin (cycleVertices n v) (X * portConnector n v γ entry c) :=
        colsWithin_mul_right (portConnector_colsWithin hn v γ entry c)
      change X * (portedSingleCycle n v γ entry c *
          (rest.map (portedSingleCycle n v γ entry)).prod) =
        X * (singleCycle n v γ c * (rest.map (singleCycle n v γ)).prod)
      calc
        X * (portedSingleCycle n v γ entry c *
            (rest.map (portedSingleCycle n v γ entry)).prod) =
          (X * singleCycle n v γ c) * (rest.map (portedSingleCycle n v γ entry)).prod +
            (X * portConnector n v γ entry c) *
              (rest.map (portedSingleCycle n v γ entry)).prod := by
                rw [portedSingleCycle_eq_add_connector, add_mul, mul_add]
                noncomm_ring
        _ = (X * singleCycle n v γ c) * (rest.map (singleCycle n v γ)).prod +
            (X * portConnector n v γ entry c) * (rest.map (singleCycle n v γ)).prod := by
              rw [ih hXsingle, ih hXconn]
        _ = (X * singleCycle n v γ c) * (rest.map (singleCycle n v γ)).prod := by
              rw [hkill, zero_mul, add_zero]
        _ = X * (singleCycle n v γ c * (rest.map (singleCycle n v γ)).prod) := by
              rw [mul_assoc]

/-- A nonzero product entering a ported cycle from the left is already
nonzero after all rectangular connectors are removed (for the nondegenerate
single-cycle length `n >= 3`). -/
theorem singleCycle_cons_prod_ne_zero_of_left_mu_ported {d : ℕ} {n : ℕ}
    (hn : 3 ≤ n) (v : ℕ → Fin d) (γ : F) (entry a : Fin d)
    (hv : Set.InjOn v (Set.Iic (n / 2))) (hentry : entry ∉ cycleVertices n v)
    (c : Fin n) (rest : List (Fin n))
    (hprod : mu F d a entry *
      ((c :: rest).map (portedSingleCycle n v γ entry)).prod ≠ 0) :
    (singleCycle n v γ c * (rest.map (singleCycle n v γ)).prod) ≠ 0 := by
  have hdisjoint : Disjoint ({entry} : Finset (Fin d)) (cycleVertices n v) := by
    rw [Finset.disjoint_left]
    intro x hxentry hxcycle
    rw [Finset.mem_singleton] at hxentry
    subst x
    exact hentry hxcycle
  have hbaseKill : mu F d a entry * singleCycle n v γ c = 0 :=
    mul_eq_zero_of_colsWithin_of_rowsWithin
      (colsWithin_mu _ _ _ (Finset.mem_singleton_self entry))
      (singleCycle_rowsWithin (by omega) γ c) hdisjoint.symm
  have hXsingle : ColsWithin (cycleVertices n v) (mu F d a entry * singleCycle n v γ c) :=
    colsWithin_mul_right (singleCycle_colsWithin (by omega) γ c)
  have hXconn : ColsWithin (cycleVertices n v)
      (mu F d a entry * portConnector n v γ entry c) :=
    colsWithin_mul_right (portConnector_colsWithin (by omega) v γ entry c)
  have hsplit : mu F d a entry * ((c :: rest).map
        (portedSingleCycle n v γ entry)).prod =
      (mu F d a entry * singleCycle n v γ c) * (rest.map (singleCycle n v γ)).prod +
        (mu F d a entry * portConnector n v γ entry c) *
          (rest.map (singleCycle n v γ)).prod := by
    change mu F d a entry * (portedSingleCycle n v γ entry c *
      (rest.map (portedSingleCycle n v γ entry)).prod) = _
    calc
      mu F d a entry * (portedSingleCycle n v γ entry c *
          (rest.map (portedSingleCycle n v γ entry)).prod) =
        (mu F d a entry * singleCycle n v γ c) *
            (rest.map (portedSingleCycle n v γ entry)).prod +
          (mu F d a entry * portConnector n v γ entry c) *
            (rest.map (portedSingleCycle n v γ entry)).prod := by
              rw [portedSingleCycle_eq_add_connector, add_mul, mul_add]
              noncomm_ring
      _ = (mu F d a entry * singleCycle n v γ c) *
            (rest.map (singleCycle n v γ)).prod +
          (mu F d a entry * portConnector n v γ entry c) *
            (rest.map (singleCycle n v γ)).prod := by
              rw [mul_ported_tail_eq_mul_single_tail (by omega) v γ entry hentry rest hXsingle,
                mul_ported_tail_eq_mul_single_tail (by omega) v γ entry hentry rest hXconn]
  rw [hsplit, hbaseKill, zero_mul, zero_add] at hprod
  have hq0 : 0 ≠ n / 2 := by omega
  have hv0 : v 0 ≠ v (n / 2) := by
    intro heq
    have hindex := hv (Nat.zero_le _) (Nat.le_refl _) heq
    exact hq0 hindex
  by_cases hc0 : c.val = 0
  · have hc : c = zeroLabel n (by omega) := Fin.ext hc0
    rw [hc] at hprod ⊢
    have hconn : portConnector n v γ entry (zeroLabel n (by omega)) =
        mu F d entry (v 0) := by
      unfold portConnector
      have hzval : (zeroLabel n (by omega)).val = 0 := rfl
      have hzne : (zeroLabel n (by omega)).val ≠ n - 1 := by
        change 0 ≠ n - 1
        exact (by omega)
      rw [if_pos hzval, if_neg hzne, add_zero]
    rw [hconn, Zpd.PaperM2.mu_mul, if_pos rfl] at hprod
    have hR0 : mu F d (v 0) (v 0) * (rest.map (singleCycle n v γ)).prod ≠ 0 := by
      intro hzero
      apply hprod
      calc
        mu F d a (v 0) * (rest.map (singleCycle n v γ)).prod =
          (mu F d a (v 0) * mu F d (v 0) (v 0)) *
            (rest.map (singleCycle n v γ)).prod := by
              rw [Zpd.PaperM2.mu_mul, if_pos rfl]
        _ = mu F d a (v 0) * (mu F d (v 0) (v 0) *
            (rest.map (singleCycle n v γ)).prod) := by rw [mul_assoc]
        _ = 0 := by rw [hzero, mul_zero]
    rw [singleCycle_zero v γ hn]
    exact hR0
  · by_cases hcT : c.val = n - 1
    · have hc : c = terminalLabel n (by omega) := Fin.ext hcT
      rw [hc] at hprod ⊢
      have hconn : portConnector n v γ entry (terminalLabel n (by omega)) =
          γ • mu F d entry (v 0) := by
        unfold portConnector
        have htval : (terminalLabel n (by omega)).val = n - 1 := rfl
        have htne : (terminalLabel n (by omega)).val ≠ 0 := by
          change n - 1 ≠ 0
          exact (by omega)
        rw [if_neg htne, if_pos htval, zero_add]
      rw [hconn, mul_smul_comm, Zpd.PaperM2.mu_mul, if_pos rfl, smul_mul_assoc] at hprod
      have hleft : mu F d a (v 0) * (rest.map (singleCycle n v γ)).prod ≠ 0 := by
        intro hzero
        apply hprod
        rw [hzero, smul_zero]
      have hγ : γ ≠ 0 := by
        intro hzero
        apply hprod
        rw [hzero, zero_smul]
      have hR0 : mu F d (v 0) (v 0) * (rest.map (singleCycle n v γ)).prod ≠ 0 := by
        intro hzero
        apply hleft
        calc
          mu F d a (v 0) * (rest.map (singleCycle n v γ)).prod =
            (mu F d a (v 0) * mu F d (v 0) (v 0)) *
              (rest.map (singleCycle n v γ)).prod := by
                rw [Zpd.PaperM2.mu_mul, if_pos rfl]
          _ = mu F d a (v 0) * (mu F d (v 0) (v 0) *
              (rest.map (singleCycle n v γ)).prod) := by rw [mul_assoc]
          _ = 0 := by rw [hzero, mul_zero]
      have hγR : (γ • mu F d (v 0) (v 0)) *
          (rest.map (singleCycle n v γ)).prod ≠ 0 := by
        rw [smul_mul_assoc]
        exact smul_ne_zero hγ hR0
      intro hzero
      apply hγR
      calc
        (γ • mu F d (v 0) (v 0)) * (rest.map (singleCycle n v γ)).prod =
          (mu F d (v 0) (v 0) * singleCycle n v γ (terminalLabel n (by omega))) *
            (rest.map (singleCycle n v γ)).prod := by
              rw [singleCycle_terminal, mul_add, Zpd.PaperM2.mu_mul, if_neg hv0,
                zero_add, mul_smul_comm, Zpd.PaperM2.mu_mul, if_pos rfl]
        _ = mu F d (v 0) (v 0) *
            (singleCycle n v γ (terminalLabel n (by omega)) *
              (rest.map (singleCycle n v γ)).prod) := by rw [mul_assoc]
        _ = 0 := by rw [hzero, mul_zero]
    · exfalso
      apply hprod
      have hconn : portConnector n v γ entry c = 0 := by
        unfold portConnector
        rw [if_neg hc0, if_neg hcT, add_zero]
      rw [hconn, mul_zero, zero_mul]

/-- Complete ordered-word classification for the nondegenerate ported block. -/
theorem eq_identity_or_full_or_lens_of_left_mu_ported {d : ℕ} {n : ℕ}
    (hn : 3 ≤ n) (v : ℕ → Fin d) (γ : F) (entry a : Fin d)
    (hv : Set.InjOn v (Set.Iic (n / 2))) (hentry : entry ∉ cycleVertices n v)
    (w : List (Fin n)) (hw : w.Perm (List.finRange n))
    (hprod : mu F d a entry * (w.map (portedSingleCycle n v γ entry)).prod ≠ 0) :
    w = identityLabels n (by omega) ∨ w = fullLabels n (by omega) ∨
      w = lensLabels n (by omega) := by
  cases w with
  | nil =>
      have hlen := hw.length_eq
      simp only [List.length_nil, List.length_finRange] at hlen
      exact (by omega)
  | cons c rest =>
      have hsingle := singleCycle_cons_prod_ne_zero_of_left_mu_ported
        hn v γ entry a hv hentry c rest hprod
      exact eq_identity_or_full_or_lens_of_prod_ne_zero
        n v γ (by omega) hv (c :: rest) hw hsingle

lemma lensLabels_two (hn : 2 ≤ 2) : lensLabels 2 hn = identityLabels 2 hn := by
  rfl

lemma lensLabels_eq_identity_of_eq_two {n : ℕ} (hn : 2 ≤ n) (h : n = 2) :
    lensLabels n hn = identityLabels n hn := by
  subst n
  exact lensLabels_two _

/-- An ordered old/new split of a complete sum word restricts to complete
words on the two summands. -/
lemma perm_of_ordered_split_sum {n₁ n₂ : ℕ} {P : List (Fin n₁)} {N : List (Fin n₂)}
    {w : List (Fin n₁ ⊕ Fin n₂)}
    (hsplit : w = P.map Sum.inl ++ N.map Sum.inr)
    (hw : w.Perm (List.ofFn (finSumFinEquiv.symm : Fin (n₁ + n₂) → Fin n₁ ⊕ Fin n₂))) :
    P.Perm (List.finRange n₁) ∧ N.Perm (List.finRange n₂) := by
  have hwnodup : w.Nodup := hw.nodup_iff.mpr
    (List.nodup_ofFn_ofInjective finSumFinEquiv.symm.injective)
  have hcomplete : ∀ z : Fin n₁ ⊕ Fin n₂, z ∈ w := by
    intro z
    apply hw.mem_iff.mpr
    exact List.mem_ofFn.mpr ⟨finSumFinEquiv z, finSumFinEquiv.symm_apply_apply z⟩
  rw [hsplit] at hwnodup hcomplete
  have hparts := List.nodup_append.mp hwnodup
  have hPnodup : P.Nodup := List.Nodup.of_map Sum.inl hparts.1
  have hNnodup : N.Nodup := List.Nodup.of_map Sum.inr hparts.2.1
  constructor
  · apply (List.perm_ext_iff_of_nodup hPnodup (List.nodup_finRange n₁)).mpr
    intro i
    constructor
    · intro _hi
      exact List.mem_finRange i
    · intro _hi
      have hz := hcomplete (Sum.inl i)
      rw [List.mem_append] at hz
      rcases hz with hp | hn
      · obtain ⟨j, hj, hji⟩ := List.mem_map.mp hp
        have hji' : j = i := Sum.inl.inj hji
        rw [← hji']
        exact hj
      · obtain ⟨j, _hj, hji⟩ := List.mem_map.mp hn
        cases hji
  · apply (List.perm_ext_iff_of_nodup hNnodup (List.nodup_finRange n₂)).mpr
    intro i
    constructor
    · intro _hi
      exact List.mem_finRange i
    · intro _hi
      have hz := hcomplete (Sum.inr i)
      rw [List.mem_append] at hz
      rcases hz with hp | hn
      · obtain ⟨j, _hj, hji⟩ := List.mem_map.mp hp
        cases hji
      · obtain ⟨j, hj, hji⟩ := List.mem_map.mp hn
        have hji' : j = i := Sum.inr.inj hji
        rw [← hji']
        exact hj

/-- **Blockwise ordered two-cycle classification.**  Once the P137 ordering
theorem has split a product into two complete local words, each word is one of
identity, full cycle, or lens. -/
theorem local_words_of_twoCycle_product {d n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F) (entry : Fin d)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry_eq : entry = v₁ (n₁ / 2))
    (hentry : entry ∉ cycleVertices n₂ v₂)
    (P : List (Fin n₁)) (N : List (Fin n₂))
    (hPperm : P.Perm (List.finRange n₁)) (hNperm : N.Perm (List.finRange n₂))
    (hprod : (P.map (singleCycle n₁ v₁ γ₁)).prod *
      (N.map (portedSingleCycle n₂ v₂ γ₂ entry)).prod ≠ 0) :
    (P = identityLabels n₁ hn₁ ∨ P = fullLabels n₁ hn₁ ∨ P = lensLabels n₁ hn₁) ∧
      (N = identityLabels n₂ (by omega) ∨ N = fullLabels n₂ (by omega) ∨
        N = lensLabels n₂ (by omega)) := by
  have hPprod : (P.map (singleCycle n₁ v₁ γ₁)).prod ≠ 0 := by
    intro hzero
    apply hprod
    rw [hzero, zero_mul]
  have hPclass := eq_identity_or_full_or_lens_of_prod_ne_zero
    n₁ v₁ γ₁ hn₁ hv₁ P hPperm hPprod
  have hq0 : 0 ≠ n₁ / 2 := by omega
  have hv10 : v₁ 0 ≠ v₁ (n₁ / 2) := by
    intro heq
    have hindex := hv₁ (Nat.zero_le _) (Nat.le_refl _) heq
    exact hq0 hindex
  have hN_of_left : mu F d (v₁ 0) entry *
      (N.map (portedSingleCycle n₂ v₂ γ₂ entry)).prod ≠ 0 →
      N = identityLabels n₂ (by omega) ∨ N = fullLabels n₂ (by omega) ∨
        N = lensLabels n₂ (by omega) := by
    intro hleft
    exact eq_identity_or_full_or_lens_of_left_mu_ported
      hn₂ v₂ γ₂ entry (v₁ 0) hv₂ hentry N hNperm hleft
  refine ⟨hPclass, ?_⟩
  rcases hPclass with hP | hP | hP
  · apply hN_of_left
    intro hzero
    apply hprod
    rw [hP, identityLabels_eval v₁ γ₁ hn₁ hv10, ← hentry_eq, hzero]
  · apply hN_of_left
    intro hzero
    apply hprod
    rw [hP, fullLabels_eval v₁ γ₁ hn₁ hv10, smul_mul_assoc, ← hentry_eq, hzero, smul_zero]
  · by_cases hn : n₁ = 2
    · have hlid : lensLabels n₁ hn₁ = identityLabels n₁ hn₁ :=
        lensLabels_eq_identity_of_eq_two hn₁ hn
      apply hN_of_left
      intro hzero
      apply hprod
      rw [hP, hlid, identityLabels_eval v₁ γ₁ hn₁ hv10, ← hentry_eq, hzero]
    · apply hN_of_left
      intro hzero
      apply hprod
      rw [hP, lensLabels_eval v₁ γ₁ (by omega) hv10, smul_mul_assoc, ← hentry_eq, hzero, smul_zero]

/-- Direct mixed-word form of the two-cycle local classification. -/
theorem exists_local_words_of_ordered_twoCycle_product {d n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F) (entry : Fin d)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry_eq : entry = v₁ (n₁ / 2))
    (hentry : entry ∉ cycleVertices n₂ v₂)
    (hdisjoint : Disjoint (cycleVertices n₁ v₁) (cycleVertices n₂ v₂))
    {w : List (Fin n₁ ⊕ Fin n₂)}
    (hw : w.Perm (List.ofFn (finSumFinEquiv.symm : Fin (n₁ + n₂) → Fin n₁ ⊕ Fin n₂)))
    (hprod : LongJoin.blockProd (singleCycle n₁ v₁ γ₁)
      (portedSingleCycle n₂ v₂ γ₂ entry) w ≠ 0) :
    ∃ (P : List (Fin n₁)) (N : List (Fin n₂)),
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      (P = identityLabels n₁ hn₁ ∨ P = fullLabels n₁ hn₁ ∨ P = lensLabels n₁ hn₁) ∧
      (N = identityLabels n₂ (by omega) ∨ N = fullLabels n₂ (by omega) ∨
        N = lensLabels n₂ (by omega)) := by
  rw [hentry_eq] at hprod
  obtain ⟨P, N, hsplit, hproduct⟩ := exists_ordered_twoCycle_product
    hn₁ (by omega) γ₁ γ₂ hdisjoint hprod
  obtain ⟨hPperm, hNperm⟩ := perm_of_ordered_split_sum hsplit hw
  have hlocal : (P.map (singleCycle n₁ v₁ γ₁)).prod *
      (N.map (portedSingleCycle n₂ v₂ γ₂ entry)).prod ≠ 0 := by
    rw [hentry_eq, ← hproduct]
    exact hprod
  obtain ⟨hPclass, hNclass⟩ := local_words_of_twoCycle_product
    hn₁ hn₂ v₁ v₂ γ₁ γ₂ entry hv₁ hv₂ hentry_eq hentry P N hPperm hNperm hlocal
  exact ⟨P, N, hsplit, hPclass, hNclass⟩

/-- **Source-range standard two-cycle classification.**  Every nonzero
permutation evaluation of the explicit consecutive-vertex tuple splits into
identity/full/lens words on both cycles.  The second length is at least three;
the known degenerate `(2,2)` port is deliberately excluded. -/
theorem exists_local_words_standardTwoCycle_wordEvalPm {n₁ n₂ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂) (γ₁ γ₂ : F)
    (hm : n₁ + n₂ < 2 * d - 3) (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (hprod : wordEvalPm F (n₁ + n₂) d σ
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂)
        (show 0 < d by omega) γ₁ γ₂) ≠ 0) :
    ∃ (P : List (Fin n₁)) (N : List (Fin n₂)),
      (List.ofFn fun i => finSumFinEquiv.symm (σ i)) =
        P.map Sum.inl ++ N.map Sum.inr ∧
      (P = identityLabels n₁ hn₁ ∨ P = fullLabels n₁ hn₁ ∨ P = lensLabels n₁ hn₁) ∧
      (N = identityLabels n₂ (by omega) ∨ N = fullLabels n₂ (by omega) ∨
        N = lensLabels n₂ (by omega)) := by
  have hd : 0 < d := by omega
  have hterminal : n₁ / 2 + 1 + n₂ / 2 < d := twoCycle_terminal_lt_of_sourceRange hm
  have hq₁ : n₁ / 2 < d := by omega
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := vertex_injOn hd hq₁
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    have hshift : n₁ / 2 + 1 + n₂ / 2 = (n₁ / 2 + 1) + n₂ / 2 := by omega
    rw [← hshift]
    exact hterminal
  have hdisjoint := standard_cycleVertices_disjoint (n₁ := n₁) (n₂ := n₂) hd hm
  have hentry : vertex hd (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) := by
    intro hmem
    have hfirst : vertex hd (n₁ / 2) ∈ cycleVertices n₁ (vertex hd) :=
      mem_cycleVertices (Nat.le_refl _)
    exact (Finset.disjoint_left.mp hdisjoint hfirst) hmem
  rw [standardTwoCycleTuple, wordEvalPm_twoBlockTuple] at hprod
  exact exists_local_words_of_ordered_twoCycle_product hn₁ hn₂
    (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₁ γ₂
    (vertex hd (n₁ / 2)) hv₁ hv₂ rfl hentry hdisjoint
    (Equiv.Perm.ofFn_comp_perm σ finSumFinEquiv.symm) hprod

end

end Zpd.PaperM2.TwoCycleJoin
