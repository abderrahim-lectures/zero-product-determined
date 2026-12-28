import Research.Zpd.PaperNullstellensatzM2LongJoin

/-!
# Ordered composition of two single-cycle matrix gadgets

The naive concatenation of two cycle gadgets permits shared-boundary words.
This module uses disjoint vertex intervals and rectangular entry connectors
instead.  Every modified matrix of the second block annihilates every matrix
of the first block on the right.  Consequently every nonzero mixed product
is an old prefix followed by a new suffix; no shared-boundary word survives.

The local classification of the resulting ordered products is deliberately
not assumed here.  The final theorem is a general support/order reduction,
with the local single-cycle word theorem as the exact remaining input.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-! ## Finite-set support and annihilation -/

/-- Every nonzero entry of `X` has its row index in `S`. -/
def RowsWithin {d : ℕ} (S : Finset (Fin d)) (X : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ i j, i ∉ S → X i j = 0

/-- Every nonzero entry of `X` has its column index in `S`. -/
def ColsWithin {d : ℕ} (S : Finset (Fin d)) (X : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ i j, j ∉ S → X i j = 0

lemma rowsWithin_mu {d : ℕ} (S : Finset (Fin d)) (a b : Fin d)
    (ha : a ∈ S) : RowsWithin S (mu F d a b) := by
  intro i j hi
  rw [mu_apply]
  split_ifs with h
  · exact (hi (h.1 ▸ ha)).elim
  · rfl

lemma colsWithin_mu {d : ℕ} (S : Finset (Fin d)) (a b : Fin d)
    (hb : b ∈ S) : ColsWithin S (mu F d a b) := by
  intro i j hj
  rw [mu_apply]
  split_ifs with h
  · exact (hj (h.2 ▸ hb)).elim
  · rfl

lemma rowsWithin_add {d : ℕ} {S : Finset (Fin d)}
    {X Y : Matrix (Fin d) (Fin d) F}
    (hX : RowsWithin S X) (hY : RowsWithin S Y) : RowsWithin S (X + Y) := by
  intro i j hi
  rw [Matrix.add_apply, hX i j hi, hY i j hi, add_zero]

lemma colsWithin_add {d : ℕ} {S : Finset (Fin d)}
    {X Y : Matrix (Fin d) (Fin d) F}
    (hX : ColsWithin S X) (hY : ColsWithin S Y) : ColsWithin S (X + Y) := by
  intro i j hj
  rw [Matrix.add_apply, hX i j hj, hY i j hj, add_zero]

lemma rowsWithin_smul {d : ℕ} {S : Finset (Fin d)}
    {X : Matrix (Fin d) (Fin d) F} (c : F)
    (hX : RowsWithin S X) : RowsWithin S (c • X) := by
  intro i j hi
  rw [Matrix.smul_apply, hX i j hi, smul_zero]

lemma colsWithin_smul {d : ℕ} {S : Finset (Fin d)}
    {X : Matrix (Fin d) (Fin d) F} (c : F)
    (hX : ColsWithin S X) : ColsWithin S (c • X) := by
  intro i j hj
  rw [Matrix.smul_apply, hX i j hj, smul_zero]

/-- A matrix with columns in `T` kills one with rows in a disjoint `S`. -/
theorem mul_eq_zero_of_colsWithin_of_rowsWithin {d : ℕ}
    {S T : Finset (Fin d)} {X Y : Matrix (Fin d) (Fin d) F}
    (hY : ColsWithin T Y) (hX : RowsWithin S X)
    (hdisjoint : Disjoint S T) : Y * X = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _hk
  by_cases hkS : k ∈ S
  · have hkT : k ∉ T := by
      intro hkT
      exact Finset.disjoint_left.mp hdisjoint hkS hkT
    rw [hY i k hkT, zero_mul]
  · rw [hX k j hkS, mul_zero]

/-! ## Ordered decomposition of arbitrary labelled products -/

/-- Pairwise right-annihilation forces every nonzero old/new product to be an
old prefix followed by a new suffix.  Unlike a singleton-support criterion,
this hypothesis directly permits rectangular connectors with several columns. -/
theorem exists_old_prefix_new_suffix_of_pairwise_mul_eq_zero
    {α β : Type*} {d : ℕ}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hkill : ∀ a c, y c * x a = 0)
    {w : List (α ⊕ β)}
    (hprod : LongJoin.blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      LongJoin.blockProd x y w = (P.map x).prod * (N.map y).prod := by
  induction w with
  | nil =>
      refine ⟨[], [], rfl, ?_⟩
      change (1 : Matrix (Fin d) (Fin d) F) = 1 * 1
      rw [mul_one]
  | cons z zs ih =>
      have htail : LongJoin.blockProd x y zs ≠ 0 := by
        intro hz
        apply hprod
        change LongJoin.blockMatrix x y z * LongJoin.blockProd x y zs = 0
        rw [hz, mul_zero]
      obtain ⟨P, N, hsplit, hproduct⟩ := ih htail
      cases z with
      | inl a =>
          refine ⟨a :: P, N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change x a * LongJoin.blockProd x y zs =
              ((a :: P).map x).prod * (N.map y).prod
            rw [hproduct]
            change x a * ((P.map x).prod * (N.map y).prod) =
              (x a * (P.map x).prod) * (N.map y).prod
            rw [mul_assoc]
      | inr c =>
          have hP : P = [] := by
            cases P with
            | nil => rfl
            | cons a P =>
                exfalso
                apply hprod
                change y c * LongJoin.blockProd x y zs = 0
                rw [hproduct]
                change y c * ((x a * (P.map x).prod) * (N.map y).prod) = 0
                have hzero : y c * x a = 0 := hkill a c
                rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul]
          subst P
          refine ⟨[], c :: N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change y c * LongJoin.blockProd x y zs =
              ([].map x).prod * ((c :: N).map y).prod
            rw [hproduct]
            change y c * ((1 : Matrix (Fin d) (Fin d) F) * (N.map y).prod) =
              (1 : Matrix (Fin d) (Fin d) F) * (y c * (N.map y).prod)
            rw [one_mul, one_mul]

/-! ## Permutation words on a combined finite tuple -/

/-- List products of `Fin`-indexed tuples agree with canonical `wordProd`. -/
lemma listProd_ofFn_eq_wordProd {M : Type*} [Monoid M] (m : ℕ) (x : Fin m → M) :
    (List.ofFn x).prod = wordProd m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ]
      simp only [List.prod_cons]
      rw [wordProd_succ]
      congr 1
      exact ih (fun i => x i.succ)

/-- The tuple on `Fin (n₁+n₂)` obtained by adjoining an old and a new family. -/
def twoBlockTuple {n₁ n₂ d : ℕ}
    (x : Fin n₁ → Matrix (Fin d) (Fin d) F)
    (y : Fin n₂ → Matrix (Fin d) (Fin d) F) :
    Fin (n₁ + n₂) → Matrix (Fin d) (Fin d) F :=
  fun i => LongJoin.blockMatrix x y (finSumFinEquiv.symm i)

/-- Canonical permutation evaluation is the labelled product of the word
obtained by pulling its labels back to the disjoint sum. -/
theorem wordEvalPm_twoBlockTuple {n₁ n₂ d : ℕ}
    (x : Fin n₁ → Matrix (Fin d) (Fin d) F)
    (y : Fin n₂ → Matrix (Fin d) (Fin d) F)
    (σ : Equiv.Perm (Fin (n₁ + n₂))) :
    wordEvalPm F (n₁ + n₂) d σ (twoBlockTuple x y) =
      LongJoin.blockProd x y (List.ofFn fun i => finSumFinEquiv.symm (σ i)) := by
  unfold wordEvalPm LongJoin.blockProd twoBlockTuple
  rw [← listProd_ofFn_eq_wordProd]
  congr 1
  simp [Function.comp_def]

/-! ## Explicit single-cycle matrices on arbitrary vertex paths -/

/-- The vertices used by an `n`-cycle gadget on the path `v`. -/
def cycleVertices {d : ℕ} (n : ℕ) (v : ℕ → Fin d) : Finset (Fin d) :=
  (Finset.range (n / 2 + 1)).image v

lemma mem_cycleVertices {d : ℕ} {n k : ℕ} {v : ℕ → Fin d}
    (hk : k ≤ n / 2) : v k ∈ cycleVertices n v := by
  apply Finset.mem_image.mpr
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

/-- The special staircase index used at the penultimate variable. -/
def stairIndex (n i : ℕ) : ℕ :=
  if i + 2 < n then i else 2 * (n / 2) - 1

/-- A staircase matrix unit `B_j` on the vertex path `v`. -/
def stairMatrix {d : ℕ} (v : ℕ → Fin d) (j : ℕ) : Matrix (Fin d) (Fin d) F :=
  if j % 2 = 0 then mu F d (v (j / 2)) (v (j / 2))
  else mu F d (v (j / 2)) (v (j / 2 + 1))

/-- The P135 single-cycle gadget.  The penultimate even-length diagonal is
skipped; the last matrix carries the terminal diagonal and the weighted loop. -/
def singleCycle {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F) (i : Fin n) :
    Matrix (Fin d) (Fin d) F :=
  if i.val + 1 < n then stairMatrix v (stairIndex n i.val)
  else mu F d (v (n / 2)) (v (n / 2)) + γ • mu F d (v 0) (v 0)

lemma stairIndex_lt_two_mul {n i : ℕ} (hn : 2 ≤ n) (hi : i + 1 < n) :
    stairIndex n i < 2 * (n / 2) := by
  unfold stairIndex
  split_ifs with h
  · have harith : i < 2 * (n / 2) := by omega
    exact harith
  · have harith : 2 * (n / 2) - 1 < 2 * (n / 2) := by omega
    exact harith

lemma stairIndex_div_two_le {n i : ℕ} (hn : 2 ≤ n) (hi : i + 1 < n) :
    stairIndex n i / 2 ≤ n / 2 := by
  have hlt : stairIndex n i < 2 * (n / 2) := stairIndex_lt_two_mul hn hi
  have harith : stairIndex n i / 2 ≤ n / 2 := by omega
  exact harith

lemma stairIndex_div_two_add_one_le {n i : ℕ} (hn : 2 ≤ n) (hi : i + 1 < n) :
    stairIndex n i / 2 + 1 ≤ n / 2 := by
  have hlt : stairIndex n i < 2 * (n / 2) := stairIndex_lt_two_mul hn hi
  have harith : stairIndex n i / 2 + 1 ≤ n / 2 := by omega
  exact harith

lemma stairMatrix_rowsWithin {d : ℕ} {n i : ℕ} {v : ℕ → Fin d}
    (hn : 2 ≤ n) (hi : i + 1 < n) :
    RowsWithin (cycleVertices n v) (stairMatrix (F := F) v (stairIndex n i)) := by
  unfold stairMatrix
  split_ifs with h
  · exact rowsWithin_mu _ _ _ (mem_cycleVertices (stairIndex_div_two_le hn hi))
  · exact rowsWithin_mu _ _ _ (mem_cycleVertices (stairIndex_div_two_le hn hi))

lemma stairMatrix_colsWithin {d : ℕ} {n i : ℕ} {v : ℕ → Fin d}
    (hn : 2 ≤ n) (hi : i + 1 < n) :
    ColsWithin (cycleVertices n v) (stairMatrix (F := F) v (stairIndex n i)) := by
  unfold stairMatrix
  split_ifs with h
  · exact colsWithin_mu _ _ _ (mem_cycleVertices (stairIndex_div_two_le hn hi))
  · exact colsWithin_mu _ _ _ (mem_cycleVertices (stairIndex_div_two_add_one_le hn hi))

lemma singleCycle_rowsWithin {d : ℕ} {n : ℕ} {v : ℕ → Fin d}
    (hn : 2 ≤ n) (γ : F) (i : Fin n) :
    RowsWithin (cycleVertices n v) (singleCycle n v γ i) := by
  unfold singleCycle
  split_ifs with hi
  · exact stairMatrix_rowsWithin hn hi
  · apply rowsWithin_add
    · exact rowsWithin_mu _ _ _ (mem_cycleVertices (Nat.le_refl _))
    · apply rowsWithin_smul
      exact rowsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))

lemma singleCycle_colsWithin {d : ℕ} {n : ℕ} {v : ℕ → Fin d}
    (hn : 2 ≤ n) (γ : F) (i : Fin n) :
    ColsWithin (cycleVertices n v) (singleCycle n v γ i) := by
  unfold singleCycle
  split_ifs with hi
  · exact stairMatrix_colsWithin hn hi
  · apply colsWithin_add
    · exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.le_refl _))
    · apply colsWithin_smul
      exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))

/-- The second-block matrices acquire rectangular entry connectors.  The
initial connector is unweighted; the final one replaces the `γ`-weighted
initial loop and therefore carries the same scalar. -/
def portedSingleCycle {d : ℕ} (n : ℕ) (v : ℕ → Fin d) (γ : F)
    (entry : Fin d) (i : Fin n) : Matrix (Fin d) (Fin d) F :=
  singleCycle n v γ i +
    (if i.val = 0 then mu F d entry (v 0) else 0) +
    (if i.val = n - 1 then γ • mu F d entry (v 0) else 0)

lemma colsWithin_zero {d : ℕ} (S : Finset (Fin d)) :
    ColsWithin S (0 : Matrix (Fin d) (Fin d) F) := by
  intro i j _hj
  rfl

lemma portedSingleCycle_colsWithin {d : ℕ} {n : ℕ} {v : ℕ → Fin d}
    (hn : 2 ≤ n) (γ : F) (entry : Fin d) (i : Fin n) :
    ColsWithin (cycleVertices n v) (portedSingleCycle n v γ entry i) := by
  unfold portedSingleCycle
  apply colsWithin_add
  · apply colsWithin_add
    · exact singleCycle_colsWithin hn γ i
    · split_ifs
      · exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
      · exact colsWithin_zero _
  · split_ifs
    · apply colsWithin_smul
      exact colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
    · exact colsWithin_zero _

/-- Disjoint vertex intervals make every ported second-block matrix kill every
first-block matrix on the right. -/
theorem portedSingleCycle_mul_singleCycle_eq_zero {d : ℕ}
    {n₁ n₂ : ℕ} {v₁ v₂ : ℕ → Fin d} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (γ₁ γ₂ : F) (i : Fin n₁) (j : Fin n₂)
    (hdisjoint : Disjoint (cycleVertices n₁ v₁) (cycleVertices n₂ v₂)) :
    portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)) j * singleCycle n₁ v₁ γ₁ i = 0 := by
  exact mul_eq_zero_of_colsWithin_of_rowsWithin
    (portedSingleCycle_colsWithin hn₂ γ₂ (v₁ (n₁ / 2)) j)
    (singleCycle_rowsWithin hn₁ γ₁ i) hdisjoint

/-- **Two-block ordered-product reduction.**  In the disjoint-interval
rectangular-connector construction, every nonzero labelled product splits as
a complete first-block prefix followed by a complete second-block suffix. -/
theorem exists_ordered_twoCycle_product {d : ℕ}
    {n₁ n₂ : ℕ} {v₁ v₂ : ℕ → Fin d} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (γ₁ γ₂ : F)
    (hdisjoint : Disjoint (cycleVertices n₁ v₁) (cycleVertices n₂ v₂))
    {w : List (Fin n₁ ⊕ Fin n₂)}
    (hprod : LongJoin.blockProd (singleCycle n₁ v₁ γ₁)
      (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2))) w ≠ 0) :
    ∃ P : List (Fin n₁), ∃ N : List (Fin n₂),
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      LongJoin.blockProd (singleCycle n₁ v₁ γ₁)
        (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2))) w =
          (P.map (singleCycle n₁ v₁ γ₁)).prod *
            (N.map (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))).prod := by
  exact exists_old_prefix_new_suffix_of_pairwise_mul_eq_zero
    (fun i j => portedSingleCycle_mul_singleCycle_eq_zero hn₁ hn₂ γ₁ γ₂ i j hdisjoint)
    hprod

/-- **Permutation-word form of the two-block reduction.**  A nonzero canonical
matrix evaluation has no interleaved or shared-boundary word: its pulled-back
labels split into the two blocks in their increasing order. -/
theorem exists_ordered_twoCycle_wordEvalPm {d : ℕ}
    {n₁ n₂ : ℕ} {v₁ v₂ : ℕ → Fin d} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (γ₁ γ₂ : F)
    (hdisjoint : Disjoint (cycleVertices n₁ v₁) (cycleVertices n₂ v₂))
    (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (hprod : wordEvalPm F (n₁ + n₂) d σ
      (twoBlockTuple (singleCycle n₁ v₁ γ₁)
        (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) ≠ 0) :
    ∃ P : List (Fin n₁), ∃ N : List (Fin n₂),
      (List.ofFn fun i => finSumFinEquiv.symm (σ i)) =
        P.map Sum.inl ++ N.map Sum.inr ∧
      wordEvalPm F (n₁ + n₂) d σ
        (twoBlockTuple (singleCycle n₁ v₁ γ₁)
          (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) =
        (P.map (singleCycle n₁ v₁ γ₁)).prod *
          (N.map (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))).prod := by
  rw [wordEvalPm_twoBlockTuple] at hprod ⊢
  exact exists_ordered_twoCycle_product hn₁ hn₂ γ₁ γ₂ hdisjoint hprod

/-- The final vertex of two disjoint single-cycle intervals fits in every
source-range matrix dimension.  This is the two-block case; three disjoint
intervals would need one further vertex and are not asserted here. -/
theorem twoCycle_terminal_lt_of_sourceRange {n₁ n₂ d : ℕ}
    (hm : n₁ + n₂ < 2 * d - 3) : n₁ / 2 + 1 + n₂ / 2 < d := by
  have harith : n₁ / 2 + 1 + n₂ / 2 < d := by omega
  exact harith

/-- A natural vertex, defined for every index but equal to `k` exactly when
`k < d`.  The modulo merely provides a total function outside the used range. -/
def vertex {d : ℕ} (hd : 0 < d) (k : ℕ) : Fin d :=
  ⟨k % d, Nat.mod_lt _ hd⟩

/-- The explicit two-block tuple on consecutive disjoint vertex intervals. -/
def standardTwoCycleTuple {n₁ n₂ d : ℕ} (hd : 0 < d) (γ₁ γ₂ : F) :
    Fin (n₁ + n₂) → Matrix (Fin d) (Fin d) F :=
  twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
    (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
      (vertex hd (n₁ / 2)))

/-- The two explicit vertex intervals are disjoint in the source range. -/
theorem standard_cycleVertices_disjoint {n₁ n₂ d : ℕ}
    (hd : 0 < d) (hm : n₁ + n₂ < 2 * d - 3) :
    Disjoint (cycleVertices n₁ (vertex hd))
      (cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k))) := by
  have hterminal : n₁ / 2 + 1 + n₂ / 2 < d :=
    twoCycle_terminal_lt_of_sourceRange hm
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp ha₂
  have hk₁lt : k₁ < n₁ / 2 + 1 := Finset.mem_range.mp hk₁
  have hk₂lt : k₂ < n₂ / 2 + 1 := Finset.mem_range.mp hk₂
  have hk₁d : k₁ < d := by omega
  have hshiftkd : n₁ / 2 + 1 + k₂ < d := by omega
  have heqval := congrArg Fin.val heq
  have hvalues : n₁ / 2 + 1 + k₂ = k₁ := by
    simpa only [vertex, Nat.mod_eq_of_lt hk₁d, Nat.mod_eq_of_lt hshiftkd] using heqval
  have hcontra : ¬ n₁ / 2 + 1 + k₂ = k₁ := by omega
  exact hcontra hvalues

/-- **Standard two-cycle construction, without a disjointness premise.**  In
the source range, every nonzero evaluation of the explicit consecutive-vertex
tuple is an ordered product of the two local blocks. -/
theorem exists_ordered_standardTwoCycle_wordEvalPm {n₁ n₂ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (γ₁ γ₂ : F)
    (hm : n₁ + n₂ < 2 * d - 3) (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (hprod : wordEvalPm F (n₁ + n₂) d σ
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂)
        (show 0 < d by omega) γ₁ γ₂) ≠ 0) :
    ∃ P : List (Fin n₁), ∃ N : List (Fin n₂),
      (List.ofFn fun i => finSumFinEquiv.symm (σ i)) =
        P.map Sum.inl ++ N.map Sum.inr ∧
      wordEvalPm F (n₁ + n₂) d σ
        (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂)
          (show 0 < d by omega) γ₁ γ₂) =
        (P.map (singleCycle n₁ (vertex (show 0 < d by omega)) γ₁)).prod *
          (N.map (portedSingleCycle n₂
            (fun k => vertex (show 0 < d by omega) (n₁ / 2 + 1 + k)) γ₂
            (vertex (show 0 < d by omega) (n₁ / 2)))).prod := by
  have hd : 0 < d := by omega
  have hdisjoint := standard_cycleVertices_disjoint hd hm
  exact exists_ordered_twoCycle_wordEvalPm hn₁ hn₂ γ₁ γ₂ hdisjoint σ hprod

end

end Zpd.PaperM2.TwoCycleJoin
