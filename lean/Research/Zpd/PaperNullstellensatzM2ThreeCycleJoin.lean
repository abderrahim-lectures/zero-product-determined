import Research.Zpd.PaperNullstellensatzM2TwoCycleFixedTail

/-!
# Three nondegenerate cycles joined by rectangular ports

A third `portedSingleCycle` is attached to the standard two-cycle gadget on a
fresh consecutive vertex interval.  Its columns are fresh, while all rows of
the old gadget lie in the two old intervals.  Consequently every nonzero word
splits after the old prefix.  The existing ported-word classification then
applies to the third block, giving three independent identity/full/lens
choices.  This is a recursive port attachment, not naive concatenation.
-/

open scoped BigOperators
open Equiv Matrix
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.ThreeCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The final vertex of three consecutive nondegenerate cycle gadgets. -/
def threeCycleTerminal (n₁ n₂ n₃ : ℕ) : ℕ :=
  activeTerminal n₁ n₂ + 1 + n₃ / 2

/-- One extra unit in the source inequality leaves room for all three
vertex intervals, including the all-even boundary case. -/
lemma threeCycleTerminal_lt_of_sourceRange {n₁ n₂ n₃ d : ℕ}
    (hm : n₁ + n₂ + n₃ + 1 < 2 * d - 3) :
    threeCycleTerminal n₁ n₂ n₃ < d := by
  unfold threeCycleTerminal activeTerminal
  omega; done

/-- The old two-cycle prefix is itself in the source range. -/
lemma twoCycle_sourceRange_of_threeCycle {n₁ n₂ n₃ d : ℕ}
    (hm : n₁ + n₂ + n₃ < 2 * d - 3) :
    n₁ + n₂ < 2 * d - 3 := by
  omega; done

/-- The vertex path used by the third cycle. -/
def thirdVertex {n₁ n₂ d : ℕ} (hd : 0 < d) (k : ℕ) : Fin d :=
  vertex hd (activeTerminal n₁ n₂ + 1 + k)

/-- The rectangular entry of the third cycle is the old terminal vertex. -/
def thirdEntry {n₁ n₂ d : ℕ} (hd : 0 < d) : Fin d :=
  vertex hd (activeTerminal n₁ n₂)

/-- The generic three-block tuple: two old cycles followed by one ported cycle. -/
def threeCycleTuple {n₁ n₂ n₃ d : ℕ}
    (v₁ v₂ v₃ : ℕ → Fin d) (γ₁ γ₂ γ₃ : F) :
    Fin (n₁ + n₂ + n₃) → Matrix (Fin d) (Fin d) F :=
  twoBlockTuple
    (twoBlockTuple (singleCycle n₁ v₁ γ₁)
      (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2))))
    (portedSingleCycle n₃ v₃ γ₃ (v₂ (n₂ / 2)))

/-- The explicit three-cycle tuple on consecutive natural vertices. -/
def standardThreeCycleTuple {n₁ n₂ n₃ d : ℕ}
    (hd : 0 < d) (γ₁ γ₂ γ₃ : F) :
    Fin (n₁ + n₂ + n₃) → Matrix (Fin d) (Fin d) F :=
  threeCycleTuple (vertex hd)
    (fun k => vertex hd (n₁ / 2 + 1 + k))
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃

/-- A natural vertex in the old prefix cannot equal a fresh third vertex. -/
lemma vertex_ne_thirdVertex_of_le {n₁ n₂ n₃ d k j : ℕ}
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d)
    (hk : k ≤ activeTerminal n₁ n₂) (hj : j ≤ n₃ / 2) :
    vertex hd k ≠ thirdVertex (n₁ := n₁) (n₂ := n₂) hd j := by
  have hkD : k < d := by
    unfold threeCycleTerminal at hterminal
    omega; done
  have hjD : activeTerminal n₁ n₂ + 1 + j < d := by
    unfold threeCycleTerminal at hterminal
    omega; done
  intro heq
  have hval := congrArg Fin.val heq
  change k % d = (activeTerminal n₁ n₂ + 1 + j) % d at hval
  rw [Nat.mod_eq_of_lt hkD, Nat.mod_eq_of_lt hjD] at hval
  have hcontra : k ≠ activeTerminal n₁ n₂ + 1 + j := by omega; done
  exact hcontra hval

/-- The first old interval is disjoint from the third interval. -/
lemma disjoint_cycleVertices_one_three {n₁ n₂ n₃ d : ℕ}
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d) :
    Disjoint (cycleVertices n₁ (vertex hd))
      (cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₃
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha₃
  have hk' : k ≤ n₁ / 2 := by
    have hklt := Finset.mem_range.mp hk
    omega; done
  have hj' : j ≤ n₃ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  have hkle : k ≤ activeTerminal n₁ n₂ := by
    unfold activeTerminal
    omega; done
  exact vertex_ne_thirdVertex_of_le hd hterminal hkle hj' heq.symm

/-- The second old interval is disjoint from the third interval. -/
lemma disjoint_cycleVertices_two_three {n₁ n₂ n₃ d : ℕ}
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d) :
    Disjoint (cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)))
      (cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)) := by
  rw [Finset.disjoint_left]
  intro a ha₂ ha₃
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha₂
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha₃
  have hk' : k ≤ n₂ / 2 := by
    have hklt := Finset.mem_range.mp hk
    omega; done
  have hj' : j ≤ n₃ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  have hkle : n₁ / 2 + 1 + k ≤ activeTerminal n₁ n₂ := by
    unfold activeTerminal
    omega; done
  exact vertex_ne_thirdVertex_of_le hd hterminal hkle hj' heq.symm

/-- The old terminal entry is outside the fresh third interval. -/
lemma thirdEntry_notMem_cycleVertices {n₁ n₂ n₃ d : ℕ}
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d) :
    thirdEntry (n₁ := n₁) (n₂ := n₂) hd ∉
      cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hj' : j ≤ n₃ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  exact vertex_ne_thirdVertex_of_le hd hterminal (Nat.le_refl _) hj' heq.symm

/-- Enlarging a row-support set preserves the row-support property. -/
lemma rowsWithin_mono {d : ℕ} {S T : Finset (Fin d)}
    {X : Matrix (Fin d) (Fin d) F} (hST : S ⊆ T)
    (hX : RowsWithin S X) : RowsWithin T X := by
  intro i j hi
  exact hX i j (fun hiS => hi (hST hiS))

/-- A ported cycle has rows in its own interval together with any set
containing its entry vertex. -/
lemma portedSingleCycle_rowsWithin_union {d n : ℕ}
    (hn : 2 ≤ n) (v : ℕ → Fin d) (γ : F) (entry : Fin d)
    (S : Finset (Fin d)) (hentry : entry ∈ S) (i : Fin n) :
    RowsWithin (S ∪ cycleVertices n v) (portedSingleCycle n v γ entry i) := by
  unfold portedSingleCycle
  apply rowsWithin_add
  · apply rowsWithin_add
    · exact rowsWithin_mono Finset.subset_union_right
        (singleCycle_rowsWithin hn γ i)
    · split_ifs
      · exact rowsWithin_mu _ _ _ (Finset.mem_union_left _ hentry)
      · exact rowsWithin_zero _
  · split_ifs
    · apply rowsWithin_smul
      exact rowsWithin_mu _ _ _ (Finset.mem_union_left _ hentry)
    · exact rowsWithin_zero _

/-- Every matrix in the standard two-cycle prefix has rows in the union of
its two vertex intervals. -/
lemma standardTwoCycle_rowsWithin_union {n₁ n₂ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hd : 0 < d) (γ₁ γ₂ : F)
    (a : Fin (n₁ + n₂)) :
    RowsWithin
      (cycleVertices n₁ (vertex hd) ∪
        cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)))
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂ a) := by
  unfold standardTwoCycleTuple twoBlockTuple LongJoin.blockMatrix
  generalize finSumFinEquiv.symm a = z
  cases z with
  | inl i =>
      exact rowsWithin_mono Finset.subset_union_left
        (singleCycle_rowsWithin hn₁ γ₁ i)
  | inr j =>
      apply portedSingleCycle_rowsWithin_union (v := fun k => vertex hd (n₁ / 2 + 1 + k))
        hn₂
      exact mem_cycleVertices (Nat.le_refl _)

/-- The union of the two old intervals is disjoint from the third interval. -/
lemma disjoint_old_union_three {n₁ n₂ n₃ d : ℕ}
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d) :
    Disjoint
      (cycleVertices n₁ (vertex hd) ∪
        cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)))
      (cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)) := by
  rw [Finset.disjoint_left]
  intro a haold ha₃
  rcases Finset.mem_union.mp haold with ha₁ | ha₂
  · exact Finset.disjoint_left.mp (disjoint_cycleVertices_one_three hd hterminal) ha₁ ha₃
  · exact Finset.disjoint_left.mp (disjoint_cycleVertices_two_three hd hterminal) ha₂ ha₃

/-- Every third-block matrix kills every old two-cycle matrix on the right. -/
theorem thirdPort_mul_standardTwoCycle_eq_zero {n₁ n₂ n₃ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d)
    (γ₁ γ₂ γ₃ : F) (a : Fin (n₁ + n₂)) (c : Fin n₃) :
    portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
        (thirdEntry (n₁ := n₁) (n₂ := n₂) hd) c *
      standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂ a = 0 := by
  have hcols := portedSingleCycle_colsWithin (F := F)
    (v := thirdVertex (n₁ := n₁) (n₂ := n₂) hd) hn₃ γ₃
    (thirdEntry (n₁ := n₁) (n₂ := n₂) hd) c
  have hrows := standardTwoCycle_rowsWithin_union (F := F)
    hn₁ hn₂ hd γ₁ γ₂ a
  exact mul_eq_zero_of_colsWithin_of_rowsWithin hcols hrows
    (disjoint_old_union_three hd hterminal)

/-- A local identity/full/lens word on one unported cycle evaluates to a
scalar matrix unit from its initial to its terminal vertex. -/
lemma exists_smul_singleCycle_localProduct {d n : ℕ}
    (hn : 3 ≤ n) (v : ℕ → Fin d) (γ : F)
    (hv : Set.InjOn v (Set.Iic (n / 2))) (P : List (Fin n))
    (hP : P = identityLabels n (two_le_of_three_le hn) ∨
      P = fullLabels n (two_le_of_three_le hn) ∨
      P = lensLabels n (two_le_of_three_le hn)) :
    ∃ c : F, (P.map (singleCycle n v γ)).prod =
      c • mu F d (v 0) (v (n / 2)) := by
  have hv0 := ne_zero_terminal_of_injOn v (two_le_of_three_le hn) hv
  rcases hP with hid | hfull | hlens
  · refine ⟨1, ?_⟩
    rw [hid, identityLabels_eval v γ (two_le_of_three_le hn) hv0, one_smul]
  · refine ⟨γ, ?_⟩
    rw [hfull, fullLabels_eval v γ (two_le_of_three_le hn) hv0]
  · refine ⟨γ, ?_⟩
    rw [hlens, lensLabels_eval v γ hn hv0]

/-- A local identity/full/lens word on a ported cycle, with a matrix-unit
prefix entering its port, again evaluates to one scalar matrix unit. -/
lemma exists_smul_left_mu_ported_localProduct {d n : ℕ}
    (hn : 3 ≤ n) (v : ℕ → Fin d) (γ : F) (entry a : Fin d)
    (hv : Set.InjOn v (Set.Iic (n / 2)))
    (hentry : entry ∉ cycleVertices n v) (N : List (Fin n))
    (hN : N = identityLabels n (two_le_of_three_le hn) ∨
      N = fullLabels n (two_le_of_three_le hn) ∨
      N = lensLabels n (two_le_of_three_le hn)) :
    ∃ c : F, mu F d a entry * (N.map (portedSingleCycle n v γ entry)).prod =
      c • mu F d a (v (n / 2)) := by
  rcases hN with hid | hfull | hlens
  · refine ⟨1, ?_⟩
    rw [hid, left_mu_identityLabels_ported v γ entry a hn hv hentry, one_smul]
  · refine ⟨γ, ?_⟩
    rw [hfull, left_mu_fullLabels_ported v γ entry a hn hv hentry]
  · refine ⟨γ, ?_⟩
    rw [hlens, left_mu_lensLabels_ported v γ entry a hn hv hentry]

/-- The product of two classified local cycle words is a scalar matrix unit
between the first initial vertex and the second terminal vertex. -/
lemma exists_smul_twoCycle_localProduct {d n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (P : List (Fin n₁)) (N : List (Fin n₂))
    (hP : P = identityLabels n₁ (two_le_of_three_le hn₁) ∨
      P = fullLabels n₁ (two_le_of_three_le hn₁) ∨
      P = lensLabels n₁ (two_le_of_three_le hn₁))
    (hN : N = identityLabels n₂ (two_le_of_three_le hn₂) ∨
      N = fullLabels n₂ (two_le_of_three_le hn₂) ∨
      N = lensLabels n₂ (two_le_of_three_le hn₂)) :
    ∃ c : F, (P.map (singleCycle n₁ v₁ γ₁)).prod *
        (N.map (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))).prod =
      c • mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
  obtain ⟨c₁, hprod₁⟩ := exists_smul_singleCycle_localProduct hn₁ v₁ γ₁ hv₁ P hP
  obtain ⟨c₂, hprod₂⟩ := exists_smul_left_mu_ported_localProduct
    hn₂ v₂ γ₂ (v₁ (n₁ / 2)) (v₁ 0) hv₂ hentry N hN
  refine ⟨c₁ * c₂, ?_⟩
  rw [hprod₁, smul_mul_assoc, hprod₂, smul_smul]

/-- **Three-cycle nonzero-word classification.**  Every nonzero evaluation
is an aligned identity/full/lens choice on each of the three cycles. -/
theorem exists_aligned_cycles_of_standardThreeCycle_wordEval_ne_zero
    {n₁ n₂ n₃ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3) (γ₁ γ₂ γ₃ : F)
    (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃)))
    (hprod : wordEvalPm F (n₁ + n₂ + n₃) d σ
      (standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        hd γ₁ γ₂ γ₃) ≠ 0) :
    ∃ (p : Equiv.Perm (Fin n₁)) (q : Equiv.Perm (Fin n₂))
      (r : Equiv.Perm (Fin n₃)),
      σ = alignedPerm (alignedPerm p q) r ∧
      JoinDistance.CycleLensChoice (localFullCycle n₁) p ∧
      JoinDistance.CycleLensChoice (localFullCycle n₂) q ∧
      JoinDistance.CycleLensChoice (localFullCycle n₃) r := by
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := by
    apply vertex_injOn hd
    unfold threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    unfold threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₃ : Set.InjOn (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      (Set.Iic (n₃ / 2)) := by
    apply vertex_shift_injOn hd
    exact hterminal
  have hentry₂ : vertex hd (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) := by
    have hdis := standard_cycleVertices_disjoint (n₁ := n₁) (n₂ := n₂) hd hm₁₂
    intro hmem
    exact Finset.disjoint_left.mp hdis (mem_cycleVertices (Nat.le_refl _)) hmem
  have hentry₃ : (fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2) ∉
      cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) := by
    have heq : (fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2) =
        thirdEntry (n₁ := n₁) (n₂ := n₂) hd := by
      unfold thirdEntry activeTerminal
      congr 2
    rw [heq]
    exact thirdEntry_notMem_cycleVertices (n₃ := n₃) hd hterminal
  rw [standardThreeCycleTuple, threeCycleTuple, wordEvalPm_twoBlockTuple] at hprod
  have hkill : ∀ a c,
      portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
          ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)) c *
        twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
          (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
            (vertex hd (n₁ / 2))) a = 0 := by
    intro a c
    have heq : (fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2) =
        thirdEntry (n₁ := n₁) (n₂ := n₂) hd := by
      unfold thirdEntry activeTerminal
      congr 2
    rw [heq]
    exact thirdPort_mul_standardTwoCycle_eq_zero
      (two_le_of_three_le hn₁) (two_le_of_three_le hn₂) (two_le_of_three_le hn₃)
      hd hterminal γ₁ γ₂ γ₃ a c
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_pairwise_mul_eq_zero hkill hprod
  have hw := Equiv.Perm.ofFn_comp_perm σ
    (finSumFinEquiv.symm : Fin (n₁ + n₂ + n₃) → Fin (n₁ + n₂) ⊕ Fin n₃)
  obtain ⟨hPperm, hNperm⟩ := perm_of_ordered_split_sum hsplit hw
  obtain ⟨ρ, hρ⟩ := exists_perm_of_perm_finRange hPperm
  obtain ⟨τ, hτ⟩ := exists_perm_of_perm_finRange hNperm
  have hfactor :
      (P.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod *
      (N.map (portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)))).prod ≠ 0 := by
    rw [← hproduct]
    exact hprod
  have hPprod : wordEvalPm F (n₁ + n₂) d ρ
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂) ≠ 0 := by
    intro hzero
    apply hfactor
    have hPword : (P.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod =
        wordEvalPm F (n₁ + n₂) d ρ
          (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂) := by
      rw [hρ]
      exact listProd_ofFn_eq_wordEvalPm _ _
    rw [hPword, hzero, zero_mul]
  obtain ⟨P₁, N₂, hsplit₁₂, hPclass, hNclass⟩ :=
    exists_local_words_standardTwoCycle_wordEvalPm
      (two_le_of_three_le hn₁) hn₂ γ₁ γ₂ hm₁₂ ρ hPprod
  have hPfactor :
      (P.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod =
      (P₁.map (singleCycle n₁ (vertex hd) γ₁)).prod *
        (N₂.map (portedSingleCycle n₂
          (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂ (vertex hd (n₁ / 2)))).prod := by
    rw [hρ, listProd_ofFn_eq_wordEvalPm, wordEvalPm_twoBlockTuple,
      hsplit₁₂, LongJoin.blockProd_append,
      LongJoin.blockProd_old, LongJoin.blockProd_new]
  rw [hPfactor] at hfactor
  obtain ⟨c, hc⟩ := exists_smul_twoCycle_localProduct hn₁ hn₂
    (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₁ γ₂ hv₁ hv₂ hentry₂
    P₁ N₂ hPclass hNclass
  rw [hc, smul_mul_assoc] at hfactor
  have hNleft : mu F d (vertex hd 0)
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)) *
      (N.map (portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)))).prod ≠ 0 := by
    intro hzero
    exact hfactor (by rw [hzero, smul_zero])
  have hNlocal := eq_identity_or_full_or_lens_of_left_mu_ported hn₃
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
    ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)) (vertex hd 0)
    hv₃ hentry₃ N hNperm hNleft
  obtain ⟨p, hP₁, hchoiceP⟩ := exists_perm_cycleLensChoice_of_local_word hn₁ hPclass
  obtain ⟨q, hN₂, hchoiceQ⟩ := exists_perm_cycleLensChoice_of_local_word
    hn₂ hNclass
  obtain ⟨r, hN₃, hchoiceR⟩ := exists_perm_cycleLensChoice_of_local_word hn₃ hNlocal
  have hρeq : ρ = alignedPerm p q := eq_alignedPerm_of_ordered_split hsplit₁₂ hP₁ hN₂
  have hτeq : τ = r := by
    have hlists : List.ofFn τ = List.ofFn r := hτ.symm.trans hN₃
    apply Equiv.ext
    exact congrFun (List.ofFn_injective hlists)
  have hσeq : σ = alignedPerm ρ τ := eq_alignedPerm_of_ordered_split hsplit hρ hτ
  refine ⟨p, q, r, ?_, hchoiceP, hchoiceQ, hchoiceR⟩
  rw [hρeq, hτeq] at hσeq
  exact hσeq

end

end Zpd.PaperM2.ThreeCycleJoin


namespace Zpd.PaperM2.ThreeCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The product of the three full local cycles. -/
def threeCycleFull {n₁ n₂ n₃ : ℕ} : Equiv.Perm (Fin (n₁ + n₂ + n₃)) :=
  alignedPerm (twoCycleFull (n₁ := n₁) (n₂ := n₂)) (localFullCycle n₃)

/-- The three-cycle endpoint is not the identity when the first cycle is
nondegenerate. -/
lemma threeCycleFull_ne_one {n₁ n₂ n₃ : ℕ} (hn₁ : 3 ≤ n₁) :
    threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) ≠ 1 := by
  intro heq
  have heq' : alignedPerm (twoCycleFull (n₁ := n₁) (n₂ := n₂))
      (localFullCycle n₃) = alignedPerm 1 1 := by
    rw [alignedPerm_one_one]
    exact heq
  have hpair : ((twoCycleFull (n₁ := n₁) (n₂ := n₂), localFullCycle n₃) :
      Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin n₃)) = (1, 1) :=
    alignedPerm_injective heq'
  have hfull : twoCycleFull (n₁ := n₁) (n₂ := n₂) = 1 :=
    congrArg Prod.fst hpair
  exact twoCycleFull_ne_one hn₁ hfull

/-- **Three-block minimal-pair support exclusion.**  Every nonendpoint
aligned identity/full/lens choice has source coefficient zero. -/
theorem eq_zero_of_minimal_scalar_pair_threeCycle_aligned
    {n₁ n₂ n₃ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (α lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam 1 ≠ lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    {g₁ : Equiv.Perm (Fin n₁)} {g₂ : Equiv.Perm (Fin n₂)}
    {g₃ : Equiv.Perm (Fin n₃)}
    (hchoice₁ : JoinDistance.CycleLensChoice (localFullCycle n₁) g₁)
    (hchoice₂ : JoinDistance.CycleLensChoice (localFullCycle n₂) g₂)
    (hchoice₃ : JoinDistance.CycleLensChoice (localFullCycle n₃) g₃)
    (hnonid : alignedPerm (alignedPerm g₁ g₂) g₃ ≠ 1)
    (hnonfull : alignedPerm (alignedPerm g₁ g₂) g₃ ≠
      threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) :
    α (alignedPerm (alignedPerm g₁ g₂) g₃) = 0 := by
  let e₁ : Fin n₁ ↪ Fin (n₁ + n₂) := leftLabelEmb
  let e₂ : Fin n₂ ↪ Fin (n₁ + n₂) := rightLabelEmb
  let eL : Fin (n₁ + n₂) ↪ Fin (n₁ + n₂ + n₃) := leftLabelEmb
  let e₃ : Fin n₃ ↪ Fin (n₁ + n₂ + n₃) := rightLabelEmb
  let c₁ : Equiv.Perm (Fin n₁) := localFullCycle n₁
  let c₂ : Equiv.Perm (Fin n₂) := localFullCycle n₂
  let c₃ : Equiv.Perm (Fin n₃) := localFullCycle n₃
  let L : List (Equiv.Perm (Fin (n₁ + n₂ + n₃)) ×
      Equiv.Perm (Fin (n₁ + n₂ + n₃))) :=
    [(liftPerm eL (liftPerm e₁ c₁), liftPerm eL (liftPerm e₁ g₁)),
      (liftPerm eL (liftPerm e₂ c₂), liftPerm eL (liftPerm e₂ g₂)),
      (liftPerm e₃ c₃, liftPerm e₃ g₃)]
  have hcycle : ∀ p ∈ L, p.1.IsCycle := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₁)))
    · exact liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₂)))
    · exact liftPerm_isCycle _ (localFullCycle_isCycle (two_le_of_three_le hn₃))
  have hchoice : ∀ p ∈ L, JoinDistance.CycleLensChoice p.1 p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _ hchoice₁)
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _ hchoice₂)
    · exact liftPerm_cycleLensChoice _ hchoice₃
  have hdisjoint : L.Pairwise fun p q => Equiv.Perm.Disjoint p.1 q.1 := by
    dsimp only [L]
    rw [List.pairwise_cons]
    constructor
    · intro p hp
      rw [List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl
      · apply liftPerm_disjoint_of_disjoint
        exact liftPerm_disjoint_of_forall_notMem e₁ e₂
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
      · exact liftPerm_disjoint_of_forall_notMem eL e₃
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
    · rw [List.pairwise_cons]
      constructor
      · intro p hp
        rw [List.mem_singleton] at hp
        subst p
        exact liftPerm_disjoint_of_forall_notMem eL e₃
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
      · exact List.pairwise_singleton _ _
  have hfst : (L.map Prod.fst).prod =
      threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) := by
    dsimp only [L, threeCycleFull, twoCycleFull]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [eL, e₁, e₂, e₃, c₁, c₂, c₃]
    rw [alignedPerm_eq_lift_mul, alignedPerm_eq_lift_mul, liftPerm_mul]
    rw [mul_assoc]
  have hsnd : (L.map Prod.snd).prod = alignedPerm (alignedPerm g₁ g₂) g₃ := by
    dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [eL, e₁, e₂, e₃]
    rw [alignedPerm_eq_lift_mul, alignedPerm_eq_lift_mul, liftPerm_mul]
    rw [mul_assoc]
  have hδfull : α (L.map Prod.fst).prod ≠ 0 := by
    rw [hfst]
    exact hαfull
  have hstL : lam 1 ≠ lam (L.map Prod.fst).prod := by
    rw [hfst]
    exact hst
  have hminL : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (L.map Prod.fst).prod ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
    intro π₁ π₂ hπ₁ hπ₂ hlam
    rw [hfst]
    exact hmin π₁ π₂ hπ₁ hπ₂ hlam
  have hnonfullL : (L.map Prod.snd).prod ≠ (L.map Prod.fst).prod := by
    rw [hfst, hsnd]
    exact hnonfull
  have hnonidL : (L.map Prod.snd).prod ≠ 1 := by
    rw [hsnd]
    exact hnonid
  have hzero := JoinDistance.eq_zero_of_minimal_scalar_pair_of_cycleLens
    hcycle hchoice hdisjoint α lam hαid hδfull hstL hminL hnonfullL hnonidL
  rw [hsnd] at hzero
  exact hzero

/-- Every nonendpoint word with nonzero three-cycle evaluation has coefficient
zero for a closest unequal-scalar pair. -/
theorem eq_zero_of_minimal_scalar_pair_standardThreeCycle_word
    {n₁ n₂ n₃ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3) (γ₁ γ₂ γ₃ : F)
    (α lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam 1 ≠ lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃)))
    (hσid : σ ≠ 1)
    (hσfull : σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
    (hprod : wordEvalPm F (n₁ + n₂ + n₃) d σ
      (standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        hd γ₁ γ₂ γ₃) ≠ 0) :
    α σ = 0 := by
  obtain ⟨p, q, r, hσ, hchoiceP, hchoiceQ, hchoiceR⟩ :=
    exists_aligned_cycles_of_standardThreeCycle_wordEval_ne_zero
      hn₁ hn₂ hn₃ hd hterminal hm₁₂ γ₁ γ₂ γ₃ σ hprod
  have hnonid : alignedPerm (alignedPerm p q) r ≠ 1 := by
    rw [← hσ]
    exact hσid
  have hnonfull : alignedPerm (alignedPerm p q) r ≠
      threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) := by
    rw [← hσ]
    exact hσfull
  rw [hσ]
  exact eq_zero_of_minimal_scalar_pair_threeCycle_aligned
    hn₁ hn₂ hn₃ α lam hαid hαfull hst hmin
    hchoiceP hchoiceQ hchoiceR hnonid hnonfull

/-- Identity evaluation of the recursively joined three-cycle tuple. -/
theorem wordEvalPm_threeCycle_aligned_identity {n₁ n₂ n₃ d : ℕ}
    (v₁ v₂ v₃ : ℕ → Fin d) (γ₁ γ₂ γ₃ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃) :
    wordEvalPm F (n₁ + n₂ + n₃) d
      (alignedPerm (alignedPerm (1 : Equiv.Perm (Fin n₁))
        (1 : Equiv.Perm (Fin n₂))) (1 : Equiv.Perm (Fin n₃)))
      (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃) =
      mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
  have hN : List.ofFn (1 : Equiv.Perm (Fin n₃)) =
      identityLabels n₃ (two_le_of_three_le hn₃) :=
    (identityLabels_eq_ofFn (two_le_of_three_le hn₃)).symm
  unfold threeCycleTuple
  rw [wordEvalPm_alignedPerm, listProd_ofFn_eq_wordEvalPm,
    wordEvalPm_twoCycle_aligned_identity v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry₂,
    hN, left_mu_identityLabels_ported v₃ γ₃ (v₂ (n₂ / 2)) (v₁ 0)
      hn₃ hv₃ hentry₃]

/-- Full-cycle evaluation of the three-cycle tuple: all three block
parameters multiply. -/
theorem wordEvalPm_threeCycle_aligned_full {n₁ n₂ n₃ d : ℕ}
    (v₁ v₂ v₃ : ℕ → Fin d) (γ₁ γ₂ γ₃ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃) :
    wordEvalPm F (n₁ + n₂ + n₃) d
      (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
      (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃) =
      (γ₁ * γ₂ * γ₃) • mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
  have hN : List.ofFn (localFullCycle n₃) =
      fullLabels n₃ (two_le_of_three_le hn₃) :=
    (fullLabels_eq_ofFn (two_le_of_three_le hn₃)).symm
  unfold threeCycleFull threeCycleTuple
  rw [wordEvalPm_alignedPerm, listProd_ofFn_eq_wordEvalPm,
    wordEvalPm_twoCycle_aligned_full v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry₂,
    smul_mul_assoc, hN, left_mu_fullLabels_ported v₃ γ₃ (v₂ (n₂ / 2)) (v₁ 0)
      hn₃ hv₃ hentry₃, smul_smul]

end

end Zpd.PaperM2.ThreeCycleJoin


namespace Zpd.PaperM2.ThreeCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- After all nonendpoint coefficients are killed, the three-cycle tuple has
only its identity and full-cycle contributions. -/
theorem evalPm_threeCycle_eq_endpoints {n₁ n₂ n₃ d : ℕ}
    (v₁ v₂ v₃ : ℕ → Fin d) (γ₁ γ₂ γ₃ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (δ : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hzero : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃)), σ ≠ 1 →
      σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) →
      wordEvalPm F (n₁ + n₂ + n₃) d σ
        (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃) ≠ 0 → δ σ = 0) :
    evalPm F (n₁ + n₂ + n₃) d δ (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃) =
      (δ 1 + δ (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) *
        (γ₁ * γ₂ * γ₃)) • mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
  let T : Fin (n₁ + n₂ + n₃) → Matrix (Fin d) (Fin d) F :=
    threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃
  have hidfull : (1 : Equiv.Perm (Fin (n₁ + n₂ + n₃))) ≠
      threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) :=
    (threeCycleFull_ne_one (n₂ := n₂) (n₃ := n₃) hn₁).symm
  have hsub : ({1, threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)} :
      Finset (Equiv.Perm (Fin (n₁ + n₂ + n₃)))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)} :
          Finset (Equiv.Perm (Fin (n₁ + n₂ + n₃)))),
          δ σ • wordEvalPm F (n₁ + n₂ + n₃) d σ T) =
        ∑ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
          δ σ • wordEvalPm F (n₁ + n₂ + n₃) d σ T :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 _)
      have hσfull : σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hprod : wordEvalPm F (n₁ + n₂ + n₃) d σ T = 0
      · rw [hprod, smul_zero]
      · rw [hzero σ hσid hσfull hprod, zero_smul])
  have hidEval : wordEvalPm F (n₁ + n₂ + n₃) d 1 T =
      mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
    dsimp only [T]
    rw [← alignedPerm_one_one, ← alignedPerm_one_one]
    exact wordEvalPm_threeCycle_aligned_identity v₁ v₂ v₃ γ₁ γ₂ γ₃
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃
  have hfullEval : wordEvalPm F (n₁ + n₂ + n₃) d
      (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) T =
      (γ₁ * γ₂ * γ₃) • mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
    dsimp only [T]
    exact wordEvalPm_threeCycle_aligned_full v₁ v₂ v₃ γ₁ γ₂ γ₃
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃
  rw [evalPm, ← hsum, Finset.sum_pair hidfull, hidEval, hfullEval,
    smul_smul, ← add_smul]

/-- Zero-locus inclusion synchronizes the identity and full-cycle scalars once
all other words with nonzero three-cycle evaluation have coefficient zero. -/
theorem lam_eq_of_zeroLocus_threeCycle {n₁ n₂ n₃ d : ℕ}
    (v₁ v₂ v₃ : ℕ → Fin d)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hzero : ∀ (γ₁ γ₂ γ₃ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃))),
      σ ≠ 1 → σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) →
      wordEvalPm F (n₁ + n₂ + n₃) d σ
        (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃) ≠ 0 → α σ = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃) d α ⊆ ZPm F (n₁ + n₂ + n₃) d β) :
    lam 1 = lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) := by
  let γ₁ : F := 1
  let γ₂ : F := 1
  let γ₃ : F := -(α 1 / α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
  let T : Fin (n₁ + n₂ + n₃) → Matrix (Fin d) (Fin d) F :=
    threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃
  have hscalarα : α 1 + α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) *
      (γ₁ * γ₂ * γ₃) = 0 := by
    dsimp only [γ₁, γ₂, γ₃]
    field_simp [hαfull]
    ring
  have hαzero : evalPm F (n₁ + n₂ + n₃) d α T = 0 := by
    rw [evalPm_threeCycle_eq_endpoints v₁ v₂ v₃ γ₁ γ₂ γ₃
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃ α (hzero γ₁ γ₂ γ₃),
      hscalarα, zero_smul]
  have hβzero : evalPm F (n₁ + n₂ + n₃) d β T = 0 := hZ hαzero
  have hzeroβ : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃)), σ ≠ 1 →
      σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) →
      wordEvalPm F (n₁ + n₂ + n₃) d σ T ≠ 0 → β σ = 0 := by
    intro σ hσid hσfull hprod
    rw [hβ σ, hzero γ₁ γ₂ γ₃ σ hσid hσfull hprod, mul_zero]
  rw [evalPm_threeCycle_eq_endpoints v₁ v₂ v₃ γ₁ γ₂ γ₃
    hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃ β hzeroβ] at hβzero
  have hscalarβ : β 1 + β (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) *
      (γ₁ * γ₂ * γ₃) = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))] at hscalarβ
  have hfactor : (lam 1 - lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))) *
      (α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) *
        (γ₁ * γ₂ * γ₃)) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) *
      (γ₁ * γ₂ * γ₃) ≠ 0 := by
    intro hzeroFactor
    have hsum : α 1 = 0 := by
      rw [hzeroFactor, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-- **Three nondegenerate cycles, exact vertex budget.**  A closest
unequal-scalar identity/full-three-cycle pair is impossible whenever the old
prefix is in the source range and the third fresh interval fits. -/
theorem false_of_minimal_scalar_pair_standardThreeCycle_exactDistance
    {n₁ n₂ n₃ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hd : 0 < d) (hterminal : threeCycleTerminal n₁ n₂ n₃ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam 1 ≠ lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃) d α ⊆ ZPm F (n₁ + n₂ + n₃) d β) : False := by
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := by
    apply vertex_injOn hd
    unfold threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    unfold threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₃ : Set.InjOn (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      (Set.Iic (n₃ / 2)) := by
    apply vertex_shift_injOn hd
    exact hterminal
  have hentry₂ : vertex hd (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) := by
    have hdis := standard_cycleVertices_disjoint (n₁ := n₁) (n₂ := n₂) hd hm₁₂
    intro hmem
    exact Finset.disjoint_left.mp hdis (mem_cycleVertices (Nat.le_refl _)) hmem
  have hentry₃ : (fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2) ∉
      cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) := by
    have heq : (fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2) =
        thirdEntry (n₁ := n₁) (n₂ := n₂) hd := by
      unfold thirdEntry activeTerminal
      congr 2
    rw [heq]
    exact thirdEntry_notMem_cycleVertices (n₃ := n₃) hd hterminal
  have hzero : ∀ (γ₁ γ₂ γ₃ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃))),
      σ ≠ 1 → σ ≠ threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) →
      wordEvalPm F (n₁ + n₂ + n₃) d σ
        (threeCycleTuple (vertex hd)
          (fun k => vertex hd (n₁ / 2 + 1 + k))
          (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃) ≠ 0 → α σ = 0 := by
    intro γ₁ γ₂ γ₃ σ hσid hσfull hprod
    apply eq_zero_of_minimal_scalar_pair_standardThreeCycle_word
      hn₁ hn₂ hn₃ hd hterminal hm₁₂ γ₁ γ₂ γ₃ α lam hαid hαfull hst hmin σ hσid hσfull
    rw [standardThreeCycleTuple]
    exact hprod
  have hsame : lam 1 = lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) :=
    lam_eq_of_zeroLocus_threeCycle (vertex hd)
      (fun k => vertex hd (n₁ / 2 + 1 + k))
      (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃ α β lam hαid hαfull hzero hβ hZ
  exact hst hsame

/-- **Three-cycle exclusion under a uniform stronger source inequality.**  The
extra unit is used only to guarantee the fresh third vertex interval. -/
theorem false_of_minimal_scalar_pair_standardThreeCycle_of_sourceRange
    {n₁ n₂ n₃ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hm : n₁ + n₂ + n₃ + 1 < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam 1 ≠ lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃) d α ⊆ ZPm F (n₁ + n₂ + n₃) d β) : False := by
  have hsum : 10 ≤ n₁ + n₂ + n₃ + 1 := by omega; done
  have hd : 0 < d := by omega; done
  have hterminal : threeCycleTerminal n₁ n₂ n₃ < d :=
    threeCycleTerminal_lt_of_sourceRange hm
  have hm₁₂ : n₁ + n₂ < 2 * d - 3 := by omega; done
  exact false_of_minimal_scalar_pair_standardThreeCycle_exactDistance
    hn₁ hn₂ hn₃ hd hterminal hm₁₂ α β lam hαid hαfull hst hmin hβ hZ

/-- The all-even `(4,4,4)` example shows why the literal total source range is
not by itself a sufficient three-interval vertex budget. -/
lemma four_four_four_vertex_obstruction :
    4 + 4 + 4 < 2 * 8 - 3 ∧ ¬ threeCycleTerminal 4 4 4 < 8 := by
  constructor
  · norm_num; done
  · norm_num [threeCycleTerminal, activeTerminal]; done

end

end Zpd.PaperM2.ThreeCycleJoin


namespace Zpd.PaperM2.ThreeCycleJoin

open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail

noncomputable section

variable {F : Type*} [Field F]

/-- For three odd cycle lengths, the literal source inequality already gives
the exact three-interval vertex budget. -/
lemma threeCycleTerminal_lt_of_sourceRange_of_odd {n₁ n₂ n₃ d : ℕ}
    (hodd₁ : n₁ % 2 = 1) (hodd₂ : n₂ % 2 = 1) (hodd₃ : n₃ % 2 = 1)
    (hm : n₁ + n₂ + n₃ < 2 * d - 3) :
    threeCycleTerminal n₁ n₂ n₃ < d := by
  unfold threeCycleTerminal activeTerminal
  omega; done

/-- **Three nondegenerate odd cycles in the literal source range.**  No extra
vertex-budget or conditional existence premise remains in this corollary. -/
theorem false_of_minimal_scalar_pair_standardThreeCycle_of_sourceRange_of_odd
    {n₁ n₂ n₃ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hodd₁ : n₁ % 2 = 1) (hodd₂ : n₂ % 2 = 1) (hodd₃ : n₃ % 2 = 1)
    (hm : n₁ + n₂ + n₃ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam 1 ≠ lam (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃) d α ⊆ ZPm F (n₁ + n₂ + n₃) d β) : False := by
  have hsum : 9 ≤ n₁ + n₂ + n₃ := by omega; done
  have hd : 0 < d := by omega; done
  have hterminal : threeCycleTerminal n₁ n₂ n₃ < d :=
    threeCycleTerminal_lt_of_sourceRange_of_odd hodd₁ hodd₂ hodd₃ hm
  have hm₁₂ : n₁ + n₂ < 2 * d - 3 := by omega; done
  exact false_of_minimal_scalar_pair_standardThreeCycle_exactDistance
    hn₁ hn₂ hn₃ hd hterminal hm₁₂ α β lam hαid hαfull hst hmin hβ hZ

end

end Zpd.PaperM2.ThreeCycleJoin
