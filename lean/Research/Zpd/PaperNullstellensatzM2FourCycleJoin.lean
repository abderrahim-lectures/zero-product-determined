import Research.Zpd.PaperNullstellensatzM2SourceLeftTransport

/-!
# Four nondegenerate cycles joined by a fresh rectangular port

This module extends the audited three-cycle construction by one further
`portedSingleCycle`.  The fourth cycle has fresh columns, while every matrix
in the old three-cycle prefix has rows in the three old vertex intervals.
Thus every nonzero evaluation word splits into an old prefix and a new suffix.
The fresh-terminal dimension bound is kept explicit throughout.
-/

open scoped BigOperators
open Equiv Matrix
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The final vertex of four consecutive nondegenerate cycle gadgets. -/
def fourCycleTerminal (n₁ n₂ n₃ n₄ : ℕ) : ℕ :=
  threeCycleTerminal n₁ n₂ n₃ + 1 + n₄ / 2

/-- Three extra units beyond the total source inequality give the fourth fresh
vertex interval as well as the three old intervals, uniformly in parity. -/
lemma fourCycleTerminal_lt_of_sourceRange {n₁ n₂ n₃ n₄ d : ℕ}
    (hm : n₁ + n₂ + n₃ + n₄ + 3 < 2 * d - 3) :
    fourCycleTerminal n₁ n₂ n₃ n₄ < d := by
  unfold fourCycleTerminal threeCycleTerminal activeTerminal
  omega; done

/-- The three-cycle prefix satisfies its own fresh-terminal bound. -/
lemma threeCycleTerminal_lt_of_fourCycleTerminal {n₁ n₂ n₃ n₄ d : ℕ}
    (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    threeCycleTerminal n₁ n₂ n₃ < d := by
  unfold fourCycleTerminal at hterminal
  omega; done

/-- The old two-cycle prefix is in the source range whenever all four cycles
are in the source range. -/
lemma twoCycle_sourceRange_of_fourCycle {n₁ n₂ n₃ n₄ d : ℕ}
    (hm : n₁ + n₂ + n₃ + n₄ < 2 * d - 3) :
    n₁ + n₂ < 2 * d - 3 := by
  omega; done

/-- The vertex path used by the fourth cycle. -/
def fourthVertex {n₁ n₂ n₃ d : ℕ} (hd : 0 < d) (k : ℕ) : Fin d :=
  vertex hd (threeCycleTerminal n₁ n₂ n₃ + 1 + k)

/-- The rectangular entry of the fourth cycle is the old terminal vertex. -/
def fourthEntry {n₁ n₂ n₃ d : ℕ} (hd : 0 < d) : Fin d :=
  vertex hd (threeCycleTerminal n₁ n₂ n₃)

/-- The generic four-block tuple: three old cycles followed by one ported
cycle. -/
def fourCycleTuple {n₁ n₂ n₃ n₄ d : ℕ}
    (v₁ v₂ v₃ v₄ : ℕ → Fin d) (γ₁ γ₂ γ₃ γ₄ : F) :
    Fin (n₁ + n₂ + n₃ + n₄) → Matrix (Fin d) (Fin d) F :=
  twoBlockTuple
    (threeCycleTuple v₁ v₂ v₃ γ₁ γ₂ γ₃)
    (portedSingleCycle n₄ v₄ γ₄ (v₃ (n₃ / 2)))

/-- The explicit four-cycle tuple on consecutive natural vertices. -/
def standardFourCycleTuple {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (γ₁ γ₂ γ₃ γ₄ : F) :
    Fin (n₁ + n₂ + n₃ + n₄) → Matrix (Fin d) (Fin d) F :=
  fourCycleTuple (vertex hd)
    (fun k => vertex hd (n₁ / 2 + 1 + k))
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
    (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₁ γ₂ γ₃ γ₄

/-- A natural vertex in the old prefix cannot equal a fresh fourth vertex. -/
lemma vertex_ne_fourthVertex_of_le {n₁ n₂ n₃ n₄ d k j : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (hk : k ≤ threeCycleTerminal n₁ n₂ n₃) (hj : j ≤ n₄ / 2) :
    vertex hd k ≠ fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd j := by
  have hkD : k < d := by
    unfold fourCycleTerminal at hterminal
    omega; done
  have hjD : threeCycleTerminal n₁ n₂ n₃ + 1 + j < d := by
    unfold fourCycleTerminal at hterminal
    omega; done
  intro heq
  have hval := congrArg Fin.val heq
  change k % d = (threeCycleTerminal n₁ n₂ n₃ + 1 + j) % d at hval
  rw [Nat.mod_eq_of_lt hkD, Nat.mod_eq_of_lt hjD] at hval
  have hcontra : k ≠ threeCycleTerminal n₁ n₂ n₃ + 1 + j := by
    omega; done
  exact hcontra hval

/-- The first old interval is disjoint from the fourth interval. -/
lemma disjoint_cycleVertices_one_four {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    Disjoint (cycleVertices n₁ (vertex hd))
      (cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₄
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha₄
  have hk' : k ≤ n₁ / 2 := by
    have hklt := Finset.mem_range.mp hk
    omega; done
  have hj' : j ≤ n₄ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  have hkle : k ≤ threeCycleTerminal n₁ n₂ n₃ := by
    unfold threeCycleTerminal activeTerminal
    omega; done
  exact vertex_ne_fourthVertex_of_le (n₄ := n₄) hd hterminal hkle hj' heq.symm

/-- The second old interval is disjoint from the fourth interval. -/
lemma disjoint_cycleVertices_two_four {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    Disjoint (cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)))
      (cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)) := by
  rw [Finset.disjoint_left]
  intro a ha₂ ha₄
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha₂
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha₄
  have hk' : k ≤ n₂ / 2 := by
    have hklt := Finset.mem_range.mp hk
    omega; done
  have hj' : j ≤ n₄ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  have hkle : n₁ / 2 + 1 + k ≤ threeCycleTerminal n₁ n₂ n₃ := by
    unfold threeCycleTerminal activeTerminal
    omega; done
  exact vertex_ne_fourthVertex_of_le (n₄ := n₄) hd hterminal hkle hj' heq.symm

/-- The third old interval is disjoint from the fourth interval. -/
lemma disjoint_cycleVertices_three_four {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    Disjoint (cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd))
      (cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)) := by
  rw [Finset.disjoint_left]
  intro a ha₃ ha₄
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha₃
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha₄
  have hk' : k ≤ n₃ / 2 := by
    have hklt := Finset.mem_range.mp hk
    omega; done
  have hj' : j ≤ n₄ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  have hkle : activeTerminal n₁ n₂ + 1 + k ≤
      threeCycleTerminal n₁ n₂ n₃ := by
    unfold threeCycleTerminal
    omega; done
  exact vertex_ne_fourthVertex_of_le (n₄ := n₄) hd hterminal hkle hj' heq.symm

/-- The old terminal entry is outside the fresh fourth interval. -/
lemma fourthEntry_notMem_cycleVertices {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd ∉
      cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hj' : j ≤ n₄ / 2 := by
    have hjlt := Finset.mem_range.mp hj
    omega; done
  exact vertex_ne_fourthVertex_of_le (n₄ := n₄) hd hterminal (Nat.le_refl _) hj' heq.symm

/-- Every matrix in the standard three-cycle prefix has rows in the union of
its three vertex intervals. -/
lemma standardThreeCycle_rowsWithin_union {n₁ n₂ n₃ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) (hd : 0 < d)
    (γ₁ γ₂ γ₃ : F) (a : Fin (n₁ + n₂ + n₃)) :
    RowsWithin
      ((cycleVertices n₁ (vertex hd) ∪
        cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k))) ∪
        cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd))
      (standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        hd γ₁ γ₂ γ₃ a) := by
  unfold standardThreeCycleTuple threeCycleTuple twoBlockTuple LongJoin.blockMatrix
  generalize finSumFinEquiv.symm a = z
  cases z with
  | inl i =>
      exact rowsWithin_mono Finset.subset_union_left
        (standardTwoCycle_rowsWithin_union hn₁ hn₂ hd γ₁ γ₂ i)
  | inr j =>
      apply portedSingleCycle_rowsWithin_union
        (v := thirdVertex (n₁ := n₁) (n₂ := n₂) hd) hn₃
      exact Finset.mem_union_right _ (mem_cycleVertices (Nat.le_refl _))

/-- The union of the three old intervals is disjoint from the fourth. -/
lemma disjoint_old_union_four {n₁ n₂ n₃ n₄ d : ℕ}
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d) :
    Disjoint
      ((cycleVertices n₁ (vertex hd) ∪
        cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k))) ∪
        cycleVertices n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd))
      (cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)) := by
  rw [Finset.disjoint_left]
  intro a haold ha₄
  rcases Finset.mem_union.mp haold with ha₁₂ | ha₃
  · rcases Finset.mem_union.mp ha₁₂ with ha₁ | ha₂
    · exact Finset.disjoint_left.mp (disjoint_cycleVertices_one_four hd hterminal) ha₁ ha₄
    · exact Finset.disjoint_left.mp (disjoint_cycleVertices_two_four hd hterminal) ha₂ ha₄
  · exact Finset.disjoint_left.mp (disjoint_cycleVertices_three_four hd hterminal) ha₃ ha₄

/-- Every fourth-block matrix kills every old three-cycle matrix on the right. -/
theorem fourthPort_mul_standardThreeCycle_eq_zero {n₁ n₂ n₃ n₄ d : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) (hn₄ : 2 ≤ n₄)
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (γ₁ γ₂ γ₃ γ₄ : F) (a : Fin (n₁ + n₂ + n₃)) (c : Fin n₄) :
    portedSingleCycle n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₄
        (fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) c *
      standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        hd γ₁ γ₂ γ₃ a = 0 := by
  have hcols := portedSingleCycle_colsWithin (F := F)
    (v := fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) hn₄ γ₄
    (fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) c
  have hrows := standardThreeCycle_rowsWithin_union (F := F)
    hn₁ hn₂ hn₃ hd γ₁ γ₂ γ₃ a
  exact mul_eq_zero_of_colsWithin_of_rowsWithin hcols hrows
    (disjoint_old_union_four hd hterminal)

end

end Zpd.PaperM2.FourCycleJoin

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The product of three classified local cycle words is a scalar matrix unit
between the first initial vertex and the third terminal vertex. -/
lemma exists_smul_threeCycle_localProduct {d n₁ n₂ n₃ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (v₁ v₂ v₃ : ℕ → Fin d) (γ₁ γ₂ γ₃ : F)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (P : List (Fin n₁)) (N : List (Fin n₂)) (R : List (Fin n₃))
    (hP : P = identityLabels n₁ (two_le_of_three_le hn₁) ∨
      P = fullLabels n₁ (two_le_of_three_le hn₁) ∨
      P = lensLabels n₁ (two_le_of_three_le hn₁))
    (hN : N = identityLabels n₂ (two_le_of_three_le hn₂) ∨
      N = fullLabels n₂ (two_le_of_three_le hn₂) ∨
      N = lensLabels n₂ (two_le_of_three_le hn₂))
    (hR : R = identityLabels n₃ (two_le_of_three_le hn₃) ∨
      R = fullLabels n₃ (two_le_of_three_le hn₃) ∨
      R = lensLabels n₃ (two_le_of_three_le hn₃)) :
    ∃ c : F, (P.map (singleCycle n₁ v₁ γ₁)).prod *
        (N.map (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))).prod *
        (R.map (portedSingleCycle n₃ v₃ γ₃ (v₂ (n₂ / 2)))).prod =
      c • mu F d (v₁ 0) (v₃ (n₃ / 2)) := by
  obtain ⟨c₁₂, hprod₁₂⟩ := exists_smul_twoCycle_localProduct hn₁ hn₂
    v₁ v₂ γ₁ γ₂ hv₁ hv₂ hentry₂ P N hP hN
  obtain ⟨c₃, hprod₃⟩ := exists_smul_left_mu_ported_localProduct
    hn₃ v₃ γ₃ (v₂ (n₂ / 2)) (v₁ 0) hv₃ hentry₃ R hR
  refine ⟨c₁₂ * c₃, ?_⟩
  rw [hprod₁₂, smul_mul_assoc, hprod₃, smul_smul]

/-- **Four-cycle nonzero-word classification.**  Every nonzero evaluation is
an aligned identity/full/lens choice on each of the four cycles. -/
theorem exists_aligned_cycles_of_standardFourCycle_wordEval_ne_zero
    {n₁ n₂ n₃ n₄ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄) (hd : 0 < d)
    (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3) (γ₁ γ₂ γ₃ γ₄ : F)
    (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))
    (hprod : wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ
      (standardFourCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)
        hd γ₁ γ₂ γ₃ γ₄) ≠ 0) :
    ∃ (p : Equiv.Perm (Fin n₁)) (q : Equiv.Perm (Fin n₂))
      (r : Equiv.Perm (Fin n₃)) (s : Equiv.Perm (Fin n₄)),
      σ = alignedPerm (alignedPerm (alignedPerm p q) r) s ∧
      JoinDistance.CycleLensChoice (localFullCycle n₁) p ∧
      JoinDistance.CycleLensChoice (localFullCycle n₂) q ∧
      JoinDistance.CycleLensChoice (localFullCycle n₃) r ∧
      JoinDistance.CycleLensChoice (localFullCycle n₄) s := by
  have hterminal₃ : threeCycleTerminal n₁ n₂ n₃ < d :=
    threeCycleTerminal_lt_of_fourCycleTerminal hterminal
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := by
    apply vertex_injOn hd
    unfold fourCycleTerminal threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    unfold fourCycleTerminal threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₃ : Set.InjOn (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      (Set.Iic (n₃ / 2)) := by
    apply vertex_shift_injOn hd
    exact hterminal₃
  have hv₄ : Set.InjOn (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)
      (Set.Iic (n₄ / 2)) := by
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
    exact thirdEntry_notMem_cycleVertices (n₃ := n₃) hd hterminal₃
  have hentry₄ : thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2) ∉
      cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) := by
    have heq : thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2) =
        fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd := by
      unfold fourthEntry thirdVertex threeCycleTerminal
      congr 2
    rw [heq]
    exact fourthEntry_notMem_cycleVertices (n₄ := n₄) hd hterminal
  rw [standardFourCycleTuple, fourCycleTuple, wordEvalPm_twoBlockTuple] at hprod
  have hkill : ∀ (a : Fin (n₁ + n₂ + n₃)) (c : Fin n₄),
      portedSingleCycle n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₄
          (thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2)) c *
        threeCycleTuple (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k))
          (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃ a = 0 := by
    intro a c
    have heq : thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2) =
        fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd := by
      unfold fourthEntry thirdVertex threeCycleTerminal
      congr 2
    rw [heq]
    exact fourthPort_mul_standardThreeCycle_eq_zero
      (two_le_of_three_le hn₁) (two_le_of_three_le hn₂) (two_le_of_three_le hn₃)
      (two_le_of_three_le hn₄) hd hterminal γ₁ γ₂ γ₃ γ₄ a c
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_pairwise_mul_eq_zero hkill hprod
  have hw := Equiv.Perm.ofFn_comp_perm σ
    (finSumFinEquiv.symm : Fin (n₁ + n₂ + n₃ + n₄) →
      Fin (n₁ + n₂ + n₃) ⊕ Fin n₄)
  obtain ⟨hPperm, hNperm⟩ := perm_of_ordered_split_sum hsplit hw
  obtain ⟨ρ, hρ⟩ := exists_perm_of_perm_finRange hPperm
  obtain ⟨τ, hτ⟩ := exists_perm_of_perm_finRange hNperm
  have hfactor :
      (P.map (threeCycleTuple (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k))
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃)).prod *
      (N.map (portedSingleCycle n₄
        (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₄
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2)))).prod ≠ 0 := by
    rw [← hproduct]
    exact hprod
  have hPprod : wordEvalPm F (n₁ + n₂ + n₃) d ρ
      (standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        hd γ₁ γ₂ γ₃) ≠ 0 := by
    intro hzero
    apply hfactor
    have hPword : (P.map (threeCycleTuple (vertex hd)
        (fun k => vertex hd (n₁ / 2 + 1 + k))
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃)).prod =
        wordEvalPm F (n₁ + n₂ + n₃) d ρ
          (standardThreeCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
            hd γ₁ γ₂ γ₃) := by
      rw [hρ]
      exact listProd_ofFn_eq_wordEvalPm _ _
    rw [hPword, hzero, zero_mul]
  rw [standardThreeCycleTuple, threeCycleTuple, wordEvalPm_twoBlockTuple] at hPprod
  have hkill₃ : ∀ a c,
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
      hd hterminal₃ γ₁ γ₂ γ₃ a c
  obtain ⟨P₁₂, N₃, hsplit₃, hproduct₃⟩ :=
    exists_old_prefix_new_suffix_of_pairwise_mul_eq_zero hkill₃ hPprod
  have hw₃ := Equiv.Perm.ofFn_comp_perm ρ
    (finSumFinEquiv.symm : Fin (n₁ + n₂ + n₃) → Fin (n₁ + n₂) ⊕ Fin n₃)
  obtain ⟨hP₁₂perm, hN₃perm⟩ := perm_of_ordered_split_sum hsplit₃ hw₃
  obtain ⟨ρ₁₂, hρ₁₂⟩ := exists_perm_of_perm_finRange hP₁₂perm
  obtain ⟨τ₃, hτ₃⟩ := exists_perm_of_perm_finRange hN₃perm
  have hfactor₃ :
      (P₁₂.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod *
      (N₃.map (portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)))).prod ≠ 0 := by
    rw [← hproduct₃]
    exact hPprod
  have hP₁₂prod : wordEvalPm F (n₁ + n₂) d ρ₁₂
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂) ≠ 0 := by
    intro hzero
    apply hfactor₃
    have hPword : (P₁₂.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod =
        wordEvalPm F (n₁ + n₂) d ρ₁₂
          (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂) := by
      rw [hρ₁₂]
      exact listProd_ofFn_eq_wordEvalPm _ _
    rw [hPword, hzero, zero_mul]
  obtain ⟨P₁, N₂, hsplit₁₂, hPclass, hNclass⟩ :=
    exists_local_words_standardTwoCycle_wordEvalPm
      (two_le_of_three_le hn₁) hn₂ γ₁ γ₂ hm₁₂ ρ₁₂ hP₁₂prod
  have hP₁₂factor :
      (P₁₂.map (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
        (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2))))).prod =
      (P₁.map (singleCycle n₁ (vertex hd) γ₁)).prod *
        (N₂.map (portedSingleCycle n₂
          (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂ (vertex hd (n₁ / 2)))).prod := by
    rw [hρ₁₂, listProd_ofFn_eq_wordEvalPm, wordEvalPm_twoBlockTuple,
      hsplit₁₂, LongJoin.blockProd_append,
      LongJoin.blockProd_old, LongJoin.blockProd_new]
  rw [hP₁₂factor] at hfactor₃
  obtain ⟨c₁₂, hc₁₂⟩ := exists_smul_twoCycle_localProduct hn₁ hn₂
    (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₁ γ₂ hv₁ hv₂ hentry₂
    P₁ N₂ hPclass hNclass
  rw [hc₁₂, smul_mul_assoc] at hfactor₃
  have hN₃left : mu F d (vertex hd 0)
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)) *
      (N₃.map (portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
        ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)))).prod ≠ 0 := by
    intro hzero
    exact hfactor₃ (by rw [hzero, smul_zero])
  have hN₃local := eq_identity_or_full_or_lens_of_left_mu_ported hn₃
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
    ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)) (vertex hd 0)
    hv₃ hentry₃ N₃ hN₃perm hN₃left
  have hPfactor :
      (P.map (threeCycleTuple (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k))
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃)).prod =
      (P₁.map (singleCycle n₁ (vertex hd) γ₁)).prod *
        (N₂.map (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
          (vertex hd (n₁ / 2)))).prod *
        (N₃.map (portedSingleCycle n₃ (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₃
          ((fun k => vertex hd (n₁ / 2 + 1 + k)) (n₂ / 2)))).prod := by
    rw [hρ, listProd_ofFn_eq_wordEvalPm, threeCycleTuple, wordEvalPm_twoBlockTuple,
      hsplit₃, LongJoin.blockProd_append, LongJoin.blockProd_old,
      LongJoin.blockProd_new, hρ₁₂, listProd_ofFn_eq_wordEvalPm,
      wordEvalPm_twoBlockTuple, hsplit₁₂, LongJoin.blockProd_append,
      LongJoin.blockProd_old, LongJoin.blockProd_new, mul_assoc]
  rw [hPfactor] at hfactor
  obtain ⟨c₁₂₃, hc₁₂₃⟩ := exists_smul_threeCycle_localProduct hn₁ hn₂ hn₃
    (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k))
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd) γ₁ γ₂ γ₃ hv₁ hv₂ hv₃
    hentry₂ hentry₃ P₁ N₂ N₃ hPclass hNclass hN₃local
  rw [hc₁₂₃, smul_mul_assoc] at hfactor
  have hN₄left : mu F d (vertex hd 0)
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2)) *
      (N.map (portedSingleCycle n₄
        (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₄
        (thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2)))).prod ≠ 0 := by
    intro hzero
    exact hfactor (by rw [hzero, smul_zero])
  have hN₄local := eq_identity_or_full_or_lens_of_left_mu_ported hn₄
    (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₄
    (thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2)) (vertex hd 0)
    hv₄ hentry₄ N hNperm hN₄left
  obtain ⟨p, hP₁, hchoiceP⟩ := exists_perm_cycleLensChoice_of_local_word hn₁ hPclass
  obtain ⟨q, hN₂, hchoiceQ⟩ := exists_perm_cycleLensChoice_of_local_word hn₂ hNclass
  obtain ⟨r, hN₃, hchoiceR⟩ := exists_perm_cycleLensChoice_of_local_word hn₃ hN₃local
  obtain ⟨s, hN₄, hchoiceS⟩ := exists_perm_cycleLensChoice_of_local_word hn₄ hN₄local
  have hρ₁₂eq : ρ₁₂ = alignedPerm p q :=
    eq_alignedPerm_of_ordered_split hsplit₁₂ hP₁ hN₂
  have hτ₃eq : τ₃ = r := by
    have hlists : List.ofFn τ₃ = List.ofFn r := hτ₃.symm.trans hN₃
    apply Equiv.ext
    exact congrFun (List.ofFn_injective hlists)
  have hρeq : ρ = alignedPerm ρ₁₂ τ₃ :=
    eq_alignedPerm_of_ordered_split hsplit₃ hρ₁₂ hτ₃
  have hτeq : τ = s := by
    have hlists : List.ofFn τ = List.ofFn s := hτ.symm.trans hN₄
    apply Equiv.ext
    exact congrFun (List.ofFn_injective hlists)
  have hσeq : σ = alignedPerm ρ τ := eq_alignedPerm_of_ordered_split hsplit hρ hτ
  refine ⟨p, q, r, s, ?_, hchoiceP, hchoiceQ, hchoiceR, hchoiceS⟩
  rw [hρ₁₂eq, hτ₃eq] at hρeq
  rw [hρeq, hτeq] at hσeq
  exact hσeq

end

end Zpd.PaperM2.FourCycleJoin

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The product of the four full local cycles. -/
def fourCycleFull {n₁ n₂ n₃ n₄ : ℕ} : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) :=
  alignedPerm (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
    (localFullCycle n₄)

/-- The four-cycle endpoint is not the identity when the first cycle is
nondegenerate. -/
lemma fourCycleFull_ne_one {n₁ n₂ n₃ n₄ : ℕ} (hn₁ : 3 ≤ n₁) :
    fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) ≠ 1 := by
  intro heq
  have heq' : alignedPerm (threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
      (localFullCycle n₄) = alignedPerm 1 1 := by
    rw [alignedPerm_one_one]
    exact heq
  have hpair : ((threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃),
      localFullCycle n₄) : Equiv.Perm (Fin (n₁ + n₂ + n₃)) ×
      Equiv.Perm (Fin n₄)) = (1, 1) := alignedPerm_injective heq'
  have hfull : threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) = 1 :=
    congrArg Prod.fst hpair
  exact threeCycleFull_ne_one (n₂ := n₂) (n₃ := n₃) hn₁ hfull

/-- **Four-block minimal-pair support exclusion.**  Every nonendpoint aligned
identity/full/lens choice has source coefficient zero. -/
theorem eq_zero_of_minimal_scalar_pair_fourCycle_aligned
    {n₁ n₂ n₃ n₄ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄) (α lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam 1 ≠ lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    {g₁ : Equiv.Perm (Fin n₁)} {g₂ : Equiv.Perm (Fin n₂)}
    {g₃ : Equiv.Perm (Fin n₃)} {g₄ : Equiv.Perm (Fin n₄)}
    (hchoice₁ : JoinDistance.CycleLensChoice (localFullCycle n₁) g₁)
    (hchoice₂ : JoinDistance.CycleLensChoice (localFullCycle n₂) g₂)
    (hchoice₃ : JoinDistance.CycleLensChoice (localFullCycle n₃) g₃)
    (hchoice₄ : JoinDistance.CycleLensChoice (localFullCycle n₄) g₄)
    (hnonid : alignedPerm (alignedPerm (alignedPerm g₁ g₂) g₃) g₄ ≠ 1)
    (hnonfull : alignedPerm (alignedPerm (alignedPerm g₁ g₂) g₃) g₄ ≠
      fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) :
    α (alignedPerm (alignedPerm (alignedPerm g₁ g₂) g₃) g₄) = 0 := by
  let e₁ : Fin n₁ ↪ Fin (n₁ + n₂) := leftLabelEmb
  let e₂ : Fin n₂ ↪ Fin (n₁ + n₂) := rightLabelEmb
  let e₁₂ : Fin (n₁ + n₂) ↪ Fin (n₁ + n₂ + n₃) := leftLabelEmb
  let e₃ : Fin n₃ ↪ Fin (n₁ + n₂ + n₃) := rightLabelEmb
  let eL : Fin (n₁ + n₂ + n₃) ↪ Fin (n₁ + n₂ + n₃ + n₄) := leftLabelEmb
  let e₄ : Fin n₄ ↪ Fin (n₁ + n₂ + n₃ + n₄) := rightLabelEmb
  let c₁ : Equiv.Perm (Fin n₁) := localFullCycle n₁
  let c₂ : Equiv.Perm (Fin n₂) := localFullCycle n₂
  let c₃ : Equiv.Perm (Fin n₃) := localFullCycle n₃
  let c₄ : Equiv.Perm (Fin n₄) := localFullCycle n₄
  let L : List (Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) ×
      Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄))) :=
    [(liftPerm eL (liftPerm e₁₂ (liftPerm e₁ c₁)),
        liftPerm eL (liftPerm e₁₂ (liftPerm e₁ g₁))),
      (liftPerm eL (liftPerm e₁₂ (liftPerm e₂ c₂)),
        liftPerm eL (liftPerm e₁₂ (liftPerm e₂ g₂))),
      (liftPerm eL (liftPerm e₃ c₃), liftPerm eL (liftPerm e₃ g₃)),
      (liftPerm e₄ c₄, liftPerm e₄ g₄)]
  have hcycle : ∀ p ∈ L, p.1.IsCycle := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact liftPerm_isCycle _ (liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₁))))
    · exact liftPerm_isCycle _ (liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₂))))
    · exact liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₃)))
    · exact liftPerm_isCycle _ (localFullCycle_isCycle (two_le_of_three_le hn₄))
  have hchoice : ∀ p ∈ L, JoinDistance.CycleLensChoice p.1 p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _
        (liftPerm_cycleLensChoice _ hchoice₁))
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _
        (liftPerm_cycleLensChoice _ hchoice₂))
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _ hchoice₃)
    · exact liftPerm_cycleLensChoice _ hchoice₄
  have hdisjoint : L.Pairwise fun p q => Equiv.Perm.Disjoint p.1 q.1 := by
    dsimp only [L]
    rw [List.pairwise_cons]
    constructor
    · intro p hp
      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · apply liftPerm_disjoint_of_disjoint
        apply liftPerm_disjoint_of_disjoint
        exact liftPerm_disjoint_of_forall_notMem e₁ e₂
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
      · apply liftPerm_disjoint_of_disjoint
        exact liftPerm_disjoint_of_forall_notMem e₁₂ e₃
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
      · exact liftPerm_disjoint_of_forall_notMem eL e₄
          (fun z hz => notMem_rightRange_of_leftRange hz) _ _
    · rw [List.pairwise_cons]
      constructor
      · intro p hp
        rw [List.mem_cons, List.mem_singleton] at hp
        rcases hp with rfl | rfl
        · apply liftPerm_disjoint_of_disjoint
          exact liftPerm_disjoint_of_forall_notMem e₁₂ e₃
            (fun z hz => notMem_rightRange_of_leftRange hz) _ _
        · exact liftPerm_disjoint_of_forall_notMem eL e₄
            (fun z hz => notMem_rightRange_of_leftRange hz) _ _
      · rw [List.pairwise_cons]
        constructor
        · intro p hp
          rw [List.mem_singleton] at hp
          subst p
          exact liftPerm_disjoint_of_forall_notMem eL e₄
            (fun z hz => notMem_rightRange_of_leftRange hz) _ _
        · exact List.pairwise_singleton _ _
  have hfst : (L.map Prod.fst).prod =
      fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) := by
    dsimp only [L, fourCycleFull, threeCycleFull, twoCycleFull]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [eL, e₁₂, e₁, e₂, e₃, e₄, c₁, c₂, c₃, c₄]
    simp only [alignedPerm_eq_lift_mul, liftPerm_mul, mul_assoc]
  have hsnd : (L.map Prod.snd).prod =
      alignedPerm (alignedPerm (alignedPerm g₁ g₂) g₃) g₄ := by
    dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [eL, e₁₂, e₁, e₂, e₃, e₄]
    simp only [alignedPerm_eq_lift_mul, liftPerm_mul, mul_assoc]
  have hδfull : α (L.map Prod.fst).prod ≠ 0 := by
    rw [hfst]
    exact hαfull
  have hstL : lam 1 ≠ lam (L.map Prod.fst).prod := by
    rw [hfst]
    exact hst
  have hminL : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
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

/-- Every nonendpoint word with nonzero four-cycle evaluation has coefficient
zero for a closest unequal-scalar pair. -/
theorem eq_zero_of_minimal_scalar_pair_standardFourCycle_word
    {n₁ n₂ n₃ n₄ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄) (hd : 0 < d)
    (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3) (γ₁ γ₂ γ₃ γ₄ : F)
    (α lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam 1 ≠ lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))
    (hσid : σ ≠ 1)
    (hσfull : σ ≠ fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄))
    (hprod : wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ
      (standardFourCycleTuple (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)
        hd γ₁ γ₂ γ₃ γ₄) ≠ 0) :
    α σ = 0 := by
  obtain ⟨p, q, r, s, hσ, hchoiceP, hchoiceQ, hchoiceR, hchoiceS⟩ :=
    exists_aligned_cycles_of_standardFourCycle_wordEval_ne_zero
      hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ γ₁ γ₂ γ₃ γ₄ σ hprod
  have hnonid : alignedPerm (alignedPerm (alignedPerm p q) r) s ≠ 1 := by
    rw [← hσ]
    exact hσid
  have hnonfull : alignedPerm (alignedPerm (alignedPerm p q) r) s ≠
      fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) := by
    rw [← hσ]
    exact hσfull
  rw [hσ]
  exact eq_zero_of_minimal_scalar_pair_fourCycle_aligned
    hn₁ hn₂ hn₃ hn₄ α lam hαid hαfull hst hmin
    hchoiceP hchoiceQ hchoiceR hchoiceS hnonid hnonfull

end

end Zpd.PaperM2.FourCycleJoin

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- Identity evaluation of the recursively joined four-cycle tuple. -/
theorem wordEvalPm_fourCycle_aligned_identity {n₁ n₂ n₃ n₄ d : ℕ}
    (v₁ v₂ v₃ v₄ : ℕ → Fin d) (γ₁ γ₂ γ₃ γ₄ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hv₄ : Set.InjOn v₄ (Set.Iic (n₄ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (hentry₄ : v₃ (n₃ / 2) ∉ cycleVertices n₄ v₄) :
    wordEvalPm F (n₁ + n₂ + n₃ + n₄) d
      (alignedPerm (alignedPerm (alignedPerm (1 : Equiv.Perm (Fin n₁))
        (1 : Equiv.Perm (Fin n₂))) (1 : Equiv.Perm (Fin n₃)))
        (1 : Equiv.Perm (Fin n₄)))
      (fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄) =
      mu F d (v₁ 0) (v₄ (n₄ / 2)) := by
  have hN : List.ofFn (1 : Equiv.Perm (Fin n₄)) =
      identityLabels n₄ (two_le_of_three_le hn₄) :=
    (identityLabels_eq_ofFn (two_le_of_three_le hn₄)).symm
  unfold fourCycleTuple
  rw [wordEvalPm_alignedPerm, listProd_ofFn_eq_wordEvalPm,
    wordEvalPm_threeCycle_aligned_identity v₁ v₂ v₃ γ₁ γ₂ γ₃
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃,
    hN, left_mu_identityLabels_ported v₄ γ₄ (v₃ (n₃ / 2)) (v₁ 0)
      hn₄ hv₄ hentry₄]

/-- Full-cycle evaluation of the four-cycle tuple: all four block parameters
multiply. -/
theorem wordEvalPm_fourCycle_aligned_full {n₁ n₂ n₃ n₄ d : ℕ}
    (v₁ v₂ v₃ v₄ : ℕ → Fin d) (γ₁ γ₂ γ₃ γ₄ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hv₄ : Set.InjOn v₄ (Set.Iic (n₄ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (hentry₄ : v₃ (n₃ / 2) ∉ cycleVertices n₄ v₄) :
    wordEvalPm F (n₁ + n₂ + n₃ + n₄) d
      (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄))
      (fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄) =
      (γ₁ * γ₂ * γ₃ * γ₄) • mu F d (v₁ 0) (v₄ (n₄ / 2)) := by
  have hN : List.ofFn (localFullCycle n₄) =
      fullLabels n₄ (two_le_of_three_le hn₄) :=
    (fullLabels_eq_ofFn (two_le_of_three_le hn₄)).symm
  unfold fourCycleFull fourCycleTuple
  rw [wordEvalPm_alignedPerm, listProd_ofFn_eq_wordEvalPm,
    wordEvalPm_threeCycle_aligned_full v₁ v₂ v₃ γ₁ γ₂ γ₃
      hn₁ hn₂ hn₃ hv₁ hv₂ hv₃ hentry₂ hentry₃,
    smul_mul_assoc, hN, left_mu_fullLabels_ported v₄ γ₄ (v₃ (n₃ / 2)) (v₁ 0)
      hn₄ hv₄ hentry₄, smul_smul]

/-- After all nonendpoint coefficients are killed, the four-cycle tuple has
only its identity and full-cycle contributions. -/
theorem evalPm_fourCycle_eq_endpoints {n₁ n₂ n₃ n₄ d : ℕ}
    (v₁ v₂ v₃ v₄ : ℕ → Fin d) (γ₁ γ₂ γ₃ γ₄ : F)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hv₄ : Set.InjOn v₄ (Set.Iic (n₄ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (hentry₄ : v₃ (n₃ / 2) ∉ cycleVertices n₄ v₄)
    (δ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hzero : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)), σ ≠ 1 →
      σ ≠ fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) →
      wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ
        (fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄) ≠ 0 → δ σ = 0) :
    evalPm F (n₁ + n₂ + n₃ + n₄) d δ (fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄) =
      (δ 1 + δ (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) *
        (γ₁ * γ₂ * γ₃ * γ₄)) • mu F d (v₁ 0) (v₄ (n₄ / 2)) := by
  let T : Fin (n₁ + n₂ + n₃ + n₄) → Matrix (Fin d) (Fin d) F :=
    fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
  have hidfull : (1 : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄))) ≠
      fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) :=
    (fourCycleFull_ne_one (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) hn₁).symm
  have hsub : ({1, fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)} :
      Finset (Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)} :
          Finset (Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))),
          δ σ • wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ T) =
        ∑ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
          δ σ • wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ T :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 _)
      have hσfull : σ ≠ fourCycleFull
          (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hprod : wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ T = 0
      · rw [hprod, smul_zero]
      · rw [hzero σ hσid hσfull hprod, zero_smul])
  have hidEval : wordEvalPm F (n₁ + n₂ + n₃ + n₄) d 1 T =
      mu F d (v₁ 0) (v₄ (n₄ / 2)) := by
    dsimp only [T]
    rw [← alignedPerm_one_one, ← alignedPerm_one_one, ← alignedPerm_one_one]
    exact wordEvalPm_fourCycle_aligned_identity v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
      hn₁ hn₂ hn₃ hn₄ hv₁ hv₂ hv₃ hv₄ hentry₂ hentry₃ hentry₄
  have hfullEval : wordEvalPm F (n₁ + n₂ + n₃ + n₄) d
      (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) T =
      (γ₁ * γ₂ * γ₃ * γ₄) • mu F d (v₁ 0) (v₄ (n₄ / 2)) := by
    dsimp only [T]
    exact wordEvalPm_fourCycle_aligned_full v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
      hn₁ hn₂ hn₃ hn₄ hv₁ hv₂ hv₃ hv₄ hentry₂ hentry₃ hentry₄
  rw [evalPm, ← hsum, Finset.sum_pair hidfull, hidEval, hfullEval,
    smul_smul, ← add_smul]

/-- Zero-locus inclusion synchronizes the identity and full-cycle scalars once
all other words with nonzero four-cycle evaluation have coefficient zero. -/
theorem lam_eq_of_zeroLocus_fourCycle {n₁ n₂ n₃ n₄ d : ℕ}
    (v₁ v₂ v₃ v₄ : ℕ → Fin d)
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hv₃ : Set.InjOn v₃ (Set.Iic (n₃ / 2)))
    (hv₄ : Set.InjOn v₄ (Set.Iic (n₄ / 2)))
    (hentry₂ : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (hentry₃ : v₂ (n₂ / 2) ∉ cycleVertices n₃ v₃)
    (hentry₄ : v₃ (n₃ / 2) ∉ cycleVertices n₄ v₄)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hzero : ∀ (γ₁ γ₂ γ₃ γ₄ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄))),
      σ ≠ 1 → σ ≠ fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) →
      wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ
        (fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄) ≠ 0 → α σ = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆ ZPm F (n₁ + n₂ + n₃ + n₄) d β) :
    lam 1 = lam (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) := by
  let γ₁ : F := 1
  let γ₂ : F := 1
  let γ₃ : F := 1
  let γ₄ : F := -(α 1 / α (fourCycleFull
    (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
  let T : Fin (n₁ + n₂ + n₃ + n₄) → Matrix (Fin d) (Fin d) F :=
    fourCycleTuple v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
  have hscalarα : α 1 + α (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) *
      (γ₁ * γ₂ * γ₃ * γ₄) = 0 := by
    dsimp only [γ₁, γ₂, γ₃, γ₄]
    field_simp [hαfull]
    ring
  have hαzero : evalPm F (n₁ + n₂ + n₃ + n₄) d α T = 0 := by
    rw [evalPm_fourCycle_eq_endpoints v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
      hn₁ hn₂ hn₃ hn₄ hv₁ hv₂ hv₃ hv₄ hentry₂ hentry₃ hentry₄ α
      (hzero γ₁ γ₂ γ₃ γ₄), hscalarα, zero_smul]
  have hβzero : evalPm F (n₁ + n₂ + n₃ + n₄) d β T = 0 := hZ hαzero
  have hzeroβ : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)), σ ≠ 1 →
      σ ≠ fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) →
      wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ T ≠ 0 → β σ = 0 := by
    intro σ hσid hσfull hprod
    rw [hβ σ, hzero γ₁ γ₂ γ₃ γ₄ σ hσid hσfull hprod, mul_zero]
  rw [evalPm_fourCycle_eq_endpoints v₁ v₂ v₃ v₄ γ₁ γ₂ γ₃ γ₄
    hn₁ hn₂ hn₃ hn₄ hv₁ hv₂ hv₃ hv₄ hentry₂ hentry₃ hentry₄ β hzeroβ] at hβzero
  have hscalarβ : β 1 + β (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) *
      (γ₁ * γ₂ * γ₃ * γ₄) = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄))]
    at hscalarβ
  have hfactor : (lam 1 - lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄))) *
      (α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) *
        (γ₁ * γ₂ * γ₃ * γ₄)) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) *
      (γ₁ * γ₂ * γ₃ * γ₄) ≠ 0 := by
    intro hzeroFactor
    have hsum : α 1 = 0 := by
      rw [hzeroFactor, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-- **Four nondegenerate cycles, exact vertex budget.**  A closest
unequal-scalar identity/full-four-cycle pair is impossible whenever the old
prefix is in the source range and the fourth fresh interval fits. -/
theorem false_of_minimal_scalar_pair_standardFourCycle_exactDistance
    {n₁ n₂ n₃ n₄ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄) (hd : 0 < d)
    (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam 1 ≠ lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆ ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hterminal₃ : threeCycleTerminal n₁ n₂ n₃ < d :=
    threeCycleTerminal_lt_of_fourCycleTerminal hterminal
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := by
    apply vertex_injOn hd
    unfold fourCycleTerminal threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    unfold fourCycleTerminal threeCycleTerminal activeTerminal at hterminal
    omega; done
  have hv₃ : Set.InjOn (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      (Set.Iic (n₃ / 2)) := by
    apply vertex_shift_injOn hd
    exact hterminal₃
  have hv₄ : Set.InjOn (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)
      (Set.Iic (n₄ / 2)) := by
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
    exact thirdEntry_notMem_cycleVertices (n₃ := n₃) hd hterminal₃
  have hentry₄ : thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2) ∉
      cycleVertices n₄ (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) := by
    have heq : thirdVertex (n₁ := n₁) (n₂ := n₂) hd (n₃ / 2) =
        fourthEntry (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd := by
      unfold fourthEntry thirdVertex threeCycleTerminal
      congr 2
    rw [heq]
    exact fourthEntry_notMem_cycleVertices (n₄ := n₄) hd hterminal
  have hzero : ∀ (γ₁ γ₂ γ₃ γ₄ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄))),
      σ ≠ 1 → σ ≠ fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) →
      wordEvalPm F (n₁ + n₂ + n₃ + n₄) d σ
        (fourCycleTuple (vertex hd) (fun k => vertex hd (n₁ / 2 + 1 + k))
          (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
          (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd) γ₁ γ₂ γ₃ γ₄) ≠ 0 →
      α σ = 0 := by
    intro γ₁ γ₂ γ₃ γ₄ σ hσid hσfull hprod
    apply eq_zero_of_minimal_scalar_pair_standardFourCycle_word
      hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ γ₁ γ₂ γ₃ γ₄ α lam hαid hαfull hst hmin
        σ hσid hσfull
    rw [standardFourCycleTuple]
    exact hprod
  have hsame : lam 1 = lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) :=
    lam_eq_of_zeroLocus_fourCycle (vertex hd)
      (fun k => vertex hd (n₁ / 2 + 1 + k))
      (thirdVertex (n₁ := n₁) (n₂ := n₂) hd)
      (fourthVertex (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hd)
      hn₁ hn₂ hn₃ hn₄ hv₁ hv₂ hv₃ hv₄ hentry₂ hentry₃ hentry₄
      α β lam hαid hαfull hzero hβ hZ
  exact hst hsame

/-- **Four-cycle exclusion under a uniform stronger source inequality.**  The
three extra units guarantee every fresh vertex interval in all parities. -/
theorem false_of_minimal_scalar_pair_standardFourCycle_of_sourceRange
    {n₁ n₂ n₃ n₄ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄) (hm : n₁ + n₂ + n₃ + n₄ + 3 < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam 1 ≠ lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆ ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hsum : 12 ≤ n₁ + n₂ + n₃ + n₄ := by omega; done
  have hd : 0 < d := by omega; done
  have hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d :=
    fourCycleTerminal_lt_of_sourceRange hm
  have hm₁₂ : n₁ + n₂ < 2 * d - 3 := by omega; done
  exact false_of_minimal_scalar_pair_standardFourCycle_exactDistance
    hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ α β lam hαid hαfull hst hmin hβ hZ

/-- For four odd cycle lengths, the literal source inequality already gives
the exact four-interval vertex budget. -/
lemma fourCycleTerminal_lt_of_sourceRange_of_odd {n₁ n₂ n₃ n₄ d : ℕ}
    (hodd₁ : n₁ % 2 = 1) (hodd₂ : n₂ % 2 = 1)
    (hodd₃ : n₃ % 2 = 1) (hodd₄ : n₄ % 2 = 1)
    (hm : n₁ + n₂ + n₃ + n₄ < 2 * d - 3) :
    fourCycleTerminal n₁ n₂ n₃ n₄ < d := by
  unfold fourCycleTerminal threeCycleTerminal activeTerminal
  omega; done

/-- **Four nondegenerate odd cycles in the literal source range.**  No extra
vertex-budget or conditional existence premise remains in this corollary. -/
theorem false_of_minimal_scalar_pair_standardFourCycle_of_sourceRange_of_odd
    {n₁ n₂ n₃ n₄ d : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hn₄ : 3 ≤ n₄)
    (hodd₁ : n₁ % 2 = 1) (hodd₂ : n₂ % 2 = 1)
    (hodd₃ : n₃ % 2 = 1) (hodd₄ : n₄ % 2 = 1)
    (hm : n₁ + n₂ + n₃ + n₄ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam 1 ≠ lam (fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆ ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hsum : 12 ≤ n₁ + n₂ + n₃ + n₄ := by omega; done
  have hd : 0 < d := by omega; done
  have hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d :=
    fourCycleTerminal_lt_of_sourceRange_of_odd hodd₁ hodd₂ hodd₃ hodd₄ hm
  have hm₁₂ : n₁ + n₂ < 2 * d - 3 := by omega; done
  exact false_of_minimal_scalar_pair_standardFourCycle_exactDistance
    hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ α β lam hαid hαfull hst hmin hβ hZ

end

end Zpd.PaperM2.FourCycleJoin

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.SourceLeftTransport
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- **Arbitrary-first-endpoint four-cycle exclusion.**  Left translation turns
the canonical identity/full pair into `ψ` and `ψ * fourCycleFull`, while
preserving the zero-locus inclusion and every closest-pair hypothesis. -/
theorem false_of_minimal_scalar_pair_leftFourCycle_exactDistance
    {n₁ n₂ n₃ n₄ d : ℕ} (ψ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hd : 0 < d) (hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionDistance ψ (ψ * fourCycleFull
          (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
        JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆ ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hbase : IdentityFullExclusion (F := F) (d := d)
      (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) := by
    intro a b l haId haFull hst' hmin' hβ' hZ'
    apply false_of_minimal_scalar_pair_standardFourCycle_exactDistance
      hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ a b l haId haFull hst' _ hβ' hZ'
    intro π₁ π₂ hπ₁ hπ₂ hl
    have hpair := hmin' π₁ π₂ hπ₁ hπ₂ hl
    rw [transpositionDistance_one] at hpair
    exact hpair
  exact identityFullExclusion_leftTranslate ψ
    (fourCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄))
    hbase α β lam hασ hατ hst hmin hβ hZ

end

end Zpd.PaperM2.FourCycleJoin

namespace Zpd.PaperM2.FourCycleJoin

open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.TwoCycleJoin

/-- The uniform `+3` source inequality is sharp among integer offsets: with
four four-cycles at `d = 11`, the weaker `+2` inequality holds while the fourth
terminal vertex equals the matrix dimension.  This is only a vertex-budget
obstruction, not a counterexample to the source theorem. -/
lemma four_four_four_four_plusTwo_vertex_obstruction :
    4 + 4 + 4 + 4 + 2 < 2 * 11 - 3 ∧
      ¬ fourCycleTerminal 4 4 4 4 < 11 := by
  constructor
  · norm_num; done
  · norm_num [fourCycleTerminal, threeCycleTerminal, TwoCycleFixedTail.activeTerminal]; done

end Zpd.PaperM2.FourCycleJoin
