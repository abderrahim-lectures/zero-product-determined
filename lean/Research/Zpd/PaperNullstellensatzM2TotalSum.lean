import Mathlib

set_option linter.unusedSectionVars false

/-!
# Total-sum reduction for the partition-pencil lemma (`thm:source`)

This is the generic block-sum reduction used in the staircase-partition route to
`Zpd.PaperM2.paper_thm_source_statement`.  It is independent of matrix
evaluations: if a family of partition block-sum maps sends `g` to scalar
multiples of `f` and every point is a singleton block for some map, then any
nontrivial pair of total sums forces a global scalar proportionality.  In the
source range this reduces the remaining combinatorial partition lemma to the
both-total-sums-zero case.

Generic finite-type lemma: if a family of block-sum maps `blockSum (k i)`
sends `g` to scalar multiples of `f`, and every point `x` is a singleton block
for at least one partition `k i`, then any nontrivial pair of total sums
(`∑ f`, `∑ g`) forces `g` to be a global scalar multiple of `f`.

Specialised to the staircase partition maps of `thm:source` (taking the
coefficient-sum pair of `f` and `g`), this shows that any counterexample to
the partition lemma must have both coefficient sums equal to zero.
-/

open scoped BigOperators

namespace Zpd.PaperM2.PartitionSum

section Generic

variable {F : Type*} [Field F]
variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype Y]

/-- Sum of `f` over the block of `k` with value `b`. -/
noncomputable def blockSum (k : X → Y) (f : X → F) (b : Y) : F :=
  ∑ x : X, if k x = b then f x else 0

lemma blockSum_self_singleton (k : X → Y) (f : X → F) (x : X)
    (hx : ∀ x' : X, k x' = k x → x' = x) :
    blockSum k f (k x) = f x := by
  classical
  unfold blockSum
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
  · intro x' _ hne
    have hk : k x' ≠ k x := fun h => hne (hx x' h)
    simp [hk]
  · intro hx'
    exact absurd (Finset.mem_univ x) hx'

lemma sum_blockSum (k : X → Y) (f : X → F) :
    ∑ b : Y, blockSum k f b = ∑ x : X, f x := by
  classical
  unfold blockSum
  calc
    ∑ b : Y, ∑ x : X, (if k x = b then f x else 0)
        = ∑ x : X, ∑ b : Y, (if k x = b then f x else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ x : X, f x := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [Finset.sum_eq_single (k x)]
          · simp only [↓reduceIte]
          · intro b _ hb
            simp [Ne.symm hb]
          · intro hb
            exact absurd (Finset.mem_univ (k x)) hb

/-- Abstract total-sum lemma. -/
theorem proportional_of_blockSum_of_total_ne_zero
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ι → X → Y) (f g : X → F)
    (hprop : ∀ i : ι, ∃ lam : F, ∀ b : Y,
      blockSum (k i) g b = lam * blockSum (k i) f b)
    (hsingle : ∀ x : X, ∃ i : ι, ∀ x' : X, k i x' = k i x → x' = x)
    (hsum : (∑ x : X, f x, ∑ x : X, g x) ≠ (0, 0)) :
    ∃ lam : F, g = lam • f := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  by_cases hf : (∑ x : X, f x) = 0
  · have hsg : (∑ x : X, g x) = 0 := by
      obtain ⟨lam0, hlam0⟩ := hprop i0
      calc
        ∑ x : X, g x = ∑ b : Y, blockSum (k i0) g b :=
          (sum_blockSum (k i0) g).symm
        _ = ∑ b : Y, lam0 * blockSum (k i0) f b := by
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [hlam0 b]
        _ = lam0 * ∑ b : Y, blockSum (k i0) f b := by
          rw [Finset.mul_sum]
        _ = lam0 * ∑ x : X, f x := by rw [sum_blockSum]
        _ = 0 := by simp [hf]
    exact absurd (by simp [hf, hsg]) hsum
  · let lam : F := (∑ x : X, g x) / (∑ x : X, f x)
    have hprop_lam : ∀ (i : ι) (l : F),
        (∀ b : Y, blockSum (k i) g b = l * blockSum (k i) f b) →
        l = lam := by
      intro i l hl
      have hsg : (∑ x : X, g x) = l * ∑ x : X, f x := by
        calc
          ∑ x : X, g x = ∑ b : Y, blockSum (k i) g b :=
            (sum_blockSum (k i) g).symm
          _ = ∑ b : Y, l * blockSum (k i) f b := by
            refine Finset.sum_congr rfl ?_
            intro b _
            rw [hl b]
          _ = l * ∑ b : Y, blockSum (k i) f b := by
            rw [Finset.mul_sum]
          _ = l * ∑ x : X, f x := by rw [sum_blockSum]
      rw [eq_div_iff hf]
      exact hsg.symm
    refine ⟨lam, ?_⟩
    funext x
    obtain ⟨i, hi⟩ := hsingle x
    obtain ⟨l, hl⟩ := hprop i
    have hli : l = lam := hprop_lam i l hl
    have hfx : blockSum (k i) f (k i x) = f x :=
      blockSum_self_singleton (k i) f x hi
    have hgx : blockSum (k i) g (k i x) = g x :=
      blockSum_self_singleton (k i) g x hi
    calc
      g x = blockSum (k i) g (k i x) := hgx.symm
      _ = l * blockSum (k i) f (k i x) := hl (k i x)
      _ = lam * f x := by rw [hfx, hli]
      _ = (lam • f) x := by simp [smul_eq_mul]

end Generic

end PartitionSum
