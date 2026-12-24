import Mathlib
import Research.Zpd.NonunitalBase

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false

namespace ZpdPapers

section RankLemmas

variable (K : Type*) [Field K] (d : ℕ)

/-- Rank of a sum of `m` outer products is at most `m`. -/
lemma rank_sum_outer_le (m : ℕ)
    (u v : Fin m → Fin d → K) :
    (∑ j : Fin m, outerMatrix K d (u j) (v j)).rank ≤ m := by
  let U : Matrix (Fin d) (Fin m) K := Matrix.of fun i j => u j i
  let V : Matrix (Fin m) (Fin d) K := Matrix.of fun j k => v j k
  have hM : (∑ j : Fin m, outerMatrix K d (u j) (v j)) = U * V := by
    ext i k
    simp [Matrix.mul_apply, outerMatrix, U, V, Finset.sum_apply]
  rw [hM]
  calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_width U
    _ = m := Fintype.card_fin m

/-- Lemma `lem:rank` of the first paper. -/
theorem lemma_rank {T : Matrix (Fin d) (Fin d) K}
    (hT : T ∈ K0Submodule K d) (hr : T.rank ≤ d - 1) :
    T ∈ strictUpperSubmodule K d := by
  rcases hT with ⟨lam, U, hU, rfl⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst d
    intro i
    exact Fin.elim0 i
  · by_cases hlam : lam = 0
    · subst lam
      simpa using hU
    · exfalso
      have htri : (lam • (1 : Matrix (Fin d) (Fin d) K) + U).IsUpperTriangular := by
        intro i j hij
        have hji : j ≤ i := le_of_lt hij
        have hne : i ≠ j := ne_of_gt hij
        simp [hU i j hji, Matrix.one_apply, hne]
      have hdet : (lam • (1 : Matrix (Fin d) (Fin d) K) + U).det = lam ^ d := by
        rw [Matrix.det_of_isUpperTriangular htri]
        have hdiag : ∀ i : Fin d,
            (lam • (1 : Matrix (Fin d) (Fin d) K) + U) i i = lam := by
          intro i
          simp [hU i i le_rfl]
        simp [hdiag]
      have hdet0 : (lam • (1 : Matrix (Fin d) (Fin d) K) + U).det ≠ 0 := by
        rw [hdet]
        exact pow_ne_zero d hlam
      have hrank : (lam • (1 : Matrix (Fin d) (Fin d) K) + U).rank = d := by
        rw [Matrix.rank_of_det_ne_zero hdet0, Fintype.card_fin]
      rw [hrank] at hr
      exact (not_le_of_gt (Nat.sub_lt hdpos (by norm_num : 0 < 1))) hr

/-- Diagonal entries of a matrix in `K_0` of rank at most `d - 1` vanish. -/
lemma lemma_rank_diag {T : Matrix (Fin d) (Fin d) K}
    (hT : T ∈ K0Submodule K d) (hr : T.rank ≤ d - 1) (i : Fin d) :
    T i i = 0 :=
  lemma_rank K d hT hr i i le_rfl

end RankLemmas

end ZpdPapers
