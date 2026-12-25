import Research.Zpd.AffineRankA4Statements
import Research.Zpd.MinimalNonunitalMatrixSpace

/-!
# Theorem `thm:affine-rank-bound` for `zpd-affine-rank-a4.tex`

This module proves the faithful statement
`ZpdPaperAudit.Statement_thm_affine_rank_bound`: for a field `K` and
`s ≤ min m n`, the maximal affine dimension of an affine subspace of
`K^{m×n}` consisting of matrices of rank at least `s` is
`m n - s(s+1)/2`.

The upper bound is `ZpdMinimalRubei.rubei_affine_rank_upper` (de Seguins
Pazzis' generalized Gerstenhaber argument, proved in
`MinimalNonunitalMatrixSpace.lean`), and the lower bound is the explicit
unipotent triangular affine flat supplied by
`Zpd.PaperMinimalNonunital.rubei_lower_bound`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-- Rewrite the binomial coefficient `C(s+1,2)` in the paper's form
`s(s+1)/2`. -/
lemma choose_succ_two_eq (s : ℕ) : Nat.choose (s + 1) 2 = s * (s + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Membership form of the supremum bound for sets of natural numbers. -/
private lemma nat_le_sSup_of_mem {s : Set ℕ} {a : ℕ} (ha : a ∈ s) (hbdd : BddAbove s) :
    a ≤ sSup s :=
  le_csSup hbdd ha

/-- Upper-bound form of the supremum for sets of natural numbers. -/
private lemma nat_sSup_le {s : Set ℕ} {n : ℕ} (hn : ∀ a ∈ s, a ≤ n) : sSup s ≤ n := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne hn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le n

/-- The set of admissible affine dimensions is bounded above by the ambient
dimension `m n`. -/
private lemma maxAffineRankGe_bddAbove (m n s : ℕ) :
    BddAbove {d : ℕ |
      ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
        (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
          (∀ A ∈ S, s ≤ A.rank) ∧
          Module.finrank K S.direction = d} := by
  rw [bddAbove_def]
  refine ⟨Module.finrank K (Matrix (Fin m) (Fin n) K), ?_⟩
  rintro d ⟨S, -, -, rfl⟩
  exact Submodule.finrank_le S.direction

/-- Theorem `thm:affine-rank-bound` (Rubei 2024, Theorem 9; de Seguins
Pazzis 2011): the maximal affine dimension of an affine subspace of
`K^{m×n}` whose matrices all have rank at least `s` is
`m n - s(s+1)/2`. -/
theorem paper_thm_affine_rank_bound :
    Statement_thm_affine_rank_bound (K := K) := by
  intro m n s hs
  unfold maxAffineRankGe
  apply le_antisymm
  · -- Upper bound: every admissible affine subspace has dimension at most
    -- `m n - C(s+1,2)`.
    apply nat_sSup_le
    intro d hd
    obtain ⟨S, hne, hrank, rfl⟩ := hd
    have hb := ZpdMinimalRubei.rubei_affine_rank_upper (K := K) hs S hne hrank
    rw [choose_succ_two_eq s] at hb
    exact hb
  · -- Lower bound: the bound is attained by an explicit affine flat.
    obtain ⟨S, hne, hrank, hdim⟩ :=
      Zpd.PaperMinimalNonunital.rubei_lower_bound (K := K) m n s hs
    have hmem : Module.finrank K S.direction ∈
        {d : ℕ |
          ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
            (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
              (∀ A ∈ S, s ≤ A.rank) ∧
              Module.finrank K S.direction = d} :=
      ⟨S, hne, hrank, rfl⟩
    have hle := nat_le_sSup_of_mem hmem (maxAffineRankGe_bddAbove (K := K) m n s)
    rw [hdim, choose_succ_two_eq s] at hle
    exact hle

/-- Upper bound extracted from `paper_thm_affine_rank_bound`: an affine
subspace of `m × n` matrices all of whose members have rank at least `s`
has direction dimension at most `m n - s(s+1)/2`. -/
theorem finrank_direction_le_of_rank_ge {m n s : ℕ} (hs : s ≤ min m n)
    (S : AffineSubspace K (Matrix (Fin m) (Fin n) K))
    (hne : (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty)
    (hrank : ∀ A ∈ S, s ≤ A.rank) :
    Module.finrank K S.direction ≤ m * n - s * (s + 1) / 2 := by
  have hmem : Module.finrank K S.direction ∈
      {d : ℕ |
        ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
          (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
            (∀ A ∈ S, s ≤ A.rank) ∧
            Module.finrank K S.direction = d} :=
    ⟨S, hne, hrank, rfl⟩
  have hle := nat_le_sSup_of_mem hmem (maxAffineRankGe_bddAbove (K := K) m n s)
  change Module.finrank K S.direction ≤ maxAffineRankGe K m n s at hle
  rw [paper_thm_affine_rank_bound (K := K) m n s hs] at hle
  exact hle

end ZpdPaperAudit
