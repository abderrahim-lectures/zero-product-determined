import Research.Zpd.AffineRankA5
import Research.Zpd.MinimalNonunitalMatrixSpace

/-!
# Theorem `thm:affine-rank-bound` for `zpd-affine-rank-a5.tex`

This module formalizes the affine rank bound quoted as Theorem 9 of
Rubei (2024) (originally de Seguins Pazzis, *On the matrices of given rank
in a large subspace*, Linear Algebra Appl. 435 (2011), 147–151):

> Let `s, m, n ∈ ℕ` with `s ≤ min m n`, and let `K` be a field.  The maximal
> dimension of an affine subspace `S` in `K^{m×n}` such that `rk(A) ≥ s` for
> every `A ∈ S` is `mn - C(s+1, 2)`.

The upper bound is already available as
`ZpdMinimalRubei.rubei_affine_rank_upper` and the lower bound (explicit
unipotent triangular affine space) as `Zpd.PaperMinimalNonunital.rubei_lower_bound`.
Here we transport both from Mathlib's `AffineSubspace` to the project's
`AffSub` structure and package the `sSup` definition `MaxAffineMatRankAvoid`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffine.A5

variable {K : Type*} [Field K]

/-! ## Bridging `AffSub` and Mathlib's `AffineSubspace` -/

/-- The Mathlib affine subspace associated with an `AffSub`: same base point
and same direction. -/
noncomputable def affSubToAffineSubspace {V : Type*} [AddCommGroup V] [Module K V]
    (S : AffSub K V) : AffineSubspace K V :=
  AffineSubspace.mk' S.pt S.dir

@[simp]
lemma affSubToAffineSubspace_direction {V : Type*} [AddCommGroup V] [Module K V]
    (S : AffSub K V) :
    (affSubToAffineSubspace S).direction = S.dir :=
  AffineSubspace.direction_mk' S.pt S.dir

lemma mem_affSubToAffineSubspace_iff {V : Type*} [AddCommGroup V] [Module K V]
    (S : AffSub K V) (x : V) :
    x ∈ affSubToAffineSubspace S ↔ x ∈ S.carrier := by
  rw [affSubToAffineSubspace, AffineSubspace.mem_mk']
  rfl

lemma affSubToAffineSubspace_nonempty {V : Type*} [AddCommGroup V] [Module K V]
    (S : AffSub K V) :
    ((affSubToAffineSubspace S : Set V)).Nonempty :=
  ⟨S.pt, AffineSubspace.self_mem_mk' S.pt S.dir⟩

/-! ## Upper bound for `AffSub` -/

/-- Every affine subspace of `m × n` matrices over `K` whose elements all have
rank at least `s` has affine dimension at most `mn - C(s+1,2)`. -/
theorem affSub_dim_le_affineRankBound
    {m n s : ℕ} (hs : s ≤ min m n)
    (S : AffSub K (Matrix (Fin m) (Fin n) K))
    (hne : S.carrier.Nonempty)
    (hrank : ∀ M ∈ S.carrier, s ≤ Matrix.rank M) :
    S.dim ≤ m * n - Nat.choose (s + 1) 2 := by
  let Sm := affSubToAffineSubspace S
  have hneM : ((Sm : Set (Matrix (Fin m) (Fin n) K))).Nonempty :=
    affSubToAffineSubspace_nonempty S
  have hrankM : ∀ M ∈ Sm, s ≤ Matrix.rank M := by
    intro M hM
    rw [mem_affSubToAffineSubspace_iff] at hM
    exact hrank M hM
  have hb := ZpdMinimalRubei.rubei_affine_rank_upper (K := K) hs Sm hneM hrankM
  -- Rewrite the direction dimension and `(s+1).choose 2` to the paper notation.
  have hdir : Sm.direction = S.dir := affSubToAffineSubspace_direction S
  have hchoose : (s + 1).choose 2 = Nat.choose (s + 1) 2 := rfl
  rw [hdir, hchoose] at hb
  simpa [AffSub.dim] using hb

/-! ## Lower bound for `AffSub` -/

/-- The bound is attained: there exists an affine subspace of `m × n`
matrices of dimension `mn - C(s+1,2)` all of whose elements have rank at
least `s`. -/
theorem exists_affSub_dim_eq_affineRankBound
    {m n s : ℕ} (hs : s ≤ min m n) :
    ∃ S : AffSub K (Matrix (Fin m) (Fin n) K),
      S.carrier.Nonempty ∧
        (∀ M ∈ S.carrier, s ≤ Matrix.rank M) ∧
        S.dim = m * n - Nat.choose (s + 1) 2 := by
  obtain ⟨S0, hne0, hrank0, hdim0⟩ :=
    Zpd.PaperMinimalNonunital.rubei_lower_bound (K := K) m n s hs
  obtain ⟨pt, hpt⟩ := hne0
  refine ⟨⟨pt, S0.direction⟩, ⟨pt, ?_⟩, ?_, ?_⟩
  · -- `pt` belongs to `{x | x - pt ∈ S0.direction}`.
    change pt - pt ∈ S0.direction
    rw [sub_self]
    exact S0.direction.zero_mem
  · -- Membership in the translated affine slice coincides with membership in `S0`.
    intro M hM
    change M - pt ∈ S0.direction at hM
    have hMS : M ∈ S0 := by
      -- `pt ∈ S0` and `M - pt` lies in the direction of `S0`, so adding it
      -- back to `pt` returns a point of `S0`, namely `M`.
      have hv := AffineSubspace.vadd_mem_of_mem_direction (s := S0) hM hpt
      simpa [vsub_eq_sub] using hv
    exact hrank0 M hMS
  · change Module.finrank K S0.direction = m * n - Nat.choose (s + 1) 2
    simpa [AffSub.dim] using hdim0

/-! ## The exact `sSup` statement `thm_affine_rank_bound_statement` -/

lemma maxAffineMatRankAvoid_bddAbove (K : Type*) [Field K] (m n s : ℕ) :
    BddAbove {d : ℕ | ∃ S : AffSub K (Matrix (Fin m) (Fin n) K),
      (∀ A ∈ S.carrier, s ≤ Matrix.rank A) ∧ S.dim = d} := by
  rw [bddAbove_def]
  refine ⟨Module.finrank K (Matrix (Fin m) (Fin n) K), ?_⟩
  rintro d ⟨S, -, rfl⟩
  exact Submodule.finrank_le S.dir

/-- Theorem `thm:affine-rank-bound` of the paper (Rubei 2024, Theorem 9;
de Seguins Pazzis 2011): the maximal affine dimension of an affine subspace
of `K^{m×n}` on which all matrices have rank at least `s` is
`mn - C(s+1,2)`. -/
theorem thm_affine_rank_bound :
    thm_affine_rank_bound_statement (K := K) := by
  intro m n s hs
  unfold MaxAffineMatRankAvoid
  apply le_antisymm
  · -- Upper bound: every admissible affine subspace has the stated bound.
    apply nat_sSup_le
    intro d hd
    obtain ⟨S, hrank, rfl⟩ := hd
    exact affSub_dim_le_affineRankBound hs S ⟨S.pt, AffSub.pt_mem S⟩ hrank
  · -- Lower bound: the bound is attained.
    obtain ⟨S, hne, hrank, hdim⟩ := exists_affSub_dim_eq_affineRankBound (K := K) hs
    exact nat_le_sSup_of_mem
      (s := {d : ℕ | ∃ S : AffSub K (Matrix (Fin m) (Fin n) K),
        (∀ A ∈ S.carrier, s ≤ Matrix.rank A) ∧ S.dim = d})
      ⟨S, hrank, hdim⟩ (maxAffineMatRankAvoid_bddAbove K m n s)

end ZpdAffine.A5
