import Research.Zpd.PaperNullstellensatzM2CycleLens
import Research.Zpd.PaperNullstellensatzM2SourcePencil

/-!
# Minimal-pair support exclusion for cycle-lens products

The strict rank bounds in `CycleLens` have the exact form required by the
minimal unequal-scalar pair argument.  Consequently every intermediate
cycle-lens product has coefficient zero.  This is the combinatorial support
exclusion from Theorem 4.5; the matrix-evaluation construction is a separate,
still open problem.
-/

open scoped BigOperators
open Equiv
open Classical

namespace Zpd.PaperM2.JoinDistance

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- If every aligned pair has equal components, the two aligned products are
also equal. -/
theorem prod_snd_eq_prod_fst_of_forall_eq {L : List (Perm α × Perm α)}
    (h : ∀ p ∈ L, p.2 = p.1) :
    (L.map Prod.snd).prod = (L.map Prod.fst).prod := by
  have hmap : L.map Prod.snd = L.map Prod.fst := List.map_congr_left h
  rw [hmap]

omit [Fintype α] [DecidableEq α] in
/-- If every second component is the identity, the aligned product is the
identity. -/
theorem prod_snd_eq_one_of_forall_eq_one {L : List (Perm α × Perm α)}
    (h : ∀ p ∈ L, p.2 = 1) : (L.map Prod.snd).prod = 1 := by
  have hmap : L.map Prod.snd = L.map (fun _ => 1) := List.map_congr_left h
  rw [hmap, List.prod_map_one]

/-- **Minimal-pair support exclusion.**  Let the full-cycle product and the
identity be a closest pair with different local scalars.  Every nonidentity,
non-full product of aligned identity/full/shortened-cycle choices has
coefficient zero, because it is strictly closer to both endpoints. -/
theorem eq_zero_of_minimal_scalar_pair_of_cycleLens
    {F : Type*} [Field F] {L : List (Perm α × Perm α)}
    (hcycle : ∀ p ∈ L, p.1.IsCycle)
    (hchoice : ∀ p ∈ L, CycleLensChoice p.1 p.2)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1)
    (δ lam : Perm α → F)
    (hδid : δ 1 ≠ 0) (hδfull : δ (L.map Prod.fst).prod ≠ 0)
    (hst : lam 1 ≠ lam (L.map Prod.fst).prod)
    (hmin : ∀ π₁ π₂ : Perm α, δ π₁ ≠ 0 → δ π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      transpositionRank (L.map Prod.fst).prod ≤ transpositionRank (π₂ * π₁⁻¹))
    (hnonfull : (L.map Prod.snd).prod ≠ (L.map Prod.fst).prod)
    (hnonid : (L.map Prod.snd).prod ≠ 1) :
    δ (L.map Prod.snd).prod = 0 := by
  have hexNonfull : ∃ p ∈ L, p.2 ≠ p.1 := by
    by_contra hnone
    push Not at hnone
    exact hnonfull (prod_snd_eq_prod_fst_of_forall_eq hnone)
  have hexNonid : ∃ p ∈ L, p.2 ≠ 1 := by
    by_contra hnone
    push Not at hnone
    exact hnonid (prod_snd_eq_one_of_forall_eq_one hnone)
  have hfirst := transpositionRank_prod_snd_lt_of_exists_ne
    hcycle hchoice hdisjoint hexNonfull
  have hsecond := transpositionRank_prod_relative_lt_of_exists_ne_one
    hcycle hchoice hdisjoint hexNonid
  apply Zpd.PaperM2.TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
    δ lam (fun σ τ => transpositionRank (τ * σ⁻¹))
    (ℓ := transpositionRank (L.map Prod.fst).prod)
    (σ := 1) (τ := (L.map Prod.fst).prod) (η := (L.map Prod.snd).prod)
    hmin hδid hδfull hst
  · rw [one_mul, transpositionRank_inv]
    exact hfirst
  · exact hsecond

end

end Zpd.PaperM2.JoinDistance
