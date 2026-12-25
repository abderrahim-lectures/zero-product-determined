import Research.Zpd.AffineRankMonomialFreeEquiv
import Research.Zpd.AffineRankMonomialLower
import Research.Zpd.AffineRankMonomialVOne

/-!
# Paper-facing statements for the kernel model, free coordinates, and lower bounds

This module assembles the formalized declarations for the lower-bound half of
`papers/zpd-affine-rank-monomial.tex`:

* `lem:kernel-model`  -> `lem_kernel_model`
* `lem:free-coords`   -> `lem_free_coords`
* `lem:lower-40`      -> `lem_lower_40` (in `P47Lower`)
* `lem:lower-41`      -> `lem_lower_41` (in `P47Lower`)
* `lem:rankone`       -> `lem_rankone` (in `P47RankOne`)
* `lem:rankone-V`     -> `lem_rankone_V` (in `P47VOne`)

No `sorry`, `admit`, new axioms, `unsafe` or `native_decide` are used.
-/

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- Lemma `lem:kernel-model`: the multiplication kernel is the space of
matrices whose top-left `5 × 5` block lies in the `20`-dimensional space `K_S`,
with a free `24`-dimensional border; its total dimension is `44`. -/
theorem lem_kernel_model (K : Type*) [Field K] :
    Module.finrank K (KSpace K) = 20 ∧
    Module.finrank K (borderU K) = 24 ∧
    Module.finrank K (Vmon K) = 44 ∧
    (∀ M : Mat7 K, M ∈ Vmon K ↔ topLeftLin K M ∈ KSpace K) ∧
    (∀ M : Mat7 K, M ∈ Vmon K ↔
      ∀ k : Fin 5,
        (∑ i : Fin 5, ∑ j : Fin 5,
          if (i : ℕ) + (j : ℕ) = (k : ℕ) then
            topLeftLin K M i j else 0) = 0) := by
  refine ⟨finrank_KSpace (K := K), finrank_borderU (K := K),
    finrank_Vmon (K := K), mem_Vmon_iff, ?_⟩
  intro M
  rw [mem_Vmon_iff (K := K) M, mem_KSpace (K := K) (topLeftLin K M)]

/-- Lemma `lem:free-coords`: in characteristic two the twenty entries
`c_{ij}` with `1 ≤ j ≤ 4` are free, the first column is given by (2.3), and
`K_S` is linearly equivalent to `K^{20}`. -/
theorem lem_free_coords (K : Type*) [Field K] [CharP K 2] :
    (∀ C : Mat5 K, C ∈ KSpace K →
      C 0 0 = 0 ∧
      C 1 0 = C 0 1 ∧
      C 2 0 = C 0 2 + C 1 1 ∧
      C 3 0 = C 0 3 + C 1 2 + C 2 1 ∧
      C 4 0 = C 0 4 + C 1 3 + C 2 2 + C 3 1) ∧
    (∀ f : Fin 5 → Fin 4 → K, freeMat K f ∈ KSpace K) ∧
    (∀ C : Mat5 K, C ∈ KSpace K → freeMat K (freeEntries C) = C) ∧
    Nonempty (KSpace K ≃ₗ[K] (Fin 20 → K)) := by
  refine ⟨?_, freeMat_mem_KSpace, @freeMat_freeEntries K _ _, ⟨freeCoordEquiv K⟩⟩
  intro C hC
  exact (mem_KS_iff_char_two C).mp hC

/-- Lemma `lem:lower-40`, packaged as an affine flat of dimension `40`. -/
theorem lem_lower_40_flat (K : Type*) [Field K] [CharP K 2] :
    40 ≤ mMonomial K :=
  lem_lower_40 (K := K)

/-- Lemma `lem:lower-41` in existential form: any element `e ∉ {0,1}` yields a
`41`-dimensional avoiding affine flat. -/
theorem lem_lower_41_flat (K : Type*) [Field K] [CharP K 2]
    (h : ∃ e : K, e ≠ 0 ∧ e ≠ 1) :
    41 ≤ mMonomial K := by
  rcases h with ⟨e, he0, he1⟩
  exact lem_lower_41 (K := K) he0 he1

end Monomial
end ZpdAffineRank
