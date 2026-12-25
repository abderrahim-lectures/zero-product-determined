import Research.Zpd.AffineRankMonomialBase

/-!
# Free-coordinate linear equivalence for `K_S` in characteristic two

This module turns the twenty free entries of Lemma `lem:free-coords` into a
`K`-linear equivalence `KSpace K ≃ₗ[K] (Fin 20 → K)`, indexed by
`k = 4 i + j` for `(i,j) : Fin 5 × Fin 4`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma freeMat_add (f g : Fin 5 → Fin 4 → K) :
    freeMat K (f + g) = freeMat K f + freeMat K g := by
  unfold freeMat
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.add_apply, Pi.add_apply, add_smul]

lemma freeMat_smul (a : K) (f : Fin 5 → Fin 4 → K) :
    freeMat K (a • f) = a • freeMat K f := by
  unfold freeMat
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- `freeMat` as a linear map into `K_S`. -/
noncomputable def freeMatLinear (K : Type*) [Field K] [CharP K 2] :
    (Fin 5 → Fin 4 → K) →ₗ[K] KSpace K where
  toFun f := ⟨freeMat K f, freeMat_mem_KSpace f⟩
  map_add' f g := by
    apply Subtype.ext
    change freeMat K (f + g) = freeMat K f + freeMat K g
    exact freeMat_add f g
  map_smul' a f := by
    apply Subtype.ext
    change freeMat K (a • f) = a • freeMat K f
    exact freeMat_smul a f

/-- Index equivalence `Fin 20 ≃ Fin 5 × Fin 4`, `k ↦ (k / 4, k % 4)`. -/
def freeIdxEquiv : Fin 20 ≃ Fin 5 × Fin 4 :=
  (finProdFinEquiv (m := 5) (n := 4)).symm

/-- Reindexing `Fin 20 → K` as `(Fin 5 → Fin 4 → K)` via `4 i + j`. -/
noncomputable def freeVecFunEquiv :
    (Fin 20 → K) ≃ₗ[K] (Fin 5 → Fin 4 → K) where
  toFun v i j := v (finProdFinEquiv (i, j))
  map_add' v w := by
    funext i j
    rfl
  map_smul' a v := by
    funext i j
    rfl
  invFun f k := f (freeIdxEquiv k).1 (freeIdxEquiv k).2
  left_inv v := by
    funext k
    change v (finProdFinEquiv (freeIdxEquiv k)) = v k
    have h : finProdFinEquiv (freeIdxEquiv k) = k := by
      simp only [freeIdxEquiv, Equiv.apply_symm_apply]
    rw [h]
  right_inv f := by
    funext i j
    change f (freeIdxEquiv (finProdFinEquiv (i, j))).1
      (freeIdxEquiv (finProdFinEquiv (i, j))).2 = f i j
    have h : freeIdxEquiv (finProdFinEquiv (i, j)) = (i, j) := by
      simp only [freeIdxEquiv, Equiv.symm_apply_apply]
    rw [h]

/-- The linear equivalence between `K_S` and its twenty free coordinates. -/
noncomputable def freeCoordEquiv (K : Type*) [Field K] [CharP K 2] :
    KSpace K ≃ₗ[K] (Fin 20 → K) where
  toFun C k :=
    C.1 (freeIdxEquiv k).1 (colOf4 (freeIdxEquiv k).2)
  map_add' A B := by
    funext k
    rfl
  map_smul' a A := by
    funext k
    rfl
  invFun v := freeMatLinear K (freeVecFunEquiv v)
  left_inv C := by
    apply Subtype.ext
    change freeMat K (fun i j => C.1 i (colOf4 j)) = C.1
    have hfree : (fun i j => C.1 i (colOf4 j)) = freeEntries C.1 := rfl
    rw [hfree]
    exact freeMat_freeEntries C.2
  right_inv v := by
    funext k
    change freeMat K (fun i j => v (finProdFinEquiv (i, j)))
      (freeIdxEquiv k).1 (colOf4 (freeIdxEquiv k).2) = v k
    rw [freeMat_free_entry]
    change v (finProdFinEquiv (freeIdxEquiv k)) = v k
    have h : finProdFinEquiv (freeIdxEquiv k) = k := by
      simp only [freeIdxEquiv, Equiv.apply_symm_apply]
    rw [h]

end Monomial
end ZpdAffineRank
