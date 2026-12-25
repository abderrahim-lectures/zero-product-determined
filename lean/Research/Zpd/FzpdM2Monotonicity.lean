import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdBaseChange

/-!
# Monotonicity for permutation-coefficient forms

The accepted base-change theorem applies to an arbitrary matrix-valued
multilinear map.  This file supplies the two bridges needed for the ledger's
`evalMap` model: entrywise base change commutes with word evaluation, and a
multilinear map is determined by its values on the tensor basis.  The final
theorem is exactly `Statement_monotonicity`.
-/

open scoped BigOperators TensorProduct
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.Monotonicity

open Zpd Zpd.FzpdM2 Zpd.M2Paper

variable {F L : Type*} [Field F] [Field L]

/-- Entrywise base change respects products of lists of `2 × 2` matrices. -/
lemma mapM2_list_prod (φ : F →+* L) (xs : List (M2 F)) :
    mapM2 φ xs.prod = (xs.map (mapM2 φ)).prod := by
  induction xs with
  | nil =>
      simp only [List.prod_nil, List.map_nil, mapM2_one]
  | cons a xs ih =>
      simp only [List.prod_cons, List.map_cons, mapM2_mul, ih]

/-- Entrywise base change commutes with evaluation of a general
permutation-coefficient form. -/
lemma evalMap_mapM2 {m : ℕ} (φ : F →+* L)
    (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    mapM2 φ (evalMap f x) =
      evalMap (fun σ => φ (f σ)) (fun i => mapM2 φ (x i)) := by
  rw [evalMap_apply, evalMap_apply, mapM2_univ_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mapM2_smul]
  congr 1
  rw [mapM2_list_prod]
  simp only [List.map_ofFn, Function.comp_def]

/-- A multilinear map is determined on the tensor basis.  Therefore a
base-changed map agrees with any map having the prescribed values on tuples
whose entries have been mapped from the source field. -/
lemma baseChangeMulti_eq_of_mapM2 {m : ℕ} (φ : F →+* L)
    (f : MultiMat m F) (g : MultiMat m L)
    (h : ∀ x : Fin m → M2 F,
      mapM2 φ (f x) = g (fun i => mapM2 φ (x i))) :
    baseChangeMulti φ m f = g := by
  apply MultilinearMap.ext
  intro y
  ext i j
  let g1 : MultiSc m L := (entryCoord L i j).compMultilinearMap
    (baseChangeMulti φ m f)
  let g2 : MultiSc m L := (entryCoord L i j).compMultilinearMap g
  have hg : g1 = g2 := by
    apply (multiToDual m L).injective
    apply Module.Basis.ext (b := pbasis m L)
    intro p
    rw [show pbasis m L p = PiTensorProduct.tprod L
      (fun k : Fin m => basis4 L (p k)) from
        Basis.piTensorProduct_apply (fun _ => basis4 L) p]
    simp only [multiToDual_apply_tprod]
    change baseChangeMulti φ m f (fun k : Fin m => basis4 L (p k)) i j =
      g (fun k : Fin m => basis4 L (p k)) i j
    have htuple : (fun k : Fin m => basis4 L (p k)) =
        (fun k : Fin m => mapM2 φ (basis4 F (p k))) := by
      funext k
      exact (basis4_map φ (p k)).symm
    rw [htuple, baseChangeMulti_map, h]
  exact congrArg (fun q : MultiSc m L => q y) hg

/-- `lem:monotonicity` in the exact statement-ledger formulation: positivity
of a permutation-coefficient form is preserved by every field extension. -/
theorem statement_monotonicity_proof : Statement_monotonicity := by
  intro K L _fieldK _fieldL _algebra m f hf
  let φ : K →+* L := algebraMap K L
  have heq : baseChangeMulti φ m (evalMap f) =
      evalMap (fun σ => φ (f σ)) :=
    baseChangeMulti_eq_of_mapM2 φ (evalMap f)
      (evalMap (fun σ => φ (f σ))) (evalMap_mapM2 φ f)
  change Zpd.IsFZPD (K := L) (A := M2 L) m
    (evalMap (fun σ => φ (f σ)))
  rw [← heq]
  exact Zpd.M2Paper.isFZPD_baseChange φ m (evalMap f) hf

end Zpd.FZPDM2.Monotonicity
