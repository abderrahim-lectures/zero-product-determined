import Research.Zpd.FzpdM2Char3Semantics
import Research.Zpd.FzpdM2WordSpaceDecomp

/-!
# Multilinear coordinates and the characteristic-three word-space theorem

The 64 pure-coordinate functionals form a dual basis.  This module packages
evaluation on matrix-unit triples as a linear equivalence, identifies the
rows of `matME` with evaluation at the certificate triples, and pulls the
20-dimensional certified matrix kernel back to `WGen F 3`.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2
-- Use the canonical finite matrix kernel/rank interface.
open Zpd.FzpdM2Certs

variable {F : Type*} [Field F] [CharP F 3]

/-- Convert a flat certificate column to the nested matrix-entry index used
by the older coordinate basis. -/
def qProd (q : Fin 64) : Fin 4 × Fin 4 × Fin 4 :=
  (entryIndex q 0, entryIndex q 1, entryIndex q 2)

/-- The flat-to-nested column conversion is bijective by kernel computation. -/
noncomputable def qProdEquiv : Fin 64 ≃ (Fin 4 × Fin 4 × Fin 4) :=
  Equiv.ofBijective qProd (of_decide_eq_true rfl)

/-- The matrix-unit triple associated with a flat coordinate column. -/
noncomputable def certBasis (q : Fin 64) : Fin 3 → M2 F :=
  basisTrip (F := F) (qProd q)

/-- View a nested matrix-entry index as a function on the three slots. -/
def slotProd (p : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Fin 4 :=
  ![p.1, p.2.1, p.2.2]

/-- A standard matrix-unit triple indexed by entry pairs. -/
noncomputable def stdBasisTriple (x : Fin 3 → Fin 2 × Fin 2) : Fin 3 → M2 F :=
  fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (x s)

/-- The row map inverts `idx4`. -/
lemma eRow_idx4 (i j : Fin 2) : eRow (idx4 i j) = i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The column map inverts `idx4`. -/
lemma eCol_idx4 (i j : Fin 2) : eCol (idx4 i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The older `basisTrip` is exactly the standard matrix-unit triple. -/
lemma basisTrip_eq_stdBasisTriple (p : Fin 4 × Fin 4 × Fin 4) :
    basisTrip (F := F) p = stdBasisTriple (fun s =>
      (eRow (slotProd p s), eCol (slotProd p s))) := by
  -- Exhaust the three entry indices so every matrix-unit conditional is decided.
  rcases p with ⟨p₁, p₂, p₃⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases p₃ <;>
    funext s <;> fin_cases s <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [basisTrip, stdBasisTriple, slotProd, matOfVec, unitVec,
      Matrix.stdBasis_eq_single, Matrix.single_apply, idx4, eRow, eCol,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- Convert a standard entry-pair triple to the nested coordinate index. -/
def prodOfStd (x : Fin 3 → Fin 2 × Fin 2) : Fin 4 × Fin 4 × Fin 4 :=
  (idx4 (x 0).1 (x 0).2, idx4 (x 1).1 (x 1).2, idx4 (x 2).1 (x 2).2)

/-- Slotwise computation of `prodOfStd`. -/
lemma slotProd_prodOfStd (x : Fin 3 → Fin 2 × Fin 2) (s : Fin 3) :
    slotProd (prodOfStd x) s = idx4 (x s).1 (x s).2 := by
  fin_cases s <;> rfl

/-- The inverse column equivalence recovers the standard matrix-unit triple. -/
lemma certBasis_qProdEquiv_symm (x : Fin 3 → Fin 2 × Fin 2) :
    certBasis (F := F) (qProdEquiv.symm (prodOfStd x)) = stdBasisTriple x := by
  have hq : qProd (qProdEquiv.symm (prodOfStd x)) = prodOfStd x :=
    qProdEquiv.apply_symm_apply _
  change basisTrip (F := F) (qProd (qProdEquiv.symm (prodOfStd x))) = _
  rw [hq, basisTrip_eq_stdBasisTriple]
  simp only [stdBasisTriple, slotProd_prodOfStd, eRow_idx4, eCol_idx4]

/-- The 64 coordinates of a trilinear form on matrix-unit triples. -/
noncomputable def coordVec (v : WGen F 3) : Fin 64 → F :=
  fun q => v (certBasis q)

/-- The coordinate family is injective because matrix units form a basis. -/
lemma coordVec_injective : Function.Injective (coordVec (F := F)) := by
  intro v w h
  apply Module.Basis.ext_multilinear (fun _ : Fin 3 => Matrix.stdBasis F (Fin 2) (Fin 2))
  intro x
  let q : Fin 64 := qProdEquiv.symm (prodOfStd x)
  change v (stdBasisTriple (F := F) x) = w (stdBasisTriple (F := F) x)
  rw [← certBasis_qProdEquiv_symm (F := F) x]
  exact congrFun h q

/-- The coordinate map as a linear map. -/
noncomputable def coordLM : WGen F 3 →ₗ[F] (Fin 64 → F) where
  toFun := coordVec
  map_add' v w := by
    funext q
    rfl
  map_smul' c v := by
    funext q
    rfl

/-- `coordLM` applies to a form by taking `coordVec`. -/
lemma coordLM_apply (v : WGen F 3) : coordLM (F := F) v = coordVec v := rfl

/-- Equal finite dimension upgrades the injective coordinate map to an
explicit linear equivalence. -/
noncomputable def coordEquiv : WGen F 3 ≃ₗ[F] (Fin 64 → F) :=
  LinearMap.linearEquivOfInjective coordLM coordVec_injective (by
    rw [finrank_WGen (F := F) (m := 3), Module.finrank_fin_fun]
    norm_num)

/-- The linear equivalence has the same values as `coordVec`. -/
lemma coordEquiv_apply (v : WGen F 3) :
    coordEquiv (F := F) v = coordVec v := rfl

/-- Every trilinear form expands in the 64 pure-coordinate functionals. -/
lemma apply_eq_sum_coordVec (v : WGen F 3) (x : Fin 3 → M2 F) :
    v x = ∑ q : Fin 64, coordVec v q * coordMul (F := F) (qProd q) x := by
  let rhs : WGen F 3 := ∑ q : Fin 64, coordVec v q • coordMul (F := F) (qProd q)
  have heq : v = rhs := by
    apply coordVec_injective
    funext q
    simp only [rhs, coordVec, MultilinearMap.sum_apply, _root_.smul_apply,
      smul_eq_mul, certBasis]
    rw [Finset.sum_eq_single q]
    · simp only [coordMul_basisTrip, if_pos rfl, ite_true, mul_one]
    · intro p _ hpq
      have hprod : qProd p ≠ qProd q := by
        intro hp
        exact hpq (qProdEquiv.injective hp)
      simp only [coordMul_basisTrip, if_neg hprod, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ q) hnot
  change v x = rhs x
  rw [heq]

/-- Flattened entry selection agrees with the older coordinate functional. -/
lemma entryF_eq_coeffLM (z : M2 F) (e : Fin 4) :
    entryF z e = coeffLM (F := F) e z := by
  fin_cases e <;> rfl

/-- A pure-tensor coordinate is evaluation of the corresponding `coordMul`. -/
lemma tensorEntryF_eq_coordMul (z : Fin 3 → M2 F) (q : Fin 64) :
    tensorEntryF z q = coordMul (F := F) (qProd q) z := by
  simp only [tensorEntryF, coordMul_apply, qProd, entryF_eq_coeffLM]

/-- A form vanishing on all universal zeros satisfies every evaluated row. -/
lemma matME_mulVec_coordVec_eq_zero (t : F) {v : WGen F 3}
    (hv : v ∈ V2sub F) : matME t *ᵥ coordVec v = 0 := by
  funext r
  have hz := (mem_V2sub.mp hv) (certTriple t r) (certTriple_universalZero t r)
  change (∑ q : Fin 64, matME t r q * coordVec v q) = 0
  calc
    (∑ q : Fin 64, matME t r q * coordVec v q) =
        ∑ q : Fin 64, coordVec v q * coordMul (F := F) (qProd q) (certTriple t r) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [matME_entry_cert, tensorEntryF_eq_coordMul, mul_comm]
    _ = v (certTriple t r) := (apply_eq_sum_coordVec v (certTriple t r)).symm
    _ = 0 := hz

/-- The certified matrix kernel pulled back along the coordinate equivalence. -/
noncomputable def certComap (t : F) : Submodule F (WGen F 3) :=
  Submodule.comap (coordEquiv (F := F) : WGen F 3 →ₗ[F] (Fin 64 → F))
    (LinearMap.ker (matMulVecLM 44 64 (matME t)))

/-- Membership in the pulled-back kernel is exactly the matrix equation. -/
lemma mem_certComap_iff (t : F) (v : WGen F 3) :
    v ∈ certComap t ↔ matME t *ᵥ coordVec v = 0 := by
  change coordEquiv (F := F) v ∈ LinearMap.ker (matMulVecLM 44 64 (matME t)) ↔ _
  rw [LinearMap.mem_ker]
  change matME t *ᵥ coordVec v = 0 ↔ _
  rfl

/-- The pulled-back kernel has dimension 20 when `t³ - t` is nonzero. -/
lemma finrank_certComap (t : F) (hq : t ^ 3 - t ≠ 0) :
    finrank F (certComap t) = 20 := by
  let K := LinearMap.ker (matMulVecLM 44 64 (matME t))
  let e := coordEquiv (F := F)
  have hce : (K.comap (e : WGen F 3 →ₗ[F] (Fin 64 → F))) ≃ₗ[F] K :=
    e.ofSubmodule' K
  exact (LinearEquiv.finrank_eq hce).trans (finrank_ker_matME t hq)

/-- Every universal-zero annihilating form lies in the pulled-back kernel. -/
lemma V2sub_le_certComap (t : F) : V2sub F ≤ certComap t := by
  intro v hv
  rw [mem_certComap_iff]
  exact matME_mulVec_coordVec_eq_zero t hv

/-- The universal-zero annihilator has dimension at most 20 away from the
three roots of `t³ - t`. -/
lemma finrank_V2sub_le (t : F) (hq : t ^ 3 - t ≠ 0) :
    finrank F (V2sub F) ≤ 20 := by
  rw [← finrank_certComap t hq]
  exact Submodule.finrank_mono (V2sub_le_certComap t)

/-- Away from the three roots of `t³ - t`, the universal-zero annihilator is
exactly the 20-dimensional word space. -/
lemma V2sub_eq_wordSpace_of_q_ne (t : F) (hq : t ^ 3 - t ≠ 0) :
    V2sub F = WordSpace3 F := by
  symm
  apply Submodule.eq_of_le_of_finrank_le Zpd.FzpdM2.WordSpace.wordSpace_le_V2sub
  rw [(Zpd.FzpdM2.WordSpace.paper_word_space F).1]
  exact finrank_V2sub_le t hq

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.qProdEquiv
#print axioms Zpd.FzpdM2.Char3Cert.coordVec_injective
#print axioms Zpd.FzpdM2.Char3Cert.coordEquiv
#print axioms Zpd.FzpdM2.Char3Cert.apply_eq_sum_coordVec
#print axioms Zpd.FzpdM2.Char3Cert.matME_mulVec_coordVec_eq_zero
#print axioms Zpd.FzpdM2.Char3Cert.finrank_certComap
#print axioms Zpd.FzpdM2.Char3Cert.V2sub_eq_wordSpace_of_q_ne
