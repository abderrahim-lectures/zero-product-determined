import Research.Zpd.Dim8BlockInvariants
import Research.Zpd.Dim8Transport

/-!
# The two missing block models and their Table 3.1 rows

This file supplies the two models of Table 3.1 (`prop:blocks` of
`papers/zpd-dim8-nonsplit.tex`) that were absent from
`Zpd.Dim8BlockModels`:

* `T2 F`, the three-dimensional algebra of upper triangular `2 × 2`
  matrices over `F`, presented as the trivial square-zero extension
  `TrivSqZeroExt (F × F) F` (the triangular algebra `Tri(F, F, F)`), and the
  row `M₂(F) × T₂(F) × F` (class 3 of Table 3.1);
* `TriM2Op F = (TriM2 F × F)ᵐᵒᵖ`, the opposite of the existing model
  `Tri(M₂(F), F², F) × F` (class 5, "the opposite" row of Table 3.1).

For each row we prove: dimension eight, two-sided zero product
determination, the commutator-subspace dimension, and the resulting
`rank T`, `dim ker T` and `dim W₀` values:
* `M₂(F) × T₂(F) × F`: commutator dimension `4`, rank `12`, kernel `52`,
  `W₀` dimension `52`;
* `(Tri(M₂(F), F², F) × F)ᵐᵒᵖ`: commutator dimension `5`, rank `13`,
  kernel `51`, `W₀` dimension `51`.

We also record the general fact that the commutator subspace is invariant
under passing to the opposite algebra (`finrank_commutatorSubspace_opp`),
which is what lets the opposite row inherit its commutator dimension from
`triM2_prod_field`.

Finally, because the local instances of `Dim8BlockInvariants` are not
visible outside the sections of that file, we restate the `TriM2` action
instances as global instances so that the opposite model — and any
downstream statement about `TriM2 F × F` — elaborates after importing this
file.
-/

open scoped RightActions

namespace Zpd
namespace Dim8BlockInvariants

/-! ## Commutator subspaces of opposite algebras -/

section OppositeCommutator

variable {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]

/-- The map `a ↦ op a` carries the commutator subspace of `A` onto the
commutator subspace of `Aᵐᵒᵖ`.  Indeed
`op (xy - yx) = -(op x * op y - op y * op x)`, and conversely
`op a * op b - op b * op a = op (ba - ab)`. -/
theorem map_opEquivLinear_commutatorSubspace :
    (ZpdPaper.commutatorSubspace F A).map
        (Zpd.Dim8Aux.opEquivLinear (K := F) (A := A)).toLinearMap =
      ZpdPaper.commutatorSubspace F Aᵐᵒᵖ := by
  apply le_antisymm
  · rw [ZpdPaper.commutatorSubspace, Submodule.map_span, Submodule.span_le]
    rintro z ⟨s, ⟨x, y, rfl⟩, rfl⟩
    have hz : Zpd.Dim8Aux.opEquivLinear (K := F) (A := A) (x * y - y * x) =
        -(MulOpposite.op x * MulOpposite.op y -
          MulOpposite.op y * MulOpposite.op x) := by
      rw [map_sub, Zpd.Dim8Aux.opEquivLinear_apply,
        Zpd.Dim8Aux.opEquivLinear_apply, MulOpposite.op_mul, MulOpposite.op_mul]
      abel
    change Zpd.Dim8Aux.opEquivLinear (K := F) (A := A) (x * y - y * x) ∈
      ZpdPaper.commutatorSubspace F Aᵐᵒᵖ
    rw [hz]
    exact Submodule.neg_mem _
      (Submodule.subset_span ⟨MulOpposite.op x, MulOpposite.op y, rfl⟩)
  · rw [ZpdPaper.commutatorSubspace, Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
    refine ⟨b * a - a * b, Submodule.subset_span ⟨b, a, rfl⟩, ?_⟩
    change Zpd.Dim8Aux.opEquivLinear (K := F) (A := A) (b * a - a * b) =
      MulOpposite.op a * MulOpposite.op b - MulOpposite.op b * MulOpposite.op a
    rw [map_sub, Zpd.Dim8Aux.opEquivLinear_apply,
      Zpd.Dim8Aux.opEquivLinear_apply, MulOpposite.op_mul, MulOpposite.op_mul]

/-- Passing to the opposite algebra does not change the commutator
dimension. -/
theorem finrank_commutatorSubspace_opp :
    Module.finrank F (ZpdPaper.commutatorSubspace F Aᵐᵒᵖ) =
      Module.finrank F (ZpdPaper.commutatorSubspace F A) := by
  rw [← map_opEquivLinear_commutatorSubspace (F := F) (A := A)]
  exact LinearEquiv.finrank_map_eq (Zpd.Dim8Aux.opEquivLinear (K := F)) _

end OppositeCommutator

end Dim8BlockInvariants
end Zpd

namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

/-! ## The upper triangular model `T₂(F)` -/

/-- The right scalar projection for the upper-triangular model `T₂(F)`: an
opposite pair `(r₁, r₂)` acts through its second coordinate. -/
def t2RightHom (F : Type u) [Field F] : (F × F)ᵐᵒᵖ →+* F :=
  (RingHom.snd F F).comp (RingEquiv.toOpposite (F × F)).symm.toRingHom

/-- The right action in `T₂(F)` reads off the second coordinate. -/
@[simp] lemma t2RightHom_apply {F : Type u} [Field F] (r : (F × F)ᵐᵒᵖ) :
    t2RightHom F r = r.unop.2 := rfl

/-- `T₂(F)`, the three-dimensional algebra of upper triangular `2 × 2`
matrices over `F`, presented as `TrivSqZeroExt (F × F) F`: the diagonal
algebra is `F × F`, and the off-diagonal line is acted on by the first
diagonal entry on the left and by the second on the right.  Explicitly
`((a, b), c) * ((a', b'), c') = ((a a', b b'), a c' + b' c)`. -/
abbrev T2 (F : Type u) [Field F] : Type u := TrivSqZeroExt (F × F) F

section T2Row

variable {F : Type u} [Field F]

/-- The left action of `F × F` on the off-diagonal line of `T₂(F)` uses the
first coordinate. -/
instance t2LeftSMul : SMul (F × F) F := SMul.comp F (RingHom.fst F F)

/-- The right action of `(F × F)ᵐᵒᵖ` on the off-diagonal line of `T₂(F)` uses
the second coordinate. -/
instance t2RightSMul : SMul (F × F)ᵐᵒᵖ F := SMul.comp F (t2RightHom F)

/-- The left module structure of the off-diagonal line of `T₂(F)`. -/
instance t2LeftModule : Module (F × F) F := Module.compHom F (RingHom.fst F F)

/-- The right module structure of the off-diagonal line of `T₂(F)`. -/
instance t2RightModule : Module (F × F)ᵐᵒᵖ F := Module.compHom F (t2RightHom F)

/-- Formula for the left action in `T₂(F)`. -/
lemma t2_left_smul (r : F × F) (m : F) : r • m = r.1 • m := rfl

/-- Formula for the right action in `T₂(F)`. -/
lemma t2_right_smul (r : (F × F)ᵐᵒᵖ) (m : F) : r • m = r.unop.2 • m := rfl

instance t2SMulCommClass : SMulCommClass (F × F) (F × F)ᵐᵒᵖ F where
  smul_comm r s m := by
    simp only [t2_left_smul, t2_right_smul, smul_smul, mul_comm]

instance t2LeftScalarTower : IsScalarTower F (F × F) F where
  smul_assoc c r m := by
    rcases r with ⟨r₁, r₂⟩
    change (c * r₁) * m = c * (r₁ * m)
    ring

instance t2RightScalarTower : IsScalarTower F (F × F)ᵐᵒᵖ F where
  smul_assoc c s m := by
    rcases s with ⟨s₁, s₂⟩
    change (c * s₂) * m = c * (s₂ * m)
    ring

/-- Every vector in the off-diagonal line of `T₂(F)` is a bimodule commutator
with the first diagonal idempotent `(1, 0)`. -/
lemma t2_bimoduleCommutatorSubspace_eq_top :
    bimoduleCommutatorSubspace F (F × F) F = ⊤ := by
  apply top_unique
  intro m _
  have h := mem_bimoduleCommutatorSubspace (F := F) ((1, 0) : F × F) m
  simpa only [t2_left_smul, t2_right_smul, MulOpposite.unop_op, one_smul, zero_smul,
    sub_zero] using h

/-- `T₂(F)` has dimension three. -/
lemma finrank_T2 : Module.finrank F (T2 F) = 3 := by
  rw [finrank_trivSqZeroExt, Module.finrank_prod, Module.finrank_self]

/-- `T₂(F)` is finite-dimensional. -/
instance t2FiniteDimensional : FiniteDimensional F (T2 F) :=
  Module.finite_of_finrank_pos (by rw [finrank_T2]; norm_num)

/-- The commutator subspace of `T₂(F)` is the one-dimensional off-diagonal
line. -/
lemma finrank_commutator_T2 :
    Module.finrank F (ZpdPaper.commutatorSubspace F (T2 F)) = 1 := by
  rw [finrank_commutatorSubspace_trivSqZeroExt_of_top
    t2_bimoduleCommutatorSubspace_eq_top,
    finrank_commutatorSubspace_of_commutative, zero_add, Module.finrank_self]

/-- `T₂(F)` is two-sided zero product determined over every field: its
diagonal idempotents `(1, 0)` and `(0, 1)` multiply the off-diagonal line on
the right and left respectively, and `e_i • (op e_i • m) = 0` for both. -/
theorem t2_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := T2 F) := by
  have hFF : IsTwoSidedZPDAlgebra (K := F) (A := F × F) :=
    ZpdPaper.thm_product_2zpd.mp
      ⟨MixedAux.field_isTwoSidedZPDAlgebra F, MixedAux.field_isTwoSidedZPDAlgebra F⟩
  refine isTwoSidedZPDAlgebra_trivSqZeroExt_of_mixed_pair hFF
    (pairBlockIdem F) ?_ ?_ ?_ ?_
  · norm_num [pairBlockIdem, Fin.sum_univ_two, Prod.ext_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pairBlockIdem, Prod.ext_iff]
  · intro i j hij r
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; exact hij rfl)
      | norm_num [pairBlockIdem, Prod.ext_iff]
  · intro i m
    fin_cases i <;>
      simp only [t2_left_smul, t2_right_smul, pairBlockIdem, MulOpposite.unop_op,
        zero_smul, one_smul, smul_zero]

/-! ## The row `M₂(F) × T₂(F) × F` (Table 3.1, class 3) -/

/-- `M₂(F) × T₂(F) × F` is two-sided zero product determined. -/
theorem matrix2_prod_T2_prod_field_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × T2 F × F) := by
  have hT : IsTwoSidedZPDAlgebra (K := F) (A := T2 F × F) :=
    ZpdPaper.thm_product_2zpd.mp
      ⟨t2_isTwoSidedZPDAlgebra, MixedAux.field_isTwoSidedZPDAlgebra F⟩
  exact ZpdPaper.thm_product_2zpd.mp
    ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F, hT⟩

/-- `M₂(F) × T₂(F) × F` has dimension eight. -/
lemma finrank_matrix2_prod_T2_prod_field :
    Module.finrank F (Matrix (Fin 2) (Fin 2) F × T2 F × F) = 8 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, finrank_T2]

/-- `M₂(F) × T₂(F) × F` has commutator dimension `3 + 1 = 4`: three from
the matrix block, one from the off-diagonal line of `T₂(F)`, none from the
field factor. -/
lemma finrank_commutator_matrix2_prod_T2_prod_field :
    Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × T2 F × F)) = 4 := by
  rw [finrank_commutatorSubspace_prod, finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field, finrank_commutator_T2,
    finrank_commutatorSubspace_of_commutative]

/-- The rank and kernel dimensions for `M₂(F) × T₂(F) × F` are `12` and
`52` (Table 3.1, class 3). -/
theorem matrix2_prod_T2_prod_field_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × T2 F × F))) = 12 ∧
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × T2 F × F))) = 52 := by
  have h := ZpdPaper.lem_rank_identity (F := F)
    (A := Matrix (Fin 2) (Fin 2) F × T2 F × F)
  rw [finrank_matrix2_prod_T2_prod_field,
    finrank_commutator_matrix2_prod_T2_prod_field] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `M₂(F) × T₂(F) × F` is `52` (Table 3.1,
class 3). -/
theorem matrix2_prod_T2_prod_field_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × T2 F × F)) = 52 := by
  have hW : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F × T2 F × F) =
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F × T2 F × F)) :=
    ZpdPaper.lem_two_sided_criterion.mp matrix2_prod_T2_prod_field_isTwoSidedZPDAlgebra
  rw [hW, matrix2_prod_T2_prod_field_rank_data.2]

/-- Combined table row for `M₂(F) × T₂(F) × F`. -/
theorem matrix2_prod_T2_prod_field_table_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
        (Matrix (Fin 2) (Fin 2) F × T2 F × F))) = 12 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F
        (Matrix (Fin 2) (Fin 2) F × T2 F × F))) = 52 ∧
      Module.finrank F (ZpdPaper.W0 F
        (Matrix (Fin 2) (Fin 2) F × T2 F × F)) = 52 :=
  ⟨matrix2_prod_T2_prod_field_rank_data.1,
    matrix2_prod_T2_prod_field_rank_data.2,
    matrix2_prod_T2_prod_field_finrank_W0⟩

end T2Row

/-! ## Global action instances for `TriM2` and the opposite model

The instances below duplicate, at global scope, the `local instance`
declarations of the `TriangularRow` section of `Dim8BlockInvariants`.
They are definitionally the same actions (left multiplication by the matrix
block, right multiplication by the field block), so the `TriM2` results of
that file remain usable here, while the opposite model
`(TriM2 F × F)ᵐᵒᵖ` can now be named downstream. -/

section TriM2GlobalInstances

variable {F : Type u} [Field F]

/-- Global left action of `Matrix × F` on the triangular radical layer. -/
instance triM2LeftSMulGlobal : SMul (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

/-- Global right action of `(Matrix × F)ᵐᵒᵖ` on the triangular radical
layer. -/
instance triM2RightSMulGlobal :
    SMul (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (triRightHom F)

/-- Global left module structure on the triangular radical layer. -/
instance triM2LeftModuleGlobal :
    Module (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

/-- Global right module structure on the triangular radical layer. -/
instance triM2RightModuleGlobal :
    Module (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (triRightHom F)

instance triM2SMulCommClassGlobal :
    SMulCommClass (Matrix (Fin 2) (Fin 2) F × F)
      (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_comm r s m := by
    change r.1 • (s.unop.2 • m) = s.unop.2 • (r.1 • m)
    exact smul_comm r.1 s.unop.2 m

instance triM2LeftScalarTowerGlobal :
    IsScalarTower F (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) where
  smul_assoc c r m := by
    change (c • r.1) • m = c • (r.1 • m)
    exact smul_assoc c r.1 m

instance triM2RightScalarTowerGlobal :
    IsScalarTower F (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc c s m := by
    change (c • s.unop.2) • m = c • (s.unop.2 • m)
    exact smul_assoc c s.unop.2 m

end TriM2GlobalInstances

/-! ## The opposite triangular model `(TriM2 F × F)ᵐᵒᵖ` (Table 3.1, class 5) -/

/-- The fifth class of Table 3.1: the opposite algebra of
`Tri(M₂(F), F², F) × F`. -/
abbrev TriM2Op (F : Type u) [Field F] : Type u := (TriM2 F × F)ᵐᵒᵖ

section TriM2OpRow

variable {F : Type u} [Field F]

/-- The opposite model has dimension eight. -/
lemma finrank_triM2Op : Module.finrank F (TriM2Op F) = 8 := by
  rw [← (Zpd.Dim8Aux.opEquivLinear (K := F) (A := TriM2 F × F)).finrank_eq]
  exact finrank_triM2_prod_field

/-- The opposite model has commutator dimension five, inherited from
`Tri(M₂(F), F², F) × F` via `finrank_commutatorSubspace_opp`. -/
lemma finrank_commutator_triM2Op :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TriM2Op F)) = 5 := by
  rw [finrank_commutatorSubspace_opp (F := F) (A := TriM2 F × F)]
  exact finrank_commutator_triM2_prod_field

/-- The opposite triangular model is two-sided zero product determined,
because two-sided zpd is invariant under passing to the opposite algebra. -/
theorem triM2Op_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := TriM2Op F) :=
  (Zpd.Dim8Aux.isTwoSidedZPDAlgebra_opp (K := F) (A := TriM2 F × F)).mpr
    triM2_prod_field_isTwoSidedZPDAlgebra

/-- The opposite model is finite-dimensional. -/
instance triM2OpFiniteDimensional : FiniteDimensional F (TriM2Op F) :=
  Module.finite_of_finrank_pos (by rw [finrank_triM2Op]; norm_num)

/-- The rank and kernel dimensions for the opposite triangular model are
`13` and `51` (Table 3.1, class 5). -/
theorem triM2Op_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (TriM2Op F))) = 13 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (TriM2Op F))) = 51 := by
  have h := ZpdPaper.lem_rank_identity (F := F) (A := TriM2Op F)
  rw [finrank_triM2Op, finrank_commutator_triM2Op] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for the opposite triangular model is `51` (Table
3.1, class 5). -/
theorem triM2Op_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F (TriM2Op F)) = 51 := by
  have hW : ZpdPaper.W0 F (TriM2Op F) =
      LinearMap.ker (ZpdPaper.TA F (TriM2Op F)) :=
    ZpdPaper.lem_two_sided_criterion.mp triM2Op_isTwoSidedZPDAlgebra
  rw [hW, triM2Op_rank_data.2]

/-- Combined table row for the opposite triangular model. -/
theorem triM2Op_table_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (TriM2Op F))) = 13 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (TriM2Op F))) = 51 ∧
      Module.finrank F (ZpdPaper.W0 F (TriM2Op F)) = 51 :=
  ⟨triM2Op_rank_data.1, triM2Op_rank_data.2, triM2Op_finrank_W0⟩

end TriM2OpRow

/-! ## Agreement of `T₂(F)` with upper triangular `2 × 2` matrices -/

section T2Matrix

variable {F : Type u} [Field F]

/-- `(1 : Fin 2)` differs from `0`. -/
lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  intro h
  exact Nat.one_ne_zero (congrArg Fin.val h)

/-- The subalgebra of upper triangular `2 × 2` matrices over `F`. -/
def upperTriMat (F : Type u) [Field F] : Subalgebra F (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro M N hM hN
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
    simp only [zero_mul, mul_zero, add_zero]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.one_apply, if_neg fin2_one_ne_zero]
  add_mem' := by
    intro M N hM hN
    change (M + N) 1 0 = 0
    rw [Matrix.add_apply, hM, hN, add_zero]
  zero_mem' := by
    change (0 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.zero_apply]
  algebraMap_mem' := by
    intro c
    change (algebraMap F (Matrix (Fin 2) (Fin 2) F) c) 1 0 = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      if_neg fin2_one_ne_zero, smul_zero]

/-- The diagonal map `(a, b) ↦ diag(a, b)` as an algebra homomorphism into
upper triangular matrices. -/
def diagUpperTri (F : Type u) [Field F] : (F × F) →ₐ[F] upperTriMat F where
  toFun r :=
    ⟨Matrix.diagonal ![r.1, r.2], by
      change Matrix.diagonal ![r.1, r.2] 1 0 = 0
      rw [Matrix.diagonal_apply, if_neg fin2_one_ne_zero]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' r s := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  map_zero' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Matrix.zero_apply]
  map_add' r s := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Matrix.add_apply]
  commutes' c := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply]

/-- The matrix unit `E₁₂` viewed as an upper triangular matrix. -/
def upperE01 (F : Type u) [Field F] : upperTriMat F :=
  ⟨Matrix.single 0 1 1, by
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : F) 1 0 = 0
    rw [Matrix.single_apply]
    rw [if_neg]
    intro h
    exact fin2_one_ne_zero h.2⟩

/-- The off-diagonal line `c ↦ c E₁₂` of `T₂(F)`, as a linear map into
upper triangular matrices. -/
def upperOffDiagLin (F : Type u) [Field F] : F →ₗ[F] upperTriMat F where
  toFun x := x • upperE01 F
  map_add' x y := add_smul x y (upperE01 F)
  map_smul' c x := (smul_smul c x (upperE01 F)).symm

/-- The algebra homomorphism `T₂(F) → upperTriMat F` sending
`((a, b), c)` to the matrix `[[a, c], [0, b]]`. -/
def t2ToUpperTri (F : Type u) [Field F] : T2 F →ₐ[F] upperTriMat F :=
  TrivSqZeroExt.lift (diagUpperTri F) (upperOffDiagLin F)
    (by
      intro x y
      apply Subtype.ext
      change (x • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) *
          (y • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperE01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.single_apply])
    (by
      intro r x
      apply Subtype.ext
      change ((r •> x) • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) =
        Matrix.diagonal ![r.1, r.2] *
          (x • (upperE01 F : Matrix (Fin 2) (Fin 2) F))
      have hr : r •> x = r.1 * x := rfl
      rw [hr]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperE01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.single_apply])
    (by
      intro r x
      apply Subtype.ext
      change ((x <• r) • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) =
        (x • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) *
          Matrix.diagonal ![r.1, r.2]
      have hr : x <• r = r.2 * x := rfl
      rw [hr]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperE01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.single_apply, mul_comm])

/-- Underlying matrix of `t2ToUpperTri`: `((a, b), c) ↦ diag(a, b) + c E₁₂`. -/
lemma t2ToUpperTri_val (x : T2 F) :
    ((t2ToUpperTri F x : upperTriMat F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![x.fst.1, x.fst.2] +
        x.snd • (upperE01 F : Matrix (Fin 2) (Fin 2) F) := by
  rw [t2ToUpperTri, TrivSqZeroExt.lift_def]
  rfl

/-- Candidate inverse of `t2ToUpperTri`: read off the two diagonal entries
and the `(0, 1)` entry. -/
def upperTriToT2 (F : Type u) [Field F] (M : upperTriMat F) : T2 F :=
  ((M.1 0 0, M.1 1 1), M.1 0 1)

lemma upperTriToT2_left_inv (x : T2 F) :
    upperTriToT2 F (t2ToUpperTri F x) = x := by
  simp only [upperTriToT2]
  rw [t2ToUpperTri_val]
  apply TrivSqZeroExt.ext
  · apply Prod.ext
    · change (Matrix.diagonal ![x.fst.1, x.fst.2] +
          x.snd • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) 0 0 = x.fst.1
      simp [upperE01, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.single_apply]
    · change (Matrix.diagonal ![x.fst.1, x.fst.2] +
          x.snd • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) 1 1 = x.fst.2
      simp [upperE01, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.single_apply]
  · change (Matrix.diagonal ![x.fst.1, x.fst.2] +
        x.snd • (upperE01 F : Matrix (Fin 2) (Fin 2) F)) 0 1 = x.snd
    simp [upperE01, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.single_apply]

lemma upperTriToT2_right_inv (M : upperTriMat F) :
    t2ToUpperTri F (upperTriToT2 F M) = M := by
  have hM : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := M.2
  apply Subtype.ext
  rw [t2ToUpperTri_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriToT2, upperE01, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.single_apply, hM]

/-- `T₂(F)` is isomorphic to the algebra of upper triangular `2 × 2`
matrices over `F`. -/
noncomputable def t2EquivUpperTri (F : Type u) [Field F] :
    T2 F ≃ₐ[F] upperTriMat F := by
  refine AlgEquiv.ofBijective (t2ToUpperTri F) ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg (upperTriToT2 F) hab
    rwa [upperTriToT2_left_inv, upperTriToT2_left_inv] at h
  · intro M
    exact ⟨upperTriToT2 F M, upperTriToT2_right_inv M⟩

end T2Matrix

end Dim8BlockModels
end Zpd
