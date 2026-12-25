import Research.Zpd.Dim8Mixed
import Research.Zpd.Dim8Matrix2
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.Action

/-!
# Commutator invariants for the eight-dimensional block models

The commutator subspace of a product is the product of the commutator
subspaces.  For a trivial square-zero extension, it is the product of the
commutator subspace of the coefficient ring and the bimodule-commutator
subspace.  These formulas reduce all rank calculations in Table 3.1 to the
semisimple quotient and the radical layer.
-/

open scoped RightActions

namespace Zpd
namespace Dim8BlockInvariants

universe u v w

/-- Commutators in a direct product are exactly pairs of commutators in the
factors. -/
theorem commutatorSubspace_prod
    {F : Type u} {A : Type v} {B : Type w} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] :
    ZpdPaper.commutatorSubspace F (A × B) =
      (ZpdPaper.commutatorSubspace F A).prod
        (ZpdPaper.commutatorSubspace F B) := by
  apply le_antisymm
  · rw [ZpdPaper.commutatorSubspace, Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    constructor
    · exact Submodule.subset_span ⟨x.1, y.1, rfl⟩
    · exact Submodule.subset_span ⟨x.2, y.2, rfl⟩
  · apply (Submodule.prod_le_iff F A B).mpr
    constructor
    · rw [ZpdPaper.commutatorSubspace, Submodule.map_span, Submodule.span_le]
      rintro z ⟨s, ⟨a, b, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(a, 0), (b, 0), ?_⟩
      simp only [LinearMap.inl_apply, Prod.mk_mul_mk, Prod.mk_sub_mk, mul_zero, sub_zero]
    · rw [ZpdPaper.commutatorSubspace, Submodule.map_span, Submodule.span_le]
      rintro z ⟨s, ⟨a, b, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(0, a), (0, b), ?_⟩
      simp only [LinearMap.inr_apply, Prod.mk_mul_mk, Prod.mk_sub_mk, zero_mul, sub_zero]

/-- Dimension of the commutator subspace is additive under direct products. -/
theorem finrank_commutatorSubspace_prod
    {F : Type u} {A : Type v} {B : Type w} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [FiniteDimensional F A] [FiniteDimensional F B] :
    Module.finrank F (ZpdPaper.commutatorSubspace F (A × B)) =
      Module.finrank F (ZpdPaper.commutatorSubspace F A) +
        Module.finrank F (ZpdPaper.commutatorSubspace F B) := by
  rw [commutatorSubspace_prod]
  let e := Submodule.prodEquiv
    (ZpdPaper.commutatorSubspace F A) (ZpdPaper.commutatorSubspace F B)
  exact e.finrank_eq.trans Module.finrank_prod

/-- The subspace of an `R`-bimodule spanned by the two-sided commutator
actions `r • m - m • r`.  It is a module over the auxiliary field `F`. -/
def bimoduleCommutatorSubspace
    (F : Type u) (R : Type v) (M : Type w)
    [Field F] [Ring R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M] : Submodule F M :=
  Submodule.span F {z : M | ∃ (r : R) (m : M),
    z = r • m - (MulOpposite.op r) • m}

/-- Every elementary bimodule commutator lies in the subspace it spans. -/
lemma mem_bimoduleCommutatorSubspace
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    (r : R) (m : M) :
    r • m - (MulOpposite.op r) • m ∈ bimoduleCommutatorSubspace F R M :=
  Submodule.subset_span ⟨r, m, rfl⟩

/-- The commutator subspace of a trivial square-zero extension splits into
ring commutators and bimodule-action commutators. -/
theorem commutatorSubspace_trivSqZeroExt
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M] :
    ZpdPaper.commutatorSubspace F (TrivSqZeroExt R M) =
      (ZpdPaper.commutatorSubspace F R).prod
        (bimoduleCommutatorSubspace F R M) := by
  apply le_antisymm
  · rw [ZpdPaper.commutatorSubspace]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨x, y, rfl⟩
    constructor
    · exact Submodule.subset_span ⟨x.fst, y.fst, rfl⟩
    · have h₁ := mem_bimoduleCommutatorSubspace (F := F) x.fst y.snd
      have h₂ := mem_bimoduleCommutatorSubspace (F := F) y.fst x.snd
      change x.fst • y.snd + (MulOpposite.op y.fst) • x.snd -
        (y.fst • x.snd + (MulOpposite.op x.fst) • y.snd) ∈
          bimoduleCommutatorSubspace F R M
      have heq : x.fst • y.snd + (MulOpposite.op y.fst) • x.snd -
          (y.fst • x.snd + (MulOpposite.op x.fst) • y.snd) =
          (x.fst • y.snd - (MulOpposite.op x.fst) • y.snd) -
            (y.fst • x.snd - (MulOpposite.op y.fst) • x.snd) := by
        abel
      rw [heq]
      exact Submodule.sub_mem _ h₁ h₂
  · have hR : ∀ r : R, r ∈ ZpdPaper.commutatorSubspace F R →
        TrivSqZeroExt.inl r ∈
          ZpdPaper.commutatorSubspace F (TrivSqZeroExt R M) := by
      intro r hr
      rw [ZpdPaper.commutatorSubspace] at hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · intro x hx
        rcases hx with ⟨r, s, rfl⟩
        refine Submodule.subset_span
          ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.inl s, ?_⟩
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_sub]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_sub, smul_zero, add_zero, sub_zero]
      · rw [TrivSqZeroExt.inl_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [TrivSqZeroExt.inl_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [TrivSqZeroExt.inl_smul]
        exact Submodule.smul_mem _ c ha
    have hM : ∀ m : M, m ∈ bimoduleCommutatorSubspace F R M →
        TrivSqZeroExt.inr m ∈
          ZpdPaper.commutatorSubspace F (TrivSqZeroExt R M) := by
      intro m hm
      rw [bimoduleCommutatorSubspace] at hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro x hx
        rcases hx with ⟨r, m, rfl⟩
        refine Submodule.subset_span
          ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.inr m, ?_⟩
        change TrivSqZeroExt.inr (r • m - (MulOpposite.op r) • m) =
          TrivSqZeroExt.inl r * TrivSqZeroExt.inr m -
            TrivSqZeroExt.inr m * TrivSqZeroExt.inl r
        rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl,
          ← TrivSqZeroExt.inr_sub]
      · rw [TrivSqZeroExt.inr_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [TrivSqZeroExt.inr_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [TrivSqZeroExt.inr_smul]
        exact Submodule.smul_mem _ c ha
    intro x hx
    have hsum := Submodule.add_mem _ (hR x.fst hx.1) (hM x.snd hx.2)
    have heq : TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd = x := by
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add]
    rw [← heq]
    exact hsum

/-- Dimension formula for commutators in a trivial square-zero extension. -/
theorem finrank_commutatorSubspace_trivSqZeroExt
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M]
    [FiniteDimensional F R] [FiniteDimensional F M] :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TrivSqZeroExt R M)) =
      Module.finrank F (ZpdPaper.commutatorSubspace F R) +
        Module.finrank F (bimoduleCommutatorSubspace F R M) := by
  rw [commutatorSubspace_trivSqZeroExt]
  let e := Submodule.prodEquiv
    (ZpdPaper.commutatorSubspace F R) (bimoduleCommutatorSubspace F R M)
  exact e.finrank_eq.trans Module.finrank_prod

/-- If the bimodule-action commutators span the whole radical layer, its full
dimension contributes to the commutator dimension of the extension. -/
theorem finrank_commutatorSubspace_trivSqZeroExt_of_top
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M]
    [FiniteDimensional F R] [FiniteDimensional F M]
    (hM : bimoduleCommutatorSubspace F R M = ⊤) :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TrivSqZeroExt R M)) =
      Module.finrank F (ZpdPaper.commutatorSubspace F R) + Module.finrank F M := by
  rw [finrank_commutatorSubspace_trivSqZeroExt, hM, finrank_top]

/-- Rank, kernel, and `W₀` data for an eight-dimensional two-sided zpd algebra,
in terms of its commutator dimension. -/
theorem table_data_of_isTwoSidedZPDAlgebra
    {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] (c : ℕ)
    (hdim : Module.finrank F A = 8)
    (hcomm : Module.finrank F (ZpdPaper.commutatorSubspace F A) = c)
    (h₂ : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F A)) = 8 + c ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) = 8 ^ 2 - 8 - c ∧
      Module.finrank F (ZpdPaper.W0 F A) = 8 ^ 2 - 8 - c := by
  have hrank := ZpdPaper.lem_rank_identity (F := F) (A := A)
  rw [hdim, hcomm] at hrank
  have hW : ZpdPaper.W0 F A = LinearMap.ker (ZpdPaper.TA F A) :=
    ZpdPaper.lem_two_sided_criterion.mp h₂
  exact ⟨hrank.1, hrank.2, by rw [hW, hrank.2]⟩

end Dim8BlockInvariants
end Zpd


namespace Zpd
namespace Dim8BlockInvariants

/-- The commutator subspace of a commutative ring is zero. -/
theorem commutatorSubspace_eq_bot_of_commutative
    (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R] :
    ZpdPaper.commutatorSubspace F R = ⊥ := by
  rw [ZpdPaper.commutatorSubspace, eq_bot_iff, Submodule.span_le]
  rintro z ⟨x, y, rfl⟩
  rw [mul_comm x y, sub_self]
  exact Submodule.zero_mem _

/-- The commutator subspace of a commutative ring has dimension zero. -/
theorem finrank_commutatorSubspace_of_commutative
    (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R] :
    Module.finrank F (ZpdPaper.commutatorSubspace F R) = 0 := by
  rw [commutatorSubspace_eq_bot_of_commutative, finrank_bot]

/-- A trivial square-zero extension has the expected additive dimension. -/
theorem finrank_trivSqZeroExt
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M]
    [FiniteDimensional F R] [FiniteDimensional F M] :
    Module.finrank F (TrivSqZeroExt R M) =
      Module.finrank F R + Module.finrank F M :=
  Module.finrank_prod

end Dim8BlockInvariants
end Zpd


namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

/-- The opposite-ring homomorphism used to twist the right action for `A₄`. -/
def a4RightHom (F : Type u) [Field F] : (F × F)ᵐᵒᵖ →+* (F × F) :=
  (RingEquiv.prodComm : (F × F) ≃+* (F × F)).toRingHom.comp
    (RingEquiv.toOpposite (F × F)).symm.toRingHom

/-- The twisted right action sends `op (r,s)` to multiplication by `(s,r)`. -/
@[simp] lemma a4RightHom_apply {F : Type u} [Field F] (r : (F × F)ᵐᵒᵖ) :
    a4RightHom F r = (r.unop.2, r.unop.1) := rfl

/-- The algebra `A₄`, presented as a trivial square-zero extension of `F × F`.
Its two radical generators are the two arrows between the two idempotents. -/
abbrev A4 (F : Type u) [Field F] : Type u := TrivSqZeroExt (F × F) (F × F)

section A4

variable {F : Type u} [Field F]

local instance (priority := 1000) a4RightSMul : SMul (F × F)ᵐᵒᵖ (F × F) :=
  SMul.comp (F × F) (a4RightHom F)

local instance a4RightModule : Module (F × F)ᵐᵒᵖ (F × F) :=
  Module.compHom (F × F) (a4RightHom F)

local instance a4SMulCommClass : SMulCommClass (F × F) (F × F)ᵐᵒᵖ (F × F) where
  smul_comm r s m := by
    change r * (a4RightHom F s * m) = a4RightHom F s * (r * m)
    ring

local instance a4ScalarTower : IsScalarTower F (F × F)ᵐᵒᵖ (F × F) where
  smul_assoc c s m := by
    change a4RightHom F (c • s) * m = c • (a4RightHom F s * m)
    have hmap : a4RightHom F (c • s) = c • a4RightHom F s := by
      apply Prod.ext <;> rfl
    rw [hmap, smul_mul_assoc]

/-- Both arrow directions occur as commutators with the corresponding
idempotent, so the `A₄` radical layer is spanned by bimodule commutators. -/
lemma a4_bimoduleCommutatorSubspace_eq_top :
    bimoduleCommutatorSubspace F (F × F) (F × F) = ⊤ := by
  apply top_unique
  rintro ⟨x, y⟩ -
  have ha : (1, 0) ∈ bimoduleCommutatorSubspace F (F × F) (F × F) := by
    have h := mem_bimoduleCommutatorSubspace (F := F)
      ((1, 0) : F × F) ((1, 0) : F × F)
    change (1, 0) * (1, 0) - (0, 1) * (1, 0) ∈
      bimoduleCommutatorSubspace F (F × F) (F × F) at h
    simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, one_mul, mul_one, zero_mul,
      sub_zero] using h
  have hb : (0, 1) ∈ bimoduleCommutatorSubspace F (F × F) (F × F) := by
    have h := mem_bimoduleCommutatorSubspace (F := F)
      ((0, 1) : F × F) ((0, 1) : F × F)
    change (0, 1) * (0, 1) - (1, 0) * (0, 1) ∈
      bimoduleCommutatorSubspace F (F × F) (F × F) at h
    simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, one_mul, mul_one, zero_mul,
      sub_zero] using h
  have hsum := Submodule.add_mem _
    (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb)
  have heq : x • ((1, 0) : F × F) + y • ((0, 1) : F × F) = (x, y) := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
  rw [← heq]
  exact hsum

/-- The `A₄` commutator subspace has dimension two over every field. -/
lemma finrank_commutator_A4 :
    Module.finrank F (ZpdPaper.commutatorSubspace F (A4 F)) = 2 := by
  rw [finrank_commutatorSubspace_trivSqZeroExt_of_top
    a4_bimoduleCommutatorSubspace_eq_top,
    finrank_commutatorSubspace_of_commutative, zero_add,
    Module.finrank_prod, Module.finrank_self]

/-- The algebra `A₄` has dimension four over every field. -/
lemma finrank_A4 : Module.finrank F (A4 F) = 4 := by
  rw [finrank_trivSqZeroExt, Module.finrank_prod, Module.finrank_self]

/-- The commutator dimension of `M₂(F) × A₄` is five. -/
lemma finrank_commutator_matrix2_prod_A4 :
    Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × A4 F)) = 5 := by
  letI : FiniteDimensional F (A4 F) :=
    Module.finite_of_finrank_pos (by rw [finrank_A4]; norm_num)
  rw [finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field, finrank_commutator_A4]

end A4

end Dim8BlockModels
end Zpd


namespace Zpd
namespace Dim8BlockInvariants

/-- The kernel of the coefficient projection of a trivial square-zero
extension has square zero. -/
theorem trivSqZeroExt_ker_fstHom_mul_self
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M] :
    RingHom.ker (TrivSqZeroExt.fstHom F R M).toRingHom *
      RingHom.ker (TrivSqZeroExt.fstHom F R M).toRingHom = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hxf : x.fst = 0 := hx
  have hyf : y.fst = 0 := hy
  have hx' : x = TrivSqZeroExt.inr x.snd := by
    apply TrivSqZeroExt.ext
    · exact hxf
    · rfl
  have hy' : y = TrivSqZeroExt.inr y.snd := by
    apply TrivSqZeroExt.ext
    · exact hyf
    · rfl
  rw [hx', hy', TrivSqZeroExt.inr_mul_inr]
  exact Submodule.zero_mem _

/-- The coefficient subalgebra and the radical layer of a trivial square-zero
extension form a direct-sum complement pair. -/
theorem trivSqZeroExt_isSemisimpleLift
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M] :
    ZpdPaper.IsSemisimpleLift F (TrivSqZeroExt R M)
      (TrivSqZeroExt.inlAlgHom F R M).range
      (RingHom.ker (TrivSqZeroExt.fstHom F R M).toRingHom) := by
  constructor
  · rw [eq_top_iff]
    intro x _
    have hxS : TrivSqZeroExt.inl x.fst ∈
        (TrivSqZeroExt.inlAlgHom F R M).range.toSubmodule :=
      ⟨x.fst, rfl⟩
    have hxJ : TrivSqZeroExt.inr x.snd ∈
        (RingHom.ker (TrivSqZeroExt.fstHom F R M).toRingHom :
          Submodule (TrivSqZeroExt R M) (TrivSqZeroExt R M)).restrictScalars F := by
      change (TrivSqZeroExt.inr x.snd).fst = 0
      rfl
    have hsum := Submodule.add_mem _
      (Submodule.mem_sup_left hxS) (Submodule.mem_sup_right hxJ)
    have heq : TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd = x := by
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add]
    rw [← heq]
    exact hsum
  · rw [eq_bot_iff]
    intro x hx
    have hxf : x.fst = 0 := hx.2
    rw [Submodule.mem_bot]
    apply TrivSqZeroExt.ext
    · exact hxf
    · obtain ⟨r, hr⟩ := hx.1
      change x.snd = 0
      rw [← hr]
      rfl

/-- Two-sided zpd for a trivial square-zero extension, obtained by
specializing the mixed-pair lemma to its coefficient subalgebra and radical
layer. -/
theorem isTwoSidedZPDAlgebra_trivSqZeroExt_of_mixed_pair
    {F : Type u} {R : Type v} {M : Type w}
    [Field F] [Ring R] [Algebra F R] [AddCommGroup M]
    [Module F M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower F R M] [IsScalarTower F Rᵐᵒᵖ M]
    (hR2 : IsTwoSidedZPDAlgebra (K := F) (A := R))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → R)
    (he_sum : ∑ i, e i = 1)
    (he_mul : ∀ i j, e i * e j = if i = j then e i else 0)
    (he_cross : ∀ i j, i ≠ j → ∀ r : R, e i * r * e j = 0)
    (he_diag : ∀ i (m : M), e i • ((MulOpposite.op (e i)) • m) = 0) :
    IsTwoSidedZPDAlgebra (K := F) (A := TrivSqZeroExt R M) := by
  let S := (TrivSqZeroExt.inlAlgHom F R M).range
  let J := RingHom.ker (TrivSqZeroExt.fstHom F R M).toRingHom
  have hS2 : IsTwoSidedZPDAlgebra (K := F) (A := S) := by
    let eSR : R ≃ₐ[F] S :=
      AlgEquiv.ofInjective (TrivSqZeroExt.inlAlgHom F R M)
        TrivSqZeroExt.inl_injective
    exact PaperDim8.isTwoSidedZPDAlgebra_of_algEquiv_bridge eSR hR2
  apply PaperDim8.lem_mixed_pair_conditional S J
    trivSqZeroExt_isSemisimpleLift trivSqZeroExt_ker_fstHom_mul_self hS2
    (fun i => TrivSqZeroExt.inl (e i))
  · intro i
    exact ⟨e i, rfl⟩
  · have h := congrArg (TrivSqZeroExt.inlAlgHom F R M) he_sum
    rw [map_sum, map_one] at h
    exact h
  · intro i j
    rw [← TrivSqZeroExt.inl_mul, he_mul]
    split_ifs
    · rfl
    · exact TrivSqZeroExt.inl_zero M
  · intro i j hij r hr
    obtain ⟨r, rfl⟩ := hr
    change TrivSqZeroExt.inl (e i) * TrivSqZeroExt.inl r *
      TrivSqZeroExt.inl (e j) = 0
    rw [← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul, he_cross i j hij]
    exact TrivSqZeroExt.inl_zero M
  · intro i z hz
    have hzf : z.fst = 0 := hz
    have hz' : z = TrivSqZeroExt.inr z.snd := by
      apply TrivSqZeroExt.ext
      · exact hzf
      · rfl
    rw [hz', TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl]
    rw [← smul_comm (e i) (MulOpposite.op (e i)) z.snd]
    change TrivSqZeroExt.inr (e i • ((MulOpposite.op (e i)) • z.snd)) = 0
    rw [he_diag i z.snd]
    exact TrivSqZeroExt.inr_zero R

end Dim8BlockInvariants
end Zpd


namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

/-- The two coordinate idempotents in `F × F`. -/
def pairBlockIdem (F : Type u) [Field F] : Fin 2 → F × F
  | 0 => (1, 0)
  | 1 => (0, 1)

section A4TwoSided

variable {F : Type u} [Field F]

local instance (priority := 1000) a4RightSMul₂ : SMul (F × F)ᵐᵒᵖ (F × F) :=
  SMul.comp (F × F) (a4RightHom F)

local instance a4RightModule₂ : Module (F × F)ᵐᵒᵖ (F × F) :=
  Module.compHom (F × F) (a4RightHom F)

local instance a4SMulCommClass₂ : SMulCommClass (F × F) (F × F)ᵐᵒᵖ (F × F) where
  smul_comm r s m := by
    change r * (a4RightHom F s * m) = a4RightHom F s * (r * m)
    ring

local instance a4ScalarTower₂ : IsScalarTower F (F × F)ᵐᵒᵖ (F × F) where
  smul_assoc c s m := by
    change a4RightHom F (c • s) * m = c • (a4RightHom F s * m)
    have hmap : a4RightHom F (c • s) = c • a4RightHom F s := by
      apply Prod.ext <;> rfl
    rw [hmap, smul_mul_assoc]

/-- `A₄` is two-sided zero product determined over every field. -/
theorem a4_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := A4 F) := by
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
    fin_cases i
    · change ((1, 0) : F × F) * (((0, 1) : F × F) * m) = 0
      rw [← mul_assoc, show ((1, 0) : F × F) * (0, 1) = 0 by
        norm_num [Prod.ext_iff], zero_mul]
    · change ((0, 1) : F × F) * (((1, 0) : F × F) * m) = 0
      rw [← mul_assoc, show ((0, 1) : F × F) * (1, 0) = 0 by
        norm_num [Prod.ext_iff], zero_mul]

/-- `M₂(F) × A₄` is two-sided zero product determined. -/
theorem matrix2_prod_A4_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × A4 F) :=
  ZpdPaper.thm_product_2zpd.mp
    ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F, a4_isTwoSidedZPDAlgebra⟩

/-- `M₂(F) × A₄` has dimension eight. -/
lemma finrank_matrix2_prod_A4 :
    Module.finrank F (Matrix (Fin 2) (Fin 2) F × A4 F) = 8 := by
  haveI : FiniteDimensional F (A4 F) :=
    Module.finite_of_finrank_pos (by rw [finrank_A4]; norm_num)
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, finrank_A4]

/-- The rank and kernel dimensions for `M₂(F) × A₄` are `13` and `51`. -/
theorem matrix2_prod_A4_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × A4 F))) = 13 ∧
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × A4 F))) = 51 := by
  haveI : FiniteDimensional F (A4 F) :=
    Module.finite_of_finrank_pos (by rw [finrank_A4]; norm_num)
  have h := ZpdPaper.lem_rank_identity (F := F)
    (A := Matrix (Fin 2) (Fin 2) F × A4 F)
  rw [finrank_matrix2_prod_A4, finrank_commutator_matrix2_prod_A4] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `M₂(F) × A₄` is `51`. -/
theorem matrix2_prod_A4_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × A4 F)) = 51 := by
  have hW : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F × A4 F) =
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F × A4 F)) :=
    ZpdPaper.lem_two_sided_criterion.mp matrix2_prod_A4_isTwoSidedZPDAlgebra
  rw [hW, matrix2_prod_A4_rank_data.2]

end A4TwoSided

end Dim8BlockModels
end Zpd


namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

/-- The opposite-ring homomorphism selecting the second coordinate for the
right action in `B_parallel`. -/
def bParRightHom (F : Type u) [Field F] : (F × F)ᵐᵒᵖ →+* F :=
  (RingHom.snd F F).comp (RingEquiv.toOpposite (F × F)).symm.toRingHom

/-- The right scalar action in `B_parallel` uses the second coordinate. -/
@[simp] lemma bParRightHom_apply {F : Type u} [Field F] (r : (F × F)ᵐᵒᵖ) :
    bParRightHom F r = r.unop.2 := rfl

/-- The algebra `B_parallel`, a square-zero extension of `F × F` by two
parallel arrows from the first coordinate idempotent to the second. -/
abbrev BParallel (F : Type u) [Field F] : Type u :=
  TrivSqZeroExt (F × F) (Fin 2 → F)

section BParallel

variable {F : Type u} [Field F]

local instance bParLeftSMul : SMul (F × F) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst F F)

local instance bParRightSMul : SMul (F × F)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (bParRightHom F)

local instance bParLeftModule : Module (F × F) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (RingHom.fst F F)

local instance bParRightModule : Module (F × F)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (bParRightHom F)

/-- Formula for the left scalar action in `B_parallel`. -/
lemma bPar_left_smul (r : F × F) (m : Fin 2 → F) : r • m = r.1 • m := rfl

/-- Formula for the right scalar action in `B_parallel`. -/
lemma bPar_right_smul (r : (F × F)ᵐᵒᵖ) (m : Fin 2 → F) :
    r • m = r.unop.2 • m := rfl

local instance bParSMulCommClass : SMulCommClass (F × F) (F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_comm r s m := by
    simp only [bPar_left_smul, bPar_right_smul, MulOpposite.unop_op,
      smul_smul, mul_comm]

local instance bParLeftScalarTower : IsScalarTower F (F × F) (Fin 2 → F) where
  smul_assoc c r m := by
    rcases r with ⟨r₁, r₂⟩
    funext i
    change (c * r₁) * m i = c * (r₁ * m i)
    ring

local instance bParRightScalarTower : IsScalarTower F (F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc c s m := by
    rcases s with ⟨s₁, s₂⟩
    funext i
    change (c * s₂) * m i = c * (s₂ * m i)
    ring

/-- Every radical-layer element of `B_parallel` is a commutator with the first
coordinate idempotent. -/
lemma bPar_bimoduleCommutatorSubspace_eq_top :
    bimoduleCommutatorSubspace F (F × F) (Fin 2 → F) = ⊤ := by
  apply top_unique
  intro m _
  have h := mem_bimoduleCommutatorSubspace (F := F) ((1, 0) : F × F) m
  simpa only [bPar_left_smul, bPar_right_smul, MulOpposite.unop_op,
    one_smul, zero_smul, sub_zero] using h

/-- The `B_parallel` commutator subspace has dimension two. -/
lemma finrank_commutator_BParallel :
    Module.finrank F (ZpdPaper.commutatorSubspace F (BParallel F)) = 2 := by
  rw [finrank_commutatorSubspace_trivSqZeroExt_of_top
    bPar_bimoduleCommutatorSubspace_eq_top,
    finrank_commutatorSubspace_of_commutative, zero_add,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `B_parallel` has dimension four. -/
lemma finrank_BParallel : Module.finrank F (BParallel F) = 4 := by
  rw [finrank_trivSqZeroExt, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The commutator dimension of `M₂(F) × B_parallel` is five. -/
lemma finrank_commutator_matrix2_prod_BParallel :
    Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × BParallel F)) = 5 := by
  haveI : FiniteDimensional F (BParallel F) :=
    Module.finite_of_finrank_pos (by rw [finrank_BParallel]; norm_num)
  rw [finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field, finrank_commutator_BParallel]

/-- `B_parallel` is two-sided zero product determined over every field. -/
theorem bPar_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := BParallel F) := by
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
      simp only [bPar_left_smul, bPar_right_smul, pairBlockIdem,
        MulOpposite.unop_op, zero_smul, one_smul, smul_zero]

/-- `M₂(F) × B_parallel` is two-sided zero product determined. -/
theorem matrix2_prod_BParallel_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × BParallel F) :=
  ZpdPaper.thm_product_2zpd.mp
    ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F, bPar_isTwoSidedZPDAlgebra⟩

/-- `M₂(F) × B_parallel` has dimension eight. -/
lemma finrank_matrix2_prod_BParallel :
    Module.finrank F (Matrix (Fin 2) (Fin 2) F × BParallel F) = 8 := by
  haveI : FiniteDimensional F (BParallel F) :=
    Module.finite_of_finrank_pos (by rw [finrank_BParallel]; norm_num)
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, finrank_BParallel]

/-- The rank and kernel dimensions for `M₂(F) × B_parallel` are `13` and `51`. -/
theorem matrix2_prod_BParallel_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × BParallel F))) = 13 ∧
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × BParallel F))) = 51 := by
  haveI : FiniteDimensional F (BParallel F) :=
    Module.finite_of_finrank_pos (by rw [finrank_BParallel]; norm_num)
  have h := ZpdPaper.lem_rank_identity (F := F)
    (A := Matrix (Fin 2) (Fin 2) F × BParallel F)
  rw [finrank_matrix2_prod_BParallel, finrank_commutator_matrix2_prod_BParallel] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `M₂(F) × B_parallel` is `51`. -/
theorem matrix2_prod_BParallel_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × BParallel F)) = 51 := by
  have hW : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F × BParallel F) =
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F × BParallel F)) :=
    ZpdPaper.lem_two_sided_criterion.mp matrix2_prod_BParallel_isTwoSidedZPDAlgebra
  rw [hW, matrix2_prod_BParallel_rank_data.2]

end BParallel

end Dim8BlockModels
end Zpd


namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

section SemisimpleRows

variable {F : Type u} [Field F]

/-- `M₂(F) × M₂(F)` is two-sided zero product determined. -/
theorem matrix2_prod_matrix2_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) :=
  ZpdPaper.thm_product_2zpd.mp
    ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F,
      PaperDim8.matrix2_isTwoSidedZPDAlgebra F⟩

/-- The commutator dimension of `M₂(F) × M₂(F)` is six. -/
lemma finrank_commutator_matrix2_prod_matrix2 :
    Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) = 6 := by
  rw [finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field]

/-- `M₂(F) × M₂(F)` has dimension eight. -/
lemma finrank_matrix2_prod_matrix2 :
    Module.finrank F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) = 8 := by
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self]

/-- The rank and kernel dimensions for `M₂(F) × M₂(F)` are `14` and `50`. -/
theorem matrix2_prod_matrix2_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) = 14 ∧
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) = 50 := by
  have h := ZpdPaper.lem_rank_identity (F := F)
    (A := Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)
  rw [finrank_matrix2_prod_matrix2, finrank_commutator_matrix2_prod_matrix2] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `M₂(F) × M₂(F)` is `50`. -/
theorem matrix2_prod_matrix2_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) = 50 := by
  have hW : ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) =
      LinearMap.ker (ZpdPaper.TA F
        (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) :=
    ZpdPaper.lem_two_sided_criterion.mp matrix2_prod_matrix2_isTwoSidedZPDAlgebra
  rw [hW, matrix2_prod_matrix2_rank_data.2]

/-- `F⁴` is two-sided zero product determined. -/
theorem pi4_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := Fin 4 → F) :=
  MixedAux.pi_isTwoSidedZPDAlgebra (fun _ : Fin 4 => F)
    (fun _ => MixedAux.field_isTwoSidedZPDAlgebra F)

/-- `M₂(F) × F⁴` is two-sided zero product determined. -/
theorem matrix2_prod_pi4_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × (Fin 4 → F)) :=
  ZpdPaper.thm_product_2zpd.mp
    ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F, pi4_isTwoSidedZPDAlgebra⟩

/-- The commutator dimension of `M₂(F) × F⁴` is three. -/
lemma finrank_commutator_matrix2_prod_pi4 :
    Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F))) = 3 := by
  rw [finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field,
    finrank_commutatorSubspace_of_commutative, add_zero]

/-- `M₂(F) × F⁴` has dimension eight. -/
lemma finrank_matrix2_prod_pi4 :
    Module.finrank F (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F)) = 8 := by
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  norm_num

/-- The rank and kernel dimensions for `M₂(F) × F⁴` are `11` and `53`. -/
theorem matrix2_prod_pi4_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F)))) = 11 ∧
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F
      (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F)))) = 53 := by
  have h := ZpdPaper.lem_rank_identity (F := F)
    (A := Matrix (Fin 2) (Fin 2) F × (Fin 4 → F))
  rw [finrank_matrix2_prod_pi4, finrank_commutator_matrix2_prod_pi4] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `M₂(F) × F⁴` is `53`. -/
theorem matrix2_prod_pi4_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F
      (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F))) = 53 := by
  have hW : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F)) =
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F × (Fin 4 → F))) :=
    ZpdPaper.lem_two_sided_criterion.mp matrix2_prod_pi4_isTwoSidedZPDAlgebra
  rw [hW, matrix2_prod_pi4_rank_data.2]

end SemisimpleRows

end Dim8BlockModels
end Zpd


namespace Zpd
namespace Dim8BlockModels

open Dim8BlockInvariants

/-- The two block idempotents in an arbitrary direct product of two rings. -/
def prodBlockIdem (A : Type u) (B : Type v) [One A] [One B] [Zero A] [Zero B] :
    Fin 2 → A × B
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- The right scalar projection for the triangular `M₂` extension. -/
def triRightHom (F : Type u) [Field F] :
    (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ →+* F where
  toFun s := s.unop.2
  map_one' := rfl
  map_mul' _ _ := mul_comm _ _
  map_zero' := rfl
  map_add' := by
    intro x y
    simp only [MulOpposite.unop_add, Prod.snd_add]

/-- The triangular algebra `Tri(M₂(F), F², F)` as a trivial square-zero
extension. -/
abbrev TriM2 (F : Type u) [Field F] : Type u :=
  TrivSqZeroExt (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F)

section TriangularRow

variable {F : Type u} [Field F]

local instance triLeftSMul : SMul (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

local instance triRightSMul :
    SMul (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (triRightHom F)

local instance triLeftModule : Module (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

local instance triRightModule :
    Module (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (triRightHom F)

/-- The left action in the triangular model is the matrix action. -/
lemma tri_left_smul (r : Matrix (Fin 2) (Fin 2) F × F) (m : Fin 2 → F) :
    r • m = r.1 • m := rfl

/-- The right action in the triangular model is the scalar action. -/
lemma tri_right_smul (r : (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ) (m : Fin 2 → F) :
    r • m = r.unop.2 • m := rfl

local instance triSMulCommClass :
    SMulCommClass (Matrix (Fin 2) (Fin 2) F × F)
      (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_comm r s m := by
    simp only [tri_left_smul, tri_right_smul]
    exact smul_comm r.1 s.unop.2 m

local instance triLeftScalarTower :
    IsScalarTower F (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) where
  smul_assoc c r m := by
    change (c • r.1) • m = c • (r.1 • m)
    exact smul_assoc c r.1 m

local instance triRightScalarTower :
    IsScalarTower F (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc c s m := by
    change (c • s.unop.2) • m = c • (s.unop.2 • m)
    exact smul_assoc c s.unop.2 m

/-- Every vector in the triangular radical layer is a commutator with the
identity-matrix block idempotent. -/
lemma tri_bimoduleCommutatorSubspace_eq_top :
    bimoduleCommutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) = ⊤ := by
  apply top_unique
  intro m _
  have h := mem_bimoduleCommutatorSubspace (F := F)
    ((1, 0) : Matrix (Fin 2) (Fin 2) F × F) m
  simpa only [tri_left_smul, tri_right_smul, MulOpposite.unop_op,
    one_smul, zero_smul, sub_zero] using h

/-- The triangular algebra has dimension seven. -/
lemma finrank_triM2 : Module.finrank F (TriM2 F) = 7 := by
  rw [finrank_trivSqZeroExt, Module.finrank_prod, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  norm_num

local instance triFiniteDimensional : FiniteDimensional F (TriM2 F) :=
  Module.finite_of_finrank_pos (by rw [finrank_triM2]; norm_num)

/-- The triangular algebra has commutator dimension five. -/
lemma finrank_commutator_triM2 :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TriM2 F)) = 5 := by
  rw [finrank_commutatorSubspace_trivSqZeroExt_of_top
    tri_bimoduleCommutatorSubspace_eq_top,
    finrank_commutatorSubspace_prod,
    PaperDim8.finrank_commutator_matrix2_field,
    finrank_commutatorSubspace_of_commutative, add_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The triangular algebra is two-sided zero product determined. -/
theorem triM2_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := TriM2 F) := by
  have hR2 : IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F × F) :=
    ZpdPaper.thm_product_2zpd.mp
      ⟨PaperDim8.matrix2_isTwoSidedZPDAlgebra F,
        MixedAux.field_isTwoSidedZPDAlgebra F⟩
  refine isTwoSidedZPDAlgebra_trivSqZeroExt_of_mixed_pair hR2
    (prodBlockIdem (Matrix (Fin 2) (Fin 2) F) F) ?_ ?_ ?_ ?_
  · norm_num [prodBlockIdem, Fin.sum_univ_two, Prod.ext_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [prodBlockIdem, Prod.ext_iff]
  · intro i j hij r
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; exact hij rfl)
      | norm_num [prodBlockIdem, Prod.ext_iff]
  · intro i m
    fin_cases i <;>
      simp only [tri_left_smul, tri_right_smul, prodBlockIdem,
        MulOpposite.unop_op, zero_smul, one_smul]

/-- `Tri(M₂(F), F², F) × F` is two-sided zero product determined. -/
theorem triM2_prod_field_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := TriM2 F × F) :=
  ZpdPaper.thm_product_2zpd.mp
    ⟨triM2_isTwoSidedZPDAlgebra, MixedAux.field_isTwoSidedZPDAlgebra F⟩

/-- `Tri(M₂(F), F², F) × F` has dimension eight. -/
lemma finrank_triM2_prod_field : Module.finrank F (TriM2 F × F) = 8 := by
  rw [Module.finrank_prod, finrank_triM2, Module.finrank_self]

/-- `Tri(M₂(F), F², F) × F` has commutator dimension five. -/
lemma finrank_commutator_triM2_prod_field :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TriM2 F × F)) = 5 := by
  rw [finrank_commutatorSubspace_prod, finrank_commutator_triM2,
    finrank_commutatorSubspace_of_commutative, add_zero]

/-- The rank and kernel dimensions for `Tri(M₂(F), F², F) × F` are `13` and `51`. -/
theorem triM2_prod_field_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (TriM2 F × F))) = 13 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (TriM2 F × F))) = 51 := by
  have h := ZpdPaper.lem_rank_identity (F := F) (A := TriM2 F × F)
  rw [finrank_triM2_prod_field, finrank_commutator_triM2_prod_field] at h
  norm_num at h
  exact h

/-- The `W₀` dimension for `Tri(M₂(F), F², F) × F` is `51`. -/
theorem triM2_prod_field_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F (TriM2 F × F)) = 51 := by
  have hW : ZpdPaper.W0 F (TriM2 F × F) =
      LinearMap.ker (ZpdPaper.TA F (TriM2 F × F)) :=
    ZpdPaper.lem_two_sided_criterion.mp triM2_prod_field_isTwoSidedZPDAlgebra
  rw [hW, triM2_prod_field_rank_data.2]

end TriangularRow

end Dim8BlockModels
end Zpd
