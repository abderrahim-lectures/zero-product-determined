import Research.Zpd.ZadProd
import Research.Zpd.ZadSimple
import Research.Zpd.ZadLocal
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

open Research.Zpd

/-!
# Finite-product decomposition and the semisimple classification

This module develops the finite-product decomposition of zero action determined
modules and the classification of modules over finite-dimensional semisimple
algebras (`thm:semisimple-modules`).
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad
namespace Semi

/-! ## Finite products of algebras -/

section FiniteProduct

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra K (A i)]

/-- The product algebra `Π i, A i`. -/
abbrev PAlg (K : Type*) [Field K] (ι : Type*) (A : ι → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra K (A i)] := ∀ i, A i

/-- The `i`-th coordinate idempotent of the product algebra. -/
noncomputable def idem (i : ι) : PAlg K ι A := Pi.single i 1

@[simp] lemma idem_apply_same (i : ι) : idem (K := K) (A := A) i i = 1 := by
  simp only [idem, Pi.single_eq_same]

@[simp] lemma idem_apply_ne {i j : ι} (h : j ≠ i) :
    idem (K := K) (A := A) i j = 0 := by
  simp only [idem, Pi.single_eq_of_ne h]

lemma idem_mul_self (i : ι) :
    idem (K := K) (A := A) i * idem (K := K) (A := A) i =
      idem (K := K) (A := A) i := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Pi.mul_apply, idem_apply_same, mul_one]
  · simp only [Pi.mul_apply, idem_apply_ne h, mul_zero]

lemma idem_mul_idem_of_ne {i j : ι} (h : i ≠ j) :
    idem (K := K) (A := A) i * idem (K := K) (A := A) j = 0 := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [Pi.mul_apply, idem_apply_same, idem_apply_ne h, mul_zero,
      Pi.zero_apply]
  · simp only [Pi.mul_apply, idem_apply_ne hk, zero_mul, Pi.zero_apply]

lemma idem_mul_comm (i : ι) (a : PAlg K ι A) :
    idem (K := K) (A := A) i * a = a * idem (K := K) (A := A) i := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Pi.mul_apply, idem_apply_same, one_mul, mul_one]
  · simp only [Pi.mul_apply, idem_apply_ne h, zero_mul, mul_zero]

lemma idem_mul_single (i : ι) (a : A i) :
    idem (K := K) (A := A) i * Pi.single i a = Pi.single i a := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Pi.mul_apply, idem_apply_same, one_mul, Pi.single_eq_same]
  · simp only [Pi.mul_apply, idem_apply_ne h, zero_mul, Pi.single_eq_of_ne h]

lemma single_mul_idem (i : ι) (a : A i) :
    Pi.single i a * idem (K := K) (A := A) i = Pi.single i a := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Pi.mul_apply, idem_apply_same, mul_one, Pi.single_eq_same]
  · simp only [Pi.mul_apply, idem_apply_ne h, mul_zero, Pi.single_eq_of_ne h]

lemma single_mul_single (i : ι) (a b : A i) :
    Pi.single i a * Pi.single i b = Pi.single i (a * b) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Pi.mul_apply, Pi.single_eq_same]
  · simp only [Pi.mul_apply, Pi.single_eq_of_ne h, mul_zero]

lemma sum_idem : (∑ i : ι, idem (K := K) (A := A) i) = 1 := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.one_apply, idem]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `K`-scalars commute with the action of any element of a `K`-algebra on a
module. -/
lemma smul_K_comm_pi [AddCommGroup V] [Module K V] [Module (PAlg K ι A) V]
    [IsScalarTower K (PAlg K ι A) V] (e : PAlg K ι A) (c : K) (v : V) :
    e • (c • v) = c • (e • v) := by
  calc e • (c • v)
      = e • ((algebraMap K (PAlg K ι A)) c • v) := by
          rw [IsScalarTower.algebraMap_smul]
    _ = (e * (algebraMap K (PAlg K ι A)) c) • v := by
          rw [← mul_smul]
    _ = ((algebraMap K (PAlg K ι A)) c * e) • v := by
          rw [Algebra.commutes]
    _ = (algebraMap K (PAlg K ι A)) c • (e • v) := by
          rw [mul_smul]
    _ = c • (e • v) := by
          rw [IsScalarTower.algebraMap_smul]

section Component

variable {V : Type*} [AddCommGroup V] [Module K V]
  [Module (PAlg K ι A) V] [IsScalarTower K (PAlg K ι A) V]

/-- The `i`-th component `e_i V` of a module over a finite product algebra. -/
noncomputable def component (i : ι) : Submodule (PAlg K ι A) V where
  carrier := {v : V | idem (K := K) (A := A) i • v = v}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, smul_zero]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    calc idem (K := K) (A := A) i • (a • x)
        = (idem (K := K) (A := A) i * a) • x := by rw [← mul_smul]
      _ = (a * idem (K := K) (A := A) i) • x := by rw [idem_mul_comm]
      _ = a • (idem (K := K) (A := A) i • x) := by rw [mul_smul]
      _ = a • x := by rw [hx]

/-- The `i`-th component is a module over the `i`-th factor algebra. -/
noncomputable instance componentModule (i : ι) :
    Module (A i) (component (K := K) (A := A) (V := V) i) where
  smul a x := ⟨Pi.single i a • (x : V), by
    change idem (K := K) (A := A) i • (Pi.single i a • (x : V)) =
      Pi.single i a • (x : V)
    calc idem (K := K) (A := A) i • (Pi.single i a • (x : V))
        = (idem (K := K) (A := A) i * Pi.single i a) • (x : V) := by rw [← mul_smul]
      _ = Pi.single i a • (x : V) := by rw [idem_mul_single]⟩
  one_smul := by
    intro x
    apply Subtype.ext
    change idem (K := K) (A := A) i • (x : V) = (x : V)
    exact x.property
  mul_smul := by
    intro a b x
    apply Subtype.ext
    change Pi.single i (a * b) • (x : V) = Pi.single i a • (Pi.single i b • (x : V))
    rw [← mul_smul, single_mul_single]
  smul_zero := by
    intro a
    apply Subtype.ext
    change Pi.single i a • (0 : V) = 0
    exact smul_zero (Pi.single i a)
  smul_add := by
    intro a x y
    apply Subtype.ext
    change Pi.single i a • ((x : V) + (y : V)) =
      Pi.single i a • (x : V) + Pi.single i a • (y : V)
    exact smul_add (Pi.single i a) (x : V) (y : V)
  add_smul := by
    intro a b x
    apply Subtype.ext
    change Pi.single i (a + b) • (x : V) =
      Pi.single i a • (x : V) + Pi.single i b • (x : V)
    rw [show Pi.single i (a + b) = Pi.single i a + Pi.single i b by
      funext j
      by_cases h : j = i
      · subst h; simp only [Pi.add_apply, Pi.single_eq_same]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]]
    exact add_smul (Pi.single i a) (Pi.single i b) (x : V)
  zero_smul := by
    intro x
    apply Subtype.ext
    change Pi.single i (0 : A i) • (x : V) = 0
    have h0 : Pi.single i (0 : A i) = (0 : PAlg K ι A) := by
      funext j
      by_cases h : j = i
      · subst h; simp only [Pi.zero_apply, Pi.single_eq_same]
      · simp only [Pi.zero_apply, Pi.single_eq_of_ne h]
    rw [h0]
    exact zero_smul (PAlg K ι A) (x : V)

/-- The `K`-scalar action is compatible with the `i`-th factor action. -/
noncomputable instance componentIsScalarTower (i : ι) :
    IsScalarTower K (A i) (component (K := K) (A := A) (V := V) i) where
  smul_assoc := by
    intro c a x
    apply Subtype.ext
    change Pi.single i (c • a) • (x : V) =
      c • (Pi.single i a • (x : V))
    have hca : Pi.single i (c • a) =
        algebraMap K (PAlg K ι A) c * Pi.single i a := by
      funext j
      by_cases h : j = i
      · subst h
        simp only [Pi.mul_apply, Pi.single_eq_same, Pi.algebraMap_apply,
          Algebra.smul_def]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.algebraMap_apply,
          mul_zero]
    rw [hca, mul_smul, IsScalarTower.algebraMap_smul]

/-- The `i`-th component inherits finite dimensionality from `V`. -/
noncomputable instance componentFiniteDimensional [FiniteDimensional K V] (i : ι) :
    FiniteDimensional K (component (K := K) (A := A) (V := V) i) :=
  FiniteDimensional.of_injective
    (((component (K := K) (A := A) (V := V) i).subtype :
        component (K := K) (A := A) (V := V) i →ₗ[PAlg K ι A] V).restrictScalars K)
    Subtype.val_injective

/-- On the `i`-th component, the full product algebra acts through its `i`-th
coordinate. -/
lemma component_smul_eq_single (i : ι) (a : PAlg K ι A)
    (x : component (K := K) (A := A) (V := V) i) :
    a • x = Pi.single i (a i) • x := by
  apply Subtype.ext
  -- Decompose `a = Pi.single i (a i) + a * (1 - e_i)`.
  have hdecomp : a = Pi.single i (a i) + a * (1 - idem (K := K) (A := A) i) := by
    funext j
    by_cases h : j = i
    · subst h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        Pi.single_eq_same, idem_apply_same, sub_self, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        Pi.single_eq_of_ne h, idem_apply_ne h, sub_zero, mul_one, zero_add]
  have hkill : (1 - idem (K := K) (A := A) i) • (x : V) = 0 := by
    rw [sub_smul, one_smul]
    have hx : idem (K := K) (A := A) i • (x : V) = (x : V) := x.property
    rw [hx, sub_self]
  have hact : a • (x : V) =
      Pi.single i (a i) • (x : V) + (a * (1 - idem (K := K) (A := A) i)) • (x : V) := by
    conv_lhs => rw [hdecomp]
    rw [add_smul]
  change a • (x : V) = Pi.single i (a i) • (x : V)
  rw [hact, mul_smul, hkill, smul_zero, add_zero]

/-- On a component, the product-algebra action is the pullback of the factor
action along the surjective evaluation map. -/
theorem isZADModule_component_iff (i : ι) :
    IsZADModule K (PAlg K ι A) (component (K := K) (A := A) (V := V) i) ↔
      IsZADModule K (A i) (component (K := K) (A := A) (V := V) i) := by
  let π : PAlg K ι A →ₐ[K] A i := Pi.evalAlgHom K A i
  have hsurj : Function.Surjective π := by
    intro a
    refine ⟨Pi.single i a, ?_⟩
    simp only [π, Pi.evalAlgHom_apply, Pi.single_eq_same]
  have hact : Zad.moduleAct K (PAlg K ι A)
        (component (K := K) (A := A) (V := V) i) =
      (Zad.moduleAct K (A i) (component (K := K) (A := A) (V := V) i)).comp
        π.toLinearMap := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change a • x = Pi.single i (a i) • x
    exact component_smul_eq_single i a x
  unfold IsZADModule
  rw [hact]
  exact isZAD_comp_of_surjective π.toLinearMap hsurj
    (Zad.moduleAct K (A i) (component (K := K) (A := A) (V := V) i))

/-- The canonical projection `V → e_i V`, `v ↦ e_i v`. -/
noncomputable def componentProj (i : ι) :
    V →ₗ[PAlg K ι A] component (K := K) (A := A) (V := V) i where
  toFun v := ⟨idem (K := K) (A := A) i • v, by
    change idem (K := K) (A := A) i • (idem (K := K) (A := A) i • v) =
      idem (K := K) (A := A) i • v
    rw [← mul_smul, idem_mul_self]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change idem (K := K) (A := A) i • (x + y) =
      idem (K := K) (A := A) i • x + idem (K := K) (A := A) i • y
    rw [smul_add]
  map_smul' := by
    intro a v
    apply Subtype.ext
    change idem (K := K) (A := A) i • (a • v) =
      a • (idem (K := K) (A := A) i • v)
    calc idem (K := K) (A := A) i • (a • v)
        = (idem (K := K) (A := A) i * a) • v := by rw [← mul_smul]
      _ = (a * idem (K := K) (A := A) i) • v := by rw [idem_mul_comm]
      _ = a • (idem (K := K) (A := A) i • v) := by rw [mul_smul]

lemma componentProj_surjective (i : ι) :
    Function.Surjective (componentProj (K := K) (A := A) (V := V) i) := by
  intro x
  refine ⟨x.1, ?_⟩
  apply Subtype.ext
  exact x.property

/-- A zero action determined module over a product is zero action determined
on each factor component. -/
theorem isZADModule_component_of_isZADModule (hV : IsZADModule K (PAlg K ι A) V) (i : ι) :
    IsZADModule K (A i) (component (K := K) (A := A) (V := V) i) := by
  have hcomp : IsZADModule K (PAlg K ι A)
      (component (K := K) (A := A) (V := V) i) :=
    isZADModule_of_surjective (componentProj (K := K) (A := A) (V := V) i)
      (componentProj_surjective i) hV
  exact (isZADModule_component_iff i).mp hcomp

/-- The finite-product decomposition criterion: a module over a finite product
algebra is zero action determined iff every factor component is zero action
determined. -/
theorem isZADModule_pi_iff :
    IsZADModule K (PAlg K ι A) V ↔
      ∀ i, IsZADModule K (A i) (component (K := K) (A := A) (V := V) i) := by
  constructor
  · intro hV i
    exact isZADModule_component_of_isZADModule hV i
  · intro h
    have hA : ∀ i, IsZADModule K (PAlg K ι A)
        (component (K := K) (A := A) (V := V) i) :=
      fun i => (isZADModule_component_iff i).mpr (h i)
    apply isZADModule_of_iSup_eq_top
      (component (K := K) (A := A) (V := V)) hA
    rw [eq_top_iff]
    intro v _
    have hvsum : v = ∑ i : ι, (idem (K := K) (A := A) i • v) := by
      rw [← Finset.sum_smul, sum_idem, one_smul]
    rw [hvsum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.mem_iSup_of_mem i
    change idem (K := K) (A := A) i • (idem (K := K) (A := A) i • v) =
      idem (K := K) (A := A) i • v
    rw [← mul_smul, idem_mul_self]

/-- The canonical direct-sum decomposition `V ≃ₗ ∏ i, e_i V` of a module over a
finite product algebra, using the orthogonal central idempotents `e_i`. -/
noncomputable def componentDecompEquiv :
    V ≃ₗ[PAlg K ι A] (∀ i : ι, component (K := K) (A := A) (V := V) i) where
  toFun v i := componentProj (K := K) (A := A) (V := V) i v
  invFun w := ∑ i : ι, (w i : V)
  left_inv v := by
    change (∑ i : ι, (componentProj (K := K) (A := A) (V := V) i v : V)) = v
    have hterm : ∀ i : ι,
        (componentProj (K := K) (A := A) (V := V) i v : V) =
          idem (K := K) (A := A) i • v := fun _ => rfl
    simp only [hterm]
    rw [← Finset.sum_smul, sum_idem, one_smul]
  right_inv w := by
    funext j
    apply Subtype.ext
    change idem (K := K) (A := A) j • (∑ i : ι, (w i : V)) = (w j : V)
    rw [Finset.smul_sum]
    rw [Finset.sum_eq_single j]
    · exact (w j).property
    · intro i _ hij
      have hzero : idem (K := K) (A := A) j • (w i : V) = 0 := by
        have hi : idem (K := K) (A := A) i • (w i : V) = (w i : V) := (w i).property
        calc idem (K := K) (A := A) j • (w i : V)
            = idem (K := K) (A := A) j •
                (idem (K := K) (A := A) i • (w i : V)) := by rw [hi]
          _ = (idem (K := K) (A := A) j * idem (K := K) (A := A) i) •
                (w i : V) := by rw [← mul_smul]
          _ = (0 : PAlg K ι A) • (w i : V) := by
                rw [idem_mul_idem_of_ne (Ne.symm hij)]
          _ = 0 := zero_smul _ _
      exact hzero
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  map_add' v₁ v₂ := by
    funext i
    exact map_add (componentProj (K := K) (A := A) (V := V) i) v₁ v₂
  map_smul' a v := by
    funext i
    apply Subtype.ext
    change idem (K := K) (A := A) i • (a • v) =
      Pi.single i (a i) • (idem (K := K) (A := A) i • v)
    calc idem (K := K) (A := A) i • (a • v)
        = (idem (K := K) (A := A) i * a) • v := by rw [← mul_smul]
      _ = (a * idem (K := K) (A := A) i) • v := by
            rw [idem_mul_comm]
      _ = a • (idem (K := K) (A := A) i • v) := by rw [mul_smul]
      _ = Pi.single i (a i) • (idem (K := K) (A := A) i • v) := by
            have hsmul := component_smul_eq_single (K := K) (A := A) (V := V) i a
              (componentProj (K := K) (A := A) (V := V) i v)
            have hval := congrArg Subtype.val hsmul
            exact hval

end Component

end FiniteProduct

/-! ## Transport along algebra equivalences -/

section AlgEquivTransport

variable {K B A V : Type*} [Field K] [Ring B] [Algebra K B]
  [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
  [Module B V] [IsScalarTower K B V]

/-- Pulling back the action along an algebra equivalence preserves the zero
action determined property. -/
theorem isZADModule_congr_algEquiv (φ : B ≃ₐ[K] A)
    (hact : ∀ (b : B) (v : V), b • v = φ b • v) :
    IsZADModule K B V ↔ IsZADModule K A V := by
  have hact_eq : Zad.moduleAct K B V =
      (Zad.moduleAct K A V).comp φ.toLinearMap := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro v
    exact hact b v
  unfold IsZADModule
  rw [hact_eq]
  exact isZAD_comp_of_surjective φ.toLinearMap
    (fun x => ⟨φ.symm x, φ.apply_symm_apply x⟩) (Zad.moduleAct K A V)

/-- If `φ : B ≃ₐ[K] A` and `V` is an `A`-module, then `V` is a `B`-module via
`φ` and the scalar tower holds. -/
lemma isScalarTower_compHom_algEquiv (φ : B ≃ₐ[K] A) {V : Type*}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    letI := Module.compHom V φ.toRingHom
    IsScalarTower K B V := by
  letI : Module B V := Module.compHom V φ.toRingHom
  refine ⟨fun r b v => ?_⟩
  change φ (r • b) • v = r • (φ b • v)
  rw [map_smul]
  rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul]

end AlgEquivTransport

/-- Pulling back the action along a surjective algebra homomorphism preserves
the zero action determined property. -/
theorem isZADModule_congr_algHom {K B A V : Type*} [Field K] [Ring B] [Algebra K B]
    [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [Module B V] [IsScalarTower K B V]
    (π : B →ₐ[K] A) (hπ : Function.Surjective π)
    (hact : ∀ (b : B) (v : V), b • v = π b • v) :
    IsZADModule K B V ↔ IsZADModule K A V := by
  have hact_eq : Zad.moduleAct K B V =
      (Zad.moduleAct K A V).comp π.toLinearMap := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro v
    exact hact b v
  unfold IsZADModule
  rw [hact_eq]
  exact isZAD_comp_of_surjective π.toLinearMap hπ (Zad.moduleAct K A V)

/-! ## Modules over division algebras -/

section DivisionModule

variable {K D V : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [AddCommGroup V] [Module K V] [Module D V] [IsScalarTower K D V]

/-- For a module `V` over a division `K`-algebra `D`, every zero-action pure
tensor is zero. -/
lemma zadZ_division_module_eq_bot :
    zadZ (moduleAct K D V) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [zadZ, Submodule.span_le]
  rintro t ⟨a, v, hav, rfl⟩
  rw [moduleAct_apply] at hav
  by_cases ha : a = 0
  · subst ha
    simp only [TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  · have hunit : IsUnit a := isUnit_iff_ne_zero.mpr ha
    have hv : v = 0 := eq_zero_of_isUnit_smul_eq_zero hunit hav
    subst hv
    simp only [TensorProduct.tmul_zero]
    exact Submodule.zero_mem _

/-- The action map `D ⊗_K V → V` is surjective for a unital `D`-module. -/
lemma actTensor_division_module_surjective :
    Function.Surjective (actTensor (moduleAct K D V)) := by
  intro v
  refine ⟨(1 : D) ⊗ₜ[K] v, ?_⟩
  rw [actTensor_tmul, moduleAct_apply, one_smul]

/-- A finite-dimensional module over a division `K`-algebra `D` is zero action
determined iff `dim_K D = 1` or the module is zero. -/
theorem isZADModule_division_module_iff [FiniteDimensional K D]
    [FiniteDimensional K V] :
    IsZADModule K D V ↔ Module.finrank K D = 1 ∨ Subsingleton V := by
  rw [IsZADModule, isZAD_iff_ker_eq, zadZ_division_module_eq_bot,
    LinearMap.ker_eq_bot]
  constructor
  · intro hinj
    by_cases hV : Subsingleton V
    · exact Or.inr hV
    · left
      haveI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
      have hsurj := actTensor_division_module_surjective (K := K) (D := D) (V := V)
      have hbij : Function.Bijective (actTensor (moduleAct K D V)) := ⟨hinj, hsurj⟩
      have hfin : Module.finrank K (D ⊗[K] V) = Module.finrank K V :=
        LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)
      rw [Module.finrank_tensorProduct] at hfin
      have hpos : 0 < Module.finrank K V := Module.finrank_pos
      have hd : Module.finrank K D * Module.finrank K V =
          1 * Module.finrank K V := by
        rw [one_mul]
        exact hfin
      exact Nat.mul_right_cancel hpos hd
  · intro hor
    rcases hor with hd | hsub
    · have hsurj := actTensor_division_module_surjective (K := K) (D := D) (V := V)
      have hdim : Module.finrank K (D ⊗[K] V) = Module.finrank K V := by
        rw [Module.finrank_tensorProduct, hd, one_mul]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
    · haveI : Subsingleton V := hsub
      have hV0 : Module.finrank K V = 0 := Module.finrank_zero_iff.mpr hsub
      have hzero : Module.finrank K (D ⊗[K] V) = 0 := by
        rw [Module.finrank_tensorProduct, hV0, mul_zero]
      haveI : Subsingleton (D ⊗[K] V) :=
        (Module.finrank_zero_iff (R := K) (M := D ⊗[K] V)).mp hzero
      exact fun x y _ => Subsingleton.elim x y

end DivisionModule

/-! ## The one-by-one matrix algebra -/

section MatrixOne

/-- A module over a one-by-one matrix algebra `M_m(D)` with `m` a singleton
type (`Unique m`) is zero action determined iff `dim_K D = 1` or the module is
zero. -/
theorem isZADModule_matrix_unique_iff {K D V : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [AddCommGroup V] [Module K V] [FiniteDimensional K D]
    [FiniteDimensional K V] {m : Type*} [Unique m]
    [Module (Matrix m m D) V] [IsScalarTower K (Matrix m m D) V] :
    IsZADModule K (Matrix m m D) V ↔
      Module.finrank K D = 1 ∨ Subsingleton V := by
  let eM : Matrix m m D ≃ₐ[K] D :=
    Matrix.uniqueAlgEquiv (R := K) (A := D) (m := m)
  let eD : D ≃ₐ[K] Matrix m m D := eM.symm
  letI : Module D V := Module.compHom V eD.toRingHom
  haveI : IsScalarTower K D V := by
    refine ⟨fun r d v => ?_⟩
    change eD (r • d) • v = r • (eD d • v)
    rw [map_smul]
    rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul]
  have hD : IsZADModule K D V ↔ Module.finrank K D = 1 ∨ Subsingleton V :=
    isZADModule_division_module_iff
  exact ((isZADModule_congr_algEquiv eD (fun d v => rfl)).symm.trans hD)

/-- A chosen index of `Fin m` when `m = 1` (definition without typeclass search). -/
private def finOneIdx {m : ℕ} (hm : m = 1) : Fin m :=
  ⟨0, by rw [hm]; exact Nat.zero_lt_one⟩

/-- When `m = 1`, every index of `Fin m` is the chosen base index. -/
private lemma fin_eq_finOneIdx {m : ℕ} (hm : m = 1) (i : Fin m) :
    i = finOneIdx hm := by
  apply Fin.ext
  have hi : (i : ℕ) < m := i.isLt
  have hi1 : (i : ℕ) < 1 := (congrArg (fun k => (i : ℕ) < k) hm).mp hi
  exact Nat.lt_one_iff.mp hi1

/-- The algebra equivalence `M_m(D) ≃ₐ[K] D` when `m = 1`, phrased with the
canonical `Fin m` instances (so that it can be used without introducing a
`Unique (Fin m)` instance in the local context). -/
noncomputable def matrixAlgEquivOfEqOne {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] {m : ℕ} (hm : m = 1) :
    Matrix (Fin m) (Fin m) D ≃ₐ[K] D where
  toFun M := M (finOneIdx hm) (finOneIdx hm)
  invFun d := Matrix.of fun _ _ => d
  left_inv M := by
    ext i j
    have hi : i = finOneIdx hm := fin_eq_finOneIdx hm i
    have hj : j = finOneIdx hm := fin_eq_finOneIdx hm j
    subst hi
    subst hj
    rfl
  right_inv d := rfl
  map_mul' M N := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (finOneIdx hm)]
    · intro k _ hk
      exact absurd (fin_eq_finOneIdx hm k) hk
    · intro hnot
      exact absurd (Finset.mem_univ (finOneIdx hm)) hnot
  map_add' M N := rfl
  map_smul' c M := rfl

/-- A module over `M_m(D)` with `m = 1` is zero action determined iff
`dim_K D = 1` or the module is zero.  This is the canonical-instance version of
`isZADModule_matrix_unique_iff` used when `m` is a concrete numeral-shaped
type `Fin (n i)`. -/
theorem isZADModule_matrix_fin_one_iff {K D V : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [AddCommGroup V] [Module K V] [FiniteDimensional K D]
    [FiniteDimensional K V] {m : ℕ} (hm : m = 1)
    [Module (Matrix (Fin m) (Fin m) D) V]
    [IsScalarTower K (Matrix (Fin m) (Fin m) D) V] :
    IsZADModule K (Matrix (Fin m) (Fin m) D) V ↔
      Module.finrank K D = 1 ∨ Subsingleton V := by
  let eM : Matrix (Fin m) (Fin m) D ≃ₐ[K] D := matrixAlgEquivOfEqOne hm
  let eD : D ≃ₐ[K] Matrix (Fin m) (Fin m) D := eM.symm
  letI : Module D V := Module.compHom V eD.toRingHom
  haveI : IsScalarTower K D V := by
    refine ⟨fun r d v => ?_⟩
    change eD (r • d) • v = r • (eD d • v)
    rw [map_smul]
    rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul]
  have hD : IsZADModule K D V ↔ Module.finrank K D = 1 ∨ Subsingleton V :=
    isZADModule_division_module_iff
  exact ((isZADModule_congr_algEquiv eD (fun d v => rfl)).symm.trans hD)

end MatrixOne

/-! ## Simple modules over matrix algebras -/

section MatrixSimpleModule

variable {D : Type*} [DivisionRing D] {n : ℕ} [NeZero n]

/-- The natural module `D^n` of `M_n(D)` is simple. -/
theorem isSimpleModule_matrix_vec :
    IsSimpleModule (Matrix (Fin n) (Fin n) D) (Fin n → D) := by
  classical
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  constructor
  · -- Nontriviality: `Pi.single 0 1` is nonzero.
    refine ⟨⟨0, Pi.single 0 1, ?_⟩⟩
    intro h0
    have h := congrFun h0 (0 : Fin n)
    simp only [Pi.zero_apply, Pi.single_eq_same] at h
    exact one_ne_zero h.symm
  · intro v hv w
    -- Choose a nonzero coordinate of `v`.
    have hk : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    rcases hk with ⟨k, hkv⟩
    -- Build the matrix acting as `w` on `v`.
    let A : Matrix (Fin n) (Fin n) D := fun i j =>
      if j = k then w i * (v k)⁻¹ else 0
    refine ⟨A, ?_⟩
    funext i
    change (A • v) i = w i
    rw [Matrix.smul_eq_mulVec, Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_eq_single k]
    · have hAk : A i k = w i * (v k)⁻¹ := by
        change (if k = k then w i * (v k)⁻¹ else 0) = w i * (v k)⁻¹
        rw [if_pos rfl]
      rw [hAk, mul_assoc, inv_mul_cancel₀ hkv, mul_one]
    · intro j _ hjk
      have hAj : A i j = 0 := by
        change (if j = k then w i * (v k)⁻¹ else 0) = 0
        rw [if_neg hjk]
      rw [hAj, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot

end MatrixSimpleModule

/-! ## Finite-dimensional semisimple algebras -/

section SemisimpleProduct

universe u

variable {K : Type u} [Field K] {r : ℕ}
  {D : Fin r → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  [∀ i, FiniteDimensional K (D i)]
  {n : Fin r → ℕ} [∀ i, NeZero (n i)]

/-- The `i`-th matrix factor `M_{n_i}(D_i)`. -/
abbrev MatFam (K : Type u) [Field K] {r : ℕ} (D : Fin r → Type u)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)] (n : Fin r → ℕ)
    (i : Fin r) : Type u :=
  Matrix (Fin (n i)) (Fin (n i)) (D i)

/-- The natural simple module `S_i = D_i^{n_i}`. -/
abbrev SimpleMod (D : Fin r → Type u) [∀ i, DivisionRing (D i)] (n : Fin r → ℕ)
    (i : Fin r) : Type u :=
  Fin (n i) → D i

/-- The natural simple module is finite dimensional over `K`. -/
noncomputable instance simpleModFiniteDimensional {K : Type u} [Field K] {r : ℕ}
    {D : Fin r → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    [∀ i, FiniteDimensional K (D i)] (n : Fin r → ℕ) (i : Fin r) :
    FiniteDimensional K (SimpleMod D n i) := by
  change FiniteDimensional K (Fin (n i) → D i)
  infer_instance

/-- The product algebra `A = Π i, M_{n_i}(D_i)`. -/
abbrev SemiAlg (K : Type u) [Field K] {r : ℕ} (D : Fin r → Type u)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)] (n : Fin r → ℕ) : Type u :=
  PAlg K (Fin r) (MatFam K D n)

/-- `S_i` as a module over the product algebra via evaluation at `i`. -/
noncomputable instance simplePModule {K : Type u} [Field K] {r : ℕ}
    {D : Fin r → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (n : Fin r → ℕ) (i : Fin r) :
    Module (SemiAlg K D n) (SimpleMod D n i) :=
  Module.compHom (SimpleMod D n i)
    (Pi.evalRingHom (fun j => MatFam K D n j) i)

/-- The scalar tower for `S_i` viewed over the product algebra. -/
noncomputable instance simplePModuleIsScalarTower {K : Type u} [Field K] {r : ℕ}
    {D : Fin r → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (n : Fin r → ℕ) (i : Fin r) :
    IsScalarTower K (SemiAlg K D n) (SimpleMod D n i) where
  smul_assoc := by
    intro c p v
    let π : SemiAlg K D n →ₐ[K] MatFam K D n i :=
      Pi.evalAlgHom K (fun j => MatFam K D n j) i
    change π (c • p) • v = c • (π p • v)
    rw [map_smul]
    rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul]

/-- The evaluation map on the product algebra is surjective. -/
lemma evalAlgHom_surjective {K : Type u} [Field K] {r : ℕ}
    {D : Fin r → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
    (n : Fin r → ℕ) (i : Fin r) :
    Function.Surjective (Pi.evalAlgHom K (fun j => MatFam K D n j) i) := by
  intro a
  refine ⟨Pi.single i a, ?_⟩
  simp only [Pi.evalAlgHom_apply, Pi.single_eq_same]

/-- The action of the product algebra on `S_i` is the pullback of the factor
action along evaluation. -/
theorem isZADModule_simple_iff_factor (i : Fin r) :
    IsZADModule K (SemiAlg K D n) (SimpleMod D n i) ↔
      IsZADModule K (MatFam K D n i) (SimpleMod D n i) := by
  let π : SemiAlg K D n →ₐ[K] MatFam K D n i :=
    Pi.evalAlgHom K (fun j => MatFam K D n j) i
  exact isZADModule_congr_algHom π (evalAlgHom_surjective n i)
    (fun p v => rfl)

/-- `thm:semisimple-modules` (i): the simple module `S_i` is zero action
determined iff it is not the case that `n_i = 1` and `dim_K D_i > 1`. -/
theorem simple_isZADModule_iff (i : Fin r) :
    IsZADModule K (SemiAlg K D n) (SimpleMod D n i) ↔
      ¬ (n i = 1 ∧ 1 < Module.finrank K (D i)) := by
  rw [isZADModule_simple_iff_factor]
  by_cases hn1 : n i = 1
  · -- `M_1(D_i)` case.
    change IsZADModule K (Matrix (Fin (n i)) (Fin (n i)) (D i))
        (SimpleMod D n i) ↔
      ¬ (n i = 1 ∧ 1 < Module.finrank K (D i))
    have hiff := isZADModule_matrix_fin_one_iff (K := K) (D := D i)
      (V := SimpleMod D n i) (m := n i) hn1
    have hnotSub : ¬ Subsingleton (SimpleMod D n i) := by
      intro hsub
      haveI : Subsingleton (SimpleMod D n i) := hsub
      haveI : Subsingleton (D i) :=
        ⟨fun x y => congrFun (Subsingleton.elim
          (fun _ : Fin (n i) => x) (fun _ : Fin (n i) => y)) 0⟩
      exact one_ne_zero (Subsingleton.elim (0 : D i) 1).symm
    constructor
    · intro hz
      rcases hiff.mp hz with hd | hsub
      · intro hcon
        rw [hd] at hcon
        exact lt_irrefl 1 hcon.2
      · exact absurd hsub hnotSub
    · intro hnot
      refine hiff.mpr (Or.inl ?_)
      apply le_antisymm
      · exact Nat.le_of_not_gt (fun hgt => hnot ⟨hn1, hgt⟩)
      · exact Nat.succ_le_of_lt (Module.finrank_pos (R := K) (M := D i))
  · -- `n_i ≥ 2` case: every module over `M_n(D_i)` is zero action determined.
    change IsZADModule K (Matrix (Fin (n i)) (Fin (n i)) (D i))
        (SimpleMod D n i) ↔
      ¬ (n i = 1 ∧ 1 < Module.finrank K (D i))
    have hnpos : 0 < n i := Nat.pos_of_ne_zero (NeZero.ne (n i))
    have hle : 1 ≤ n i := Nat.succ_le_of_lt hnpos
    have hlt : 1 < n i := lt_of_le_of_ne hle (Ne.symm hn1)
    have hn2 : 2 ≤ n i := Nat.succ_le_of_lt hlt
    have hz := matrix_all_modules_zad_division (K := K) (D := D i) hn2
      (SimpleMod D n i)
    constructor
    · intro _ hcon
      exact hn1 hcon.1
    · intro _
      exact hz

/-- A module over the product algebra `A = Π i, M_{n_i}(D_i)` is zero action
determined iff every component at a `1 × 1` factor with `dim_K D_i > 1`
vanishes. -/
theorem isZADModule_product_iff (V : Type u) [AddCommGroup V] [Module K V]
    [Module (SemiAlg K D n) V] [IsScalarTower K (SemiAlg K D n) V]
    [FiniteDimensional K V] :
    IsZADModule K (SemiAlg K D n) V ↔
      ∀ i : Fin r, n i = 1 → 1 < Module.finrank K (D i) →
        Subsingleton (component (K := K) (A := MatFam K D n) (V := V) i) := by
  rw [isZADModule_pi_iff]
  apply forall_congr'
  intro i
  letI hmod : Module (Matrix (Fin (n i)) (Fin (n i)) (D i))
      (component (K := K) (A := MatFam K D n) (V := V) i) :=
    componentModule (K := K) (A := MatFam K D n) (V := V) i
  letI htower : IsScalarTower K (Matrix (Fin (n i)) (Fin (n i)) (D i))
      (component (K := K) (A := MatFam K D n) (V := V) i) :=
    componentIsScalarTower (K := K) (A := MatFam K D n) (V := V) i
  by_cases hn1 : n i = 1
  · change IsZADModule K (Matrix (Fin (n i)) (Fin (n i)) (D i))
        (component (K := K) (A := MatFam K D n) (V := V) i) ↔
      (n i = 1 → 1 < Module.finrank K (D i) →
        Subsingleton (component (K := K) (A := MatFam K D n) (V := V) i))
    have hiff := isZADModule_matrix_fin_one_iff (K := K) (D := D i)
      (V := component (K := K) (A := MatFam K D n) (V := V) i)
      (m := n i) hn1
    constructor
    · intro hz
      rcases hiff.mp hz with hd | hsub
      · intro _ hgt
        rw [hd] at hgt
        exact absurd hgt (lt_irrefl 1)
      · intro _ _
        exact hsub
    · intro hcond
      by_cases hgt : 1 < Module.finrank K (D i)
      · exact hiff.mpr (Or.inr (hcond hn1 hgt))
      · refine hiff.mpr (Or.inl ?_)
        apply le_antisymm
        · exact Nat.le_of_not_gt hgt
        · exact Nat.succ_le_of_lt (Module.finrank_pos (R := K) (M := D i))
  · change IsZADModule K (Matrix (Fin (n i)) (Fin (n i)) (D i))
        (component (K := K) (A := MatFam K D n) (V := V) i) ↔
      (n i = 1 → 1 < Module.finrank K (D i) →
        Subsingleton (component (K := K) (A := MatFam K D n) (V := V) i))
    have hnpos : 0 < n i := Nat.pos_of_ne_zero (NeZero.ne (n i))
    have hle : 1 ≤ n i := Nat.succ_le_of_lt hnpos
    have hlt : 1 < n i := lt_of_le_of_ne hle (Ne.symm hn1)
    have hn2 : 2 ≤ n i := Nat.succ_le_of_lt hlt
    have hz := matrix_all_modules_zad_division (K := K) (D := D i) hn2
      (component (K := K) (A := MatFam K D n) (V := V) i)
    constructor
    · intro _ hn _
      exact absurd hn hn1
    · intro _
      exact hz

/-- `thm:semisimple-modules` (iii): every finite-dimensional module over
`A = Π i, M_{n_i}(D_i)` is zero action determined iff every factor has
`n_i > 1` or `D_i = F`. -/
theorem all_modules_product_zad_iff :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module (SemiAlg K D n) V]
        [IsScalarTower K (SemiAlg K D n) V] [FiniteDimensional K V],
        IsZADModule K (SemiAlg K D n) V) ↔
      ∀ i : Fin r, 1 < n i ∨ Module.finrank K (D i) = 1 := by
  constructor
  · intro hall i
    by_cases hn1 : n i = 1
    · by_cases hd : 1 < Module.finrank K (D i)
      · exfalso
        have hnot : ¬ IsZADModule K (SemiAlg K D n) (SimpleMod D n i) := by
          intro hz
          exact (simple_isZADModule_iff (K := K) (D := D) (n := n) i).mp hz ⟨hn1, hd⟩
        exact hnot (hall (SimpleMod D n i))
      · right
        apply le_antisymm
        · exact Nat.le_of_not_gt hd
        · exact Nat.succ_le_of_lt (Module.finrank_pos (R := K) (M := D i))
    · left
      have hnpos : 0 < n i := Nat.pos_of_ne_zero (NeZero.ne (n i))
      have hle : 1 ≤ n i := Nat.succ_le_of_lt hnpos
      exact lt_of_le_of_ne hle (Ne.symm hn1)
  · intro hfac V _ _ _ _ _
    rw [isZADModule_product_iff]
    intro i hni hdi
    have h := hfac i
    rcases h with hgt | hd
    · exfalso
      rw [hni] at hgt
      exact lt_irrefl 1 hgt
    · have hlt : ¬ 1 < Module.finrank K (D i) := by
        rw [hd]
        exact lt_irrefl 1
      exact absurd hdi hlt


/-! ## Arbitrary finite-dimensional semisimple algebras -/

section ArbitrarySemisimple

variable {K : Type u} [Field K]
variable {r : ℕ} {D : Fin r → Type u}
  [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  [∀ i, FiniteDimensional K (D i)]
  {n : Fin r → ℕ} [∀ i, NeZero (n i)]
variable {A : Type u} [Ring A] [Algebra K A]

/-- The `i`-th central idempotent in the product algebra `Π M_{n_i}(D_i)`. -/
noncomputable def semiIdem (i : Fin r) : SemiAlg K D n :=
  idem (K := K) (A := MatFam K D n) i

/-- A factor component of a module over a product algebra is a subsingleton
if and only if the corresponding central idempotent acts by zero on every
vector. -/
lemma component_subsingleton_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    {V : Type*} [AddCommGroup V] [Module K V] [Module (PAlg K ι B) V]
    [IsScalarTower K (PAlg K ι B) V] (i : ι) :
    Subsingleton (component (K := K) (A := B) (V := V) i) ↔
      ∀ v : V, idem (K := K) (A := B) i • v = 0 := by
  constructor
  · intro hsub v
    -- `e_i v` belongs to the `i`-th component, and so does `0`.
    have hmem : idem (K := K) (A := B) i • v ∈
        component (K := K) (A := B) (V := V) i := by
      change idem (K := K) (A := B) i •
          (idem (K := K) (A := B) i • v) = idem (K := K) (A := B) i • v
      rw [← mul_smul, idem_mul_self]
    have hzero : (0 : V) ∈ component (K := K) (A := B) (V := V) i :=
      (component (K := K) (A := B) (V := V) i).zero_mem
    haveI := hsub
    have heq : (⟨idem (K := K) (A := B) i • v, hmem⟩ :
        component (K := K) (A := B) (V := V) i) =
        ⟨(0 : V), hzero⟩ := Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  · intro hv
    constructor
    intro x y
    apply Subtype.ext
    -- On a component, `e_i` acts as the identity; if `e_i` kills all vectors,
    -- both elements are zero.
    have hx : idem (K := K) (A := B) i • (x : V) = (x : V) := x.property
    have hy : idem (K := K) (A := B) i • (y : V) = (y : V) := y.property
    have hx0 : (x : V) = 0 := by rw [← hx, hv (x : V)]
    have hy0 : (y : V) = 0 := by rw [← hy, hv (y : V)]
    rw [hx0, hy0]

/-- Transport of the ZAD property along a Wedderburn decomposition, when the
product-algebra action agrees with the original action through `e`. -/
theorem isZADModule_congr_semiAlg (e : A ≃ₐ[K] SemiAlg K D n)
    (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [Module (SemiAlg K D n) V]
    [IsScalarTower K (SemiAlg K D n) V]
    (hact : ∀ (a : A) (v : V), a • v = e a • v) :
    IsZADModule K A V ↔ IsZADModule K (SemiAlg K D n) V :=
  isZADModule_congr_algEquiv (B := A) (A := SemiAlg K D n) e hact

/-- `thm:semisimple-modules` (i): the `i`-th simple module, with its `A`-module
structure compatible with `e`, is zero action determined exactly when its
factor is not `M_1(D_i)` with `dim_K D_i > 1`. -/
theorem simple_isZADModule_iff_of_algEquiv (e : A ≃ₐ[K] SemiAlg K D n)
    (i : Fin r) [Module A (SimpleMod D n i)]
    [IsScalarTower K A (SimpleMod D n i)]
    (hact : ∀ (a : A) (v : SimpleMod D n i), a • v = e a • v) :
    IsZADModule K A (SimpleMod D n i) ↔
      ¬ (n i = 1 ∧ 1 < Module.finrank K (D i)) := by
  have hiff : IsZADModule K A (SimpleMod D n i) ↔
      IsZADModule K (SemiAlg K D n) (SimpleMod D n i) :=
    isZADModule_congr_algEquiv (B := A) (A := SemiAlg K D n) e hact
  exact hiff.trans (simple_isZADModule_iff (K := K) (D := D) (n := n) i)

/-- `thm:semisimple-modules` (ii): a finite-dimensional module is zero action
determined exactly when every bad factor component (with `n_i = 1` and
`dim_K D_i > 1`) vanishes. -/
theorem isZADModule_iff_of_algEquiv (e : A ≃ₐ[K] SemiAlg K D n)
    (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] :
    IsZADModule K A V ↔
      ∀ i : Fin r, n i = 1 → 1 < Module.finrank K (D i) →
        ∀ v : V, e.symm (semiIdem (K := K) (D := D) (n := n) i) • v = 0 := by
  classical
  letI : Module (SemiAlg K D n) V := Module.compHom V e.symm.toRingHom
  haveI : IsScalarTower K (SemiAlg K D n) V :=
    isScalarTower_compHom_algEquiv (K := K) (B := SemiAlg K D n)
      (A := A) (V := V) e.symm
  have hiff : IsZADModule K A V ↔ IsZADModule K (SemiAlg K D n) V := by
    refine isZADModule_congr_algEquiv (B := A) (A := SemiAlg K D n) e ?_
    intro a v
    change a • v = e.symm (e a) • v
    rw [e.symm_apply_apply]
  rw [hiff, isZADModule_product_iff (K := K) (D := D) (n := n) V]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hn1
  apply imp_congr_right
  intro hdi
  have hcomp := component_subsingleton_iff (K := K) (ι := Fin r)
    (B := MatFam K D n) (V := V) i
  rw [hcomp]
  apply forall_congr'
  intro v
  rfl

/-- `thm:semisimple-modules` (iii): every finite-dimensional module over the
algebra is zero action determined exactly when no factor is `M_1(D_i)` with
`dim_K D_i > 1`. -/
theorem all_modules_zad_iff_of_algEquiv (e : A ≃ₐ[K] SemiAlg K D n) :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
        [IsScalarTower K A V] [FiniteDimensional K V],
        IsZADModule K A V) ↔
      ∀ i : Fin r, 1 < n i ∨ Module.finrank K (D i) = 1 := by
  constructor
  · intro hall
    refine (all_modules_product_zad_iff (K := K) (D := D) (n := n)).mp ?_
    intro V _ _ _ _ _
    letI : Module A V := Module.compHom V e.toRingHom
    haveI : IsScalarTower K A V :=
      isScalarTower_compHom_algEquiv (K := K) (B := A)
        (A := SemiAlg K D n) (V := V) e
    have hiff : IsZADModule K A V ↔ IsZADModule K (SemiAlg K D n) V := by
      refine isZADModule_congr_algEquiv (B := A) (A := SemiAlg K D n) e ?_
      intro a v
      rfl
    exact hiff.mp (hall V)
  · intro hfac V _ _ _ _ _
    letI : Module (SemiAlg K D n) V := Module.compHom V e.symm.toRingHom
    haveI : IsScalarTower K (SemiAlg K D n) V :=
      isScalarTower_compHom_algEquiv (K := K) (B := SemiAlg K D n)
        (A := A) (V := V) e.symm
    have hprod : IsZADModule K (SemiAlg K D n) V :=
      (all_modules_product_zad_iff (K := K) (D := D) (n := n)).mpr hfac V
    have hiff : IsZADModule K A V ↔ IsZADModule K (SemiAlg K D n) V := by
      refine isZADModule_congr_algEquiv (B := A) (A := SemiAlg K D n) e ?_
      intro a v
      change a • v = e.symm (e a) • v
      rw [e.symm_apply_apply]
    exact hiff.mpr hprod

/-- Wedderburn--Artin decomposition of a finite-dimensional semisimple
`K`-algebra, using Mathlib's
`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite`. -/
theorem exists_wedderburn_decomposition {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A] :
    ∃ (r : ℕ) (D : Fin r → Type u) (n : Fin r → ℕ)
      (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra K (D i))
      (_ : ∀ i, FiniteDimensional K (D i)) (_ : ∀ i, NeZero (n i)),
      Nonempty (A ≃ₐ[K] ∀ i : Fin r,
        Matrix (Fin (n i)) (Fin (n i)) (D i)) := by
  classical
  obtain ⟨r, D, n, hD, hAlg, hFin, hn, hE⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite
      (R₀ := K) (R := A)
  exact ⟨r, D, n, hD, hAlg, hFin, hn, hE⟩

end ArbitrarySemisimple

end SemisimpleProduct

end Semi
end Zad
end Zpd

/-! ## Paper-facing wrappers for `thm:semisimple-modules` -/

namespace Zpd
namespace PaperZadModules

universe u

/-- Theorem `thm:semisimple-modules` (i), for a fixed Wedderburn
decomposition. -/
theorem paper_thm_semisimple_modules_part_i {K : Type u} [Field K]
    {r : ℕ} {D : Fin r → Type u} [∀ i, DivisionRing (D i)]
    [∀ i, Algebra K (D i)] [∀ i, FiniteDimensional K (D i)]
    {n : Fin r → ℕ} [∀ i, NeZero (n i)]
    {A : Type u} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] Zad.Semi.SemiAlg K D n) (i : Fin r)
    [Module A (Zad.Semi.SimpleMod D n i)]
    [IsScalarTower K A (Zad.Semi.SimpleMod D n i)]
    (hact : ∀ (a : A) (v : Zad.Semi.SimpleMod D n i), a • v = e a • v) :
    Zad.IsZADModule K A (Zad.Semi.SimpleMod D n i) ↔
      ¬ (n i = 1 ∧ 1 < Module.finrank K (D i)) :=
  Zad.Semi.simple_isZADModule_iff_of_algEquiv e i hact

/-- Theorem `thm:semisimple-modules` (ii), for a fixed Wedderburn
decomposition: the module is zero action determined iff every bad factor
component vanishes. -/
theorem paper_thm_semisimple_modules_part_ii {K : Type u} [Field K]
    {r : ℕ} {D : Fin r → Type u} [∀ i, DivisionRing (D i)]
    [∀ i, Algebra K (D i)] [∀ i, FiniteDimensional K (D i)]
    {n : Fin r → ℕ} [∀ i, NeZero (n i)]
    {A : Type u} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] Zad.Semi.SemiAlg K D n)
    (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] :
    Zad.IsZADModule K A V ↔
      ∀ i : Fin r, n i = 1 → 1 < Module.finrank K (D i) →
        ∀ v : V,
          e.symm (Zad.Semi.semiIdem (K := K) (D := D) (n := n) i) • v = 0 :=
  Zad.Semi.isZADModule_iff_of_algEquiv e V

/-- Theorem `thm:semisimple-modules` (iii), for a fixed Wedderburn
decomposition: every finite-dimensional module is zero action determined iff
no factor is `M_1(D_i)` with `dim_K D_i > 1`. -/
theorem paper_thm_semisimple_modules_part_iii {K : Type u} [Field K]
    {r : ℕ} {D : Fin r → Type u} [∀ i, DivisionRing (D i)]
    [∀ i, Algebra K (D i)] [∀ i, FiniteDimensional K (D i)]
    {n : Fin r → ℕ} [∀ i, NeZero (n i)]
    {A : Type u} [Ring A] [Algebra K A]
    (e : A ≃ₐ[K] Zad.Semi.SemiAlg K D n) :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
        [IsScalarTower K A V] [FiniteDimensional K V],
        Zad.IsZADModule K A V) ↔
      ∀ i : Fin r, 1 < n i ∨ Module.finrank K (D i) = 1 :=
  Zad.Semi.all_modules_zad_iff_of_algEquiv e

/-- Wedderburn--Artin existence step for `thm:semisimple-modules`: every
finite-dimensional semisimple `K`-algebra is a finite product of matrix
algebras over finite-dimensional division `K`-algebras. -/
theorem paper_thm_semisimple_wedderburn_decomposition {K A : Type u} [Field K]
    [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A] :
    ∃ (r : ℕ) (D : Fin r → Type u) (n : Fin r → ℕ)
      (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra K (D i))
      (_ : ∀ i, FiniteDimensional K (D i)) (_ : ∀ i, NeZero (n i)),
      Nonempty (A ≃ₐ[K] ∀ i : Fin r,
        Matrix (Fin (n i)) (Fin (n i)) (D i)) :=
  Zad.Semi.exists_wedderburn_decomposition

end PaperZadModules
end Zpd