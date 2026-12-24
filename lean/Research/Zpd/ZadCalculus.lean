import Research.Zpd.ZadBase

open Research.Zpd

/-!
# Calculus of zero action determined modules

This module defines the standard action `moduleAct` of a unital associative
algebra on its modules and proves the module-level form of the recalled
Hu--Xiao Lemma 3.1 (zero product determined algebras and all modules).
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad

/-- The `K`-bilinear action `A → (V → V)`, `a ↦ (v ↦ a • v)` of a unital
associative `K`-algebra `A` on a module `V`. -/
noncomputable def moduleAct (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    A →ₗ[K] V →ₗ[K] V where
  toFun := fun a =>
    { toFun := fun v => a • v
      map_add' := by intro x y; exact smul_add a x y
      map_smul' := by
        intro c x
        have h1 : a • (c • x) = a • ((algebraMap K A c) • x) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        have h2 : a • ((algebraMap K A c) • x) =
            (a * algebraMap K A c) • x := (mul_smul a (algebraMap K A c) x).symm
        have h3 : a * algebraMap K A c = algebraMap K A c * a :=
          (Algebra.commutes c a).symm
        have h4 : (algebraMap K A c * a) • x =
            (algebraMap K A c) • (a • x) := mul_smul (algebraMap K A c) a x
        have h5 : (algebraMap K A c) • (a • x) = c • (a • x) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        exact h1.trans (h2.trans (h3 ▸ (h4.trans h5))) }
  map_add' := by intro a b; ext v; exact add_smul a b v
  map_smul' := by intro c a; ext v; exact smul_assoc c a v

@[simp]
lemma moduleAct_apply {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (a : A) (v : V) : moduleAct K A V a v = a • v := rfl

/-- The zero action determined predicate for the standard module action. -/
def IsZADModule (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] : Prop :=
  IsZAD (moduleAct K A V)

lemma isZADModule_iff_ker_eq {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    IsZADModule K A V ↔
      LinearMap.ker (actTensor (moduleAct K A V)) = zadZ (moduleAct K A V) :=
  isZAD_iff_ker_eq (moduleAct K A V)

/-- The regular module action coincides with the algebra multiplication. -/
lemma moduleAct_regular {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    moduleAct K A A = mulBilin (K := K) (A := A) := by
  ext a v
  rfl

section AlgebraZPD

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Hu--Xiao Lemma 3.1, forward direction: if `A` is zero product determined
then every left `A`-module is zero action determined. -/
theorem isZADModule_of_isZPDAlgebra (hzpd : IsZPDAlgebra (K := K) (A := A))
    (V : Type*) [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    IsZADModule K A V := by
  intro f hf
  -- For each `v`, the bilinear form `(a,b) ↦ f a (b • v)` vanishes on zero
  -- products, hence factors through multiplication by zpd of `A`.
  have hbal : ∀ a v, f a v = f 1 (a • v) := by
    intro a v
    let φv : A →ₗ[K] A →ₗ[K] K :=
      { toFun := fun x =>
          { toFun := fun y => f x (y • v)
            map_add' := by intro y z; simp only [add_smul, map_add]
            map_smul' := by
              intro c y
              change f x ((c • y) • v) = c • f x (y • v)
              rw [smul_assoc c y v]
              simpa only [RingHom.id_apply] using (f x).map_smul c (y • v) }
        map_add' := by
          intro x z
          ext y
          rw [f.map_add x z]
          rfl
        map_smul' := by
          intro c x
          ext y
          rw [f.map_smul c x]
          rfl }
    have hφzero : ∀ x y : A, x * y = 0 → φv x y = 0 := by
      intro x y hxy
      apply hf
      rw [moduleAct_apply, ← mul_smul x y v, hxy, zero_smul]
    obtain ⟨τv, hτv⟩ := hzpd φv hφzero
    calc f a v = φv a 1 := by simp only [φv, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
      _ = τv (a * 1) := hτv a 1
      _ = τv (1 * a) := by rw [mul_one, one_mul]
      _ = φv 1 a := (hτv 1 a).symm
      _ = f 1 (a • v) := by simp only [φv, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨f 1, ?_⟩
  intro a v
  exact hbal a v

/-- Hu--Xiao Lemma 3.1, regular-module form: `A` is zero product determined
iff its regular left module is zero action determined. -/
theorem isZPDAlgebra_iff_regular_isZADModule :
    IsZPDAlgebra (K := K) (A := A) ↔ IsZADModule K A A := by
  constructor
  · intro hzpd
    exact isZADModule_of_isZPDAlgebra hzpd A
  · intro hreg
    unfold IsZADModule at hreg
    rw [moduleAct_regular (K := K) (A := A)] at hreg
    unfold IsZPDAlgebra
    have hzad : IsZAD (mulBilin (K := K) (A := A)) := hreg
    exact (isZPD_iff_ker_eq (mulBilin (K := K) (A := A))).mpr <| by
      have h := (isZAD_iff_ker_eq (mulBilin (K := K) (A := A))).mp hzad
      simpa only [Z2, zadZ, actTensor, tensorMul, zeroProductSet, zeroActSet] using h

end AlgebraZPD

end Zad
end Zpd
