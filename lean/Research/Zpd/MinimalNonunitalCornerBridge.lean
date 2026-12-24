import Research.Zpd.MinimalNonunitalItem10
import Research.Zpd.MinimalNonunitalNilpotentCorners
import Research.Zpd.MinimalNonunitalPeirceDefect2

/-!
# Peirce corner algebra and specialization of `lem:nilpotent-corners` (r=2,3)

This module turns the corner `C = A22 e` of an idempotent `e` into a
`NonUnitalSubalgebra K A`, identifies its square with `cornerSquare e`, and
specializes the abstract nilpotent-corner classifications
`Zpd.MinimalF.nilpotent_corner_r2` and `Zpd.MinimalF.nilpotent_corner_r3`
to this corner.  The resulting statements expose single products with factors
in `A22 e`, which is the form consumed by `lem:no-idempotent`.
-/

open scoped TensorProduct
open Zpd.MinimalF
open Zpd.PaperMinimalNonunital.Peirce
open Zpd.PaperMinimalNonunital.Item10

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Zpd.PaperMinimalNonunital.Item10

section CornerAlgebra

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The Peirce corner `C = A22 e` as a nonunital subalgebra of `A`. -/
noncomputable def cornerSubalgebra (e : A) : NonUnitalSubalgebra K A where
  carrier := A22 (K := K) e
  zero_mem' := (A22 (K := K) e).zero_mem
  add_mem' := fun hx hy => (A22 (K := K) e).add_mem hx hy
  mul_mem' := fun {x y} hx hy => A22_mul_A22 (K := K) hx hy
  smul_mem' := fun r {x} hx => (A22 (K := K) e).smul_mem r hx

@[simp] lemma mem_cornerSubalgebra {e : A} {x : A} :
    x ∈ cornerSubalgebra (K := K) e ↔ x ∈ A22 (K := K) e := Iff.rfl

/-- Inclusion of the corner algebra `C = A22 e` into `A`, as a linear map. -/
noncomputable def cornerIncl (e : A) :
    cornerSubalgebra (K := K) e →ₗ[K] A where
  toFun x := (x : A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma cornerIncl_apply (e : A) (x : cornerSubalgebra (K := K) e) :
    cornerIncl (K := K) e x = (x : A) := rfl

/-- The square of the corner algebra agrees with `cornerSquare e`. -/
theorem cornerSquare_eq_map_powSubmodule_two (e : A) :
    cornerSquare (K := K) e =
      Submodule.map (cornerIncl (K := K) e)
        (powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2) := by
  classical
  rw [powSubmodule_two_eq_span_mul (K := K) (A := cornerSubalgebra (K := K) e),
    Submodule.map_span]
  unfold cornerSquare
  congr 1
  ext t
  constructor
  · rintro ⟨c, d, hc, hd, rfl⟩
    refine ⟨⟨c, hc⟩ * ⟨d, hd⟩, ⟨⟨c, hc⟩, ⟨d, hd⟩, rfl⟩, ?_⟩
    rfl
  · rintro ⟨z, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨(x : A), (y : A), x.2, y.2, rfl⟩

lemma cornerSquare_ne_bot_iff (e : A) :
    cornerSquare (K := K) e ≠ ⊥ ↔
      powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 ≠ ⊥ := by
  rw [cornerSquare_eq_map_powSubmodule_two]
  constructor
  · intro hmap hbot
    apply hmap
    rw [hbot, Submodule.map_bot]
  · intro hpow hmap
    apply hpow
    have hle : powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 ≤
        LinearMap.ker (cornerIncl (K := K) e) := by
      intro z hz
      have hzmap : cornerIncl (K := K) e z ∈
          Submodule.map (cornerIncl (K := K) e)
            (powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2) :=
        Submodule.mem_map.mpr ⟨z, hz, rfl⟩
      rw [hmap] at hzmap
      exact (Submodule.mem_bot K).mp hzmap
    have hzero : ∀ z ∈ powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2,
        z = 0 := by
      intro z hz
      have h := hle hz
      apply Subtype.ext
      have h' : (z : A) = 0 := by simpa only [LinearMap.mem_ker, cornerIncl_apply] using h
      exact h'
    exact le_antisymm (fun z hz => (Submodule.mem_bot K).mpr (hzero z hz)) bot_le

/-- The corner algebra is finite-dimensional when the ambient algebra is. -/
noncomputable instance cornerSubalgebraFiniteDimensional [FiniteDimensional K A]
    (e : A) : FiniteDimensional K (cornerSubalgebra (K := K) e) :=
  FiniteDimensional.finiteDimensional_submodule
    (cornerSubalgebra (K := K) e).toSubmodule


section CornerSpecializations

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Specialization of `nilpotent_corner_r2` to a Peirce corner `A22 e`. -/
theorem corner_nilpotent_r2 [FiniteDimensional K A] {e : A} (he : IsIdem e)
    (hnil : IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e))
    (hdim : Module.finrank K (cornerSubalgebra (K := K) e) = 2)
    (hsq : cornerSquare (K := K) e ≠ ⊥) :
    ∃ a : A, a ∈ A22 (K := K) e ∧ a * a ≠ 0 ∧ a * (a * a) = 0 ∧
      cornerSquare (K := K) e = Submodule.span K {a * a} ∧
      (∀ x : A, x ∈ A22 (K := K) e →
        ∃ c d : K, x = c • a + d • (a * a)) ∧
      (∀ t : A, t ∈ cornerSquare (K := K) e →
        ∃ x y : A, x ∈ A22 (K := K) e ∧ y ∈ A22 (K := K) e ∧ x * y = t) := by
  classical
  have hsqC : powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 ≠ ⊥ :=
    (cornerSquare_ne_bot_iff (K := K) e).mp hsq
  obtain ⟨aC, ha2C, ha3C, _hliC, hspanC, hpow2C, hsingleC⟩ :=
    nilpotent_corner_r2 (K := K) (C := cornerSubalgebra (K := K) e)
      hnil hdim hsqC
  let a : A := (aC : A)
  have ha_mem : a ∈ A22 (K := K) e := aC.2
  have ha2 : a * a ≠ 0 := by
    intro hzero
    apply ha2C
    apply Subtype.ext
    rw [NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_zero]
    exact hzero
  have ha3 : a * (a * a) = 0 := by
    have h := congrArg (fun z : cornerSubalgebra (K := K) e => (z : A)) ha3C
    simp only [NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_zero] at h
    simpa only [a] using h
  have hcorner : cornerSquare (K := K) e = Submodule.span K {a * a} := by
    rw [cornerSquare_eq_map_powSubmodule_two (K := K) e, hpow2C, Submodule.map_span]
    congr 1
    simp only [Set.image_singleton]
    congr 1
  have hspanA : ∀ x : A, x ∈ A22 (K := K) e →
      ∃ c d : K, x = c • a + d • (a * a) := by
    intro x hx
    obtain ⟨c, d, hcd⟩ := hspanC (⟨x, hx⟩ : cornerSubalgebra (K := K) e)
    refine ⟨c, d, ?_⟩
    have hcdA := congrArg
      (fun z : cornerSubalgebra (K := K) e => (z : A)) hcd
    simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      NonUnitalSubalgebra.coe_mul] at hcdA
    simpa only [a, Submodule.coe_mk, ZeroMemClass.coe_zero] using hcdA
  have hsingleA : ∀ t : A, t ∈ cornerSquare (K := K) e →
      ∃ x y : A, x ∈ A22 (K := K) e ∧ y ∈ A22 (K := K) e ∧ x * y = t := by
    intro t ht
    rw [cornerSquare_eq_map_powSubmodule_two (K := K) e] at ht
    rcases Submodule.mem_map.mp ht with ⟨z, hz, hzval⟩
    obtain ⟨xC, yC, hxyC⟩ := hsingleC z hz
    refine ⟨(xC : A), (yC : A), xC.2, yC.2, ?_⟩
    rw [← hzval, ← hxyC]
    rfl
  exact ⟨a, ha_mem, ha2, ha3, hcorner, hspanA, hsingleA⟩

/-- Specialization of the single-product conclusion of
`nilpotent_corner_r3` to a Peirce corner `A22 e`. -/
theorem corner_nilpotent_r3_singleProduct [FiniteDimensional K A] {e : A}
    (he : IsIdem e)
    (hnil : IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e))
    (hdim : Module.finrank K (cornerSubalgebra (K := K) e) = 3)
    (hsq : cornerSquare (K := K) e ≠ ⊥) :
    ∀ t : A, t ∈ cornerSquare (K := K) e →
      ∃ x y : A, x ∈ A22 (K := K) e ∧ y ∈ A22 (K := K) e ∧ x * y = t := by
  classical
  have hsqC : powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 ≠ ⊥ :=
    (cornerSquare_ne_bot_iff (K := K) e).mp hsq
  rcases nilpotent_corner_r3 (K := K) (C := cornerSubalgebra (K := K) e)
      hnil hdim hsqC with hbranch1 | hbranch2
  · obtain ⟨_hdim1, _h3zero, hsingleC⟩ := hbranch1
    intro t ht
    rw [cornerSquare_eq_map_powSubmodule_two (K := K) e] at ht
    rcases Submodule.mem_map.mp ht with ⟨z, hz, hzval⟩
    obtain ⟨xC, yC, hxyC⟩ := hsingleC z hz
    refine ⟨(xC : A), (yC : A), xC.2, yC.2, ?_⟩
    rw [← hzval, ← hxyC]
    rfl
  · obtain ⟨_hdim2, aC, _hliC, _hspanC, _ha4C, hsingleC⟩ := hbranch2
    intro t ht
    rw [cornerSquare_eq_map_powSubmodule_two (K := K) e] at ht
    rcases Submodule.mem_map.mp ht with ⟨z, hz, hzval⟩
    obtain ⟨xC, yC, hxyC⟩ := hsingleC z hz
    refine ⟨(xC : A), (yC : A), xC.2, yC.2, ?_⟩
    rw [← hzval, ← hxyC]
    rfl

end CornerSpecializations

end CornerAlgebra

end Zpd.PaperMinimalNonunital.Item10
