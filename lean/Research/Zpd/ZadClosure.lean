import Research.Zpd.ZadCyclic

open Research.Zpd

/-!
# Closure under sums and cyclic submodules

This module proves the remaining closure properties of
`papers/zpd-zad-modules.tex`:
* `prop:sum-submodules`: a finite sum of zero action determined submodules is
  zero action determined;
* `cor:cyclic-submodule`: a module whose cyclic submodules are zero action
  determined is zero action determined;
* `cor:all-cyclic`: for a finite-dimensional unital algebra, every module is
  zero action determined iff every cyclic module is.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad

universe u v

section Submodules

/-- The inclusion of an `A`-submodule `W ≤ V` viewed as a `K`-linear map. -/
noncomputable def subtypeK (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (W : Submodule A V) : W →ₗ[K] V :=
  { toFun := fun w => (w : V)
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

@[simp]
lemma subtypeK_apply (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (W : Submodule A V) (w : W) : subtypeK K A V W w = (w : V) := rfl

/-- The unit acts as the identity on every module. -/
lemma moduleAct_one (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    moduleAct K A V (1 : A) = LinearMap.id := by
  ext v
  simp only [moduleAct_apply, one_smul, LinearMap.id_apply]

/-- The action of `A` on a submodule is the restriction of the action on `V`. -/
lemma subtype_moduleAct (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (W : Submodule A V) (a : A) (w : W) :
    subtypeK K A V W (moduleAct K A W a w) =
      moduleAct K A V a (subtypeK K A V W w) := by
  simp only [moduleAct_apply, subtypeK_apply]
  rfl

/-- The image of `Z(A,W)` under the inclusion `W → V` lies in `Z(A,V)`. -/
lemma zadZ_subtype_mem (K A V : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (W : Submodule A V) {t : A ⊗[K] W}
    (ht : t ∈ zadZ (moduleAct K A W)) :
    TensorProduct.map LinearMap.id (subtypeK K A V W) t ∈
      zadZ (moduleAct K A V) := by
  rw [zadZ] at ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨a, w, hw, rfl⟩
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      apply tmul_mem_zadZ
      rw [← subtype_moduleAct K A V W a w, hw]
      rfl
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
      simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      simpa only [map_smul] using Submodule.smul_mem _ c hx

/-- Proposition `prop:sum-submodules`: a finite sum of zero action determined
submodules is zero action determined. -/
theorem isZADModule_of_iSup_eq_top {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    {ι : Type*} [Fintype ι] (W : ι → Submodule A V)
    (hW : ∀ i, IsZADModule K A (W i))
    (hsup : ⨆ i, W i = ⊤) : IsZADModule K A V := by
  rw [IsZADModule, isZAD_iff_tmul_sub_mem _ 1 (moduleAct_one K A V)]
  intro a v
  have hv : v ∈ ⨆ i, W i := by
    rw [hsup]
    trivial
  obtain ⟨s, hs⟩ := (Submodule.mem_iSup_iff_exists_finset).mp hv
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W v).mp hs
  have hsum : (∑ i ∈ s, (μ i : V)) = v := hμ
  have hterm : ∀ i ∈ s,
      a ⊗ₜ[K] (μ i : V) - 1 ⊗ₜ[K] (a • (μ i : V)) ∈
        zadZ (moduleAct K A V) := by
    intro i hi
    have hWi : IsZADModule K A (W i) := hW i
    rw [IsZADModule, isZAD_iff_tmul_sub_mem _ 1 (moduleAct_one K A (W i))] at hWi
    have hmem := hWi a (μ i)
    have hm := zadZ_subtype_mem K A V (W i) hmem
    have hcoe : ((moduleAct K A (W i) a (μ i) : W i) : V) = a • (μ i : V) := by
      have h := subtype_moduleAct K A V (W i) a (μ i)
      simpa only [subtypeK_apply, moduleAct_apply] using h
    have hmap : TensorProduct.map LinearMap.id (subtypeK K A V (W i))
        (a ⊗ₜ[K] (μ i) - (1 : A) ⊗ₜ[K] moduleAct K A (W i) a (μ i)) =
        a ⊗ₜ[K] (μ i : V) - (1 : A) ⊗ₜ[K] (a • (μ i : V)) := by
      rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.id_apply, subtypeK_apply, subtypeK_apply, hcoe]
    rwa [hmap] at hm
  have hvsum : v = ∑ i ∈ s, (μ i : V) := hsum.symm
  have hL : a ⊗ₜ[K] v = ∑ i ∈ s, a ⊗ₜ[K] (μ i : V) := by
    rw [hvsum]
    simpa only [TensorProduct.mk_apply] using
      map_sum (TensorProduct.mk K A V a) (fun i => (μ i : V)) s
  have hR : (1 : A) ⊗ₜ[K] (moduleAct K A V a v) =
      ∑ i ∈ s, (1 : A) ⊗ₜ[K] (a • (μ i : V)) := by
    have hav : a • v = ∑ i ∈ s, a • (μ i : V) := by
      rw [hvsum]
      exact map_sum (moduleAct K A V a) (fun i => (μ i : V)) s
    rw [moduleAct_apply, hav]
    simpa only [TensorProduct.mk_apply] using
      map_sum (TensorProduct.mk K A V (1 : A))
        (fun i => a • (μ i : V)) s
  have hsub : a ⊗ₜ[K] v - (1 : A) ⊗ₜ[K] moduleAct K A V a v =
      ∑ i ∈ s, (a ⊗ₜ[K] (μ i : V) - (1 : A) ⊗ₜ[K] (a • (μ i : V))) := by
    rw [hL, hR, Finset.sum_sub_distrib]
  rw [hsub]
  exact Submodule.sum_mem (zadZ (moduleAct K A V)) hterm

end Submodules

section CyclicSubmodules

variable {K A V : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- Corollary `cor:cyclic-submodule`: if every cyclic submodule `A v` is
zero action determined, then `V` is zero action determined. -/
theorem isZADModule_of_cyclic_submodules
    (hcyc : ∀ v : V, IsZADModule K A (Submodule.span A {v})) :
    IsZADModule K A V := by
  rw [IsZADModule, isZAD_iff_tmul_sub_mem _ 1 (moduleAct_one K A V)]
  intro a v
  let W : Submodule A V := Submodule.span A {v}
  have hv : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
  let vW : W := ⟨v, hv⟩
  have hvW : (vW : V) = v := rfl
  have hW := hcyc v
  rw [IsZADModule, isZAD_iff_tmul_sub_mem _ 1 (moduleAct_one K A W)] at hW
  have hmem := hW a vW
  have hm := zadZ_subtype_mem K A V W hmem
  have hcoe : ((moduleAct K A W a vW : W) : V) = a • v := by
    have h := subtype_moduleAct K A V W a vW
    simpa only [subtypeK_apply, moduleAct_apply, hvW] using h
  have hmap : TensorProduct.map LinearMap.id (subtypeK K A V W)
      (a ⊗ₜ[K] vW - (1 : A) ⊗ₜ[K] moduleAct K A W a vW) =
      a ⊗ₜ[K] v - (1 : A) ⊗ₜ[K] (a • v) := by
    rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.id_apply, subtypeK_apply, subtypeK_apply, hcoe, hvW]
  rw [moduleAct_apply]
  rwa [hmap] at hm

/-- Transfer of zero action determinedness along an `A`-linear isomorphism. -/
theorem isZADModule_of_linearEquiv {U : Type*} [AddCommGroup U] [Module K U]
    [Module A U] [IsScalarTower K A U]
    (e : V ≃ₗ[A] U) (h : IsZADModule K A V) : IsZADModule K A U :=
  isZADModule_of_surjective (e : V →ₗ[A] U) e.surjective h

/-- Transfer of zero action determinedness in both directions along an
`A`-linear isomorphism intertwining the module actions. -/
theorem isZADModule_iff_linearEquiv {K A V U : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
    (e : V ≃ₗ[A] U)
    (hint : ∀ a v, e (moduleAct K A V a v) = moduleAct K A U a (e v)) :
    IsZADModule K A V ↔ IsZADModule K A U := by
  constructor
  · exact isZADModule_of_linearEquiv e
  · intro hU
    unfold IsZADModule
    refine isZAD_of_surjective (actV := moduleAct K A U) (actU := moduleAct K A V)
      (π := (e.symm : U →ₗ[A] V).restrictScalars K) e.symm.surjective ?_ 1 ?_ ?_ hU
    · intro a u
      apply e.injective
      change e (e.symm (moduleAct K A U a u)) =
        e (moduleAct K A V a (e.symm u))
      rw [e.apply_symm_apply]
      have h := hint a (e.symm u)
      rw [h, e.apply_symm_apply]
    · ext v; simp only [moduleAct_apply, one_smul, LinearMap.id_apply]
    · ext v; simp only [moduleAct_apply, one_smul, LinearMap.id_apply]

/-- Every cyclic submodule `A v` is isomorphic to a quotient `A / Ann(v)`,
and is therefore zero action determined when every cyclic quotient of `A` is. -/
theorem isZADModule_span_singleton_of_quotients
    (v : V) (hquot : ∀ I : Submodule A A, IsZADModule K A (A ⧸ I)) :
    IsZADModule K A (Submodule.span A {v}) := by
  let φ : A →ₗ[A] V :=
    { toFun := fun a => a • v
      map_add' := by intro a b; exact add_smul a b v
      map_smul' := by intro r a; exact mul_smul r a v }
  have hrange : LinearMap.range φ = Submodule.span A {v} := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact Submodule.smul_mem (Submodule.span A {v}) a
        (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
  let I : Submodule A A := LinearMap.ker φ
  let ψV : A ⧸ I →ₗ[A] V := Submodule.liftQ I φ (by
    intro x hx
    exact hx)
  have hψV_rangeφ : LinearMap.range ψV = LinearMap.range φ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
      refine ⟨a, ?_⟩
      change ψV (Submodule.Quotient.mk a) = φ a
      exact Submodule.liftQ_apply (p := I) (f := φ) a
    · rintro ⟨a, rfl⟩
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      exact Submodule.liftQ_apply (p := I) (f := φ) a
  have hψV_range : LinearMap.range ψV = Submodule.span A {v} := by
    rw [hψV_rangeφ, hrange]
  let ψ : A ⧸ I →ₗ[A] Submodule.span A {v} :=
    ψV.codRestrict (Submodule.span A {v}) (by
      intro x
      rw [← hψV_range]
      exact ⟨x, rfl⟩)
  have hψ : Function.Surjective ψ := by
    intro w
    have hw : (w : V) ∈ LinearMap.range ψV := by
      rw [hψV_range]
      exact w.property
    rcases hw with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change ψV x = (w : V)
    exact hx
  exact isZADModule_of_surjective ψ hψ (hquot I)

/-- The nontrivial direction of Corollary `cor:all-cyclic`: if every cyclic
quotient `A/I` is zero action determined, then every finite-dimensional
`A`-module is zero action determined. -/
theorem isZADModule_of_cyclic_quotients
    [FiniteDimensional K V]
    (hquot : ∀ I : Submodule A A, IsZADModule K A (A ⧸ I)) :
    IsZADModule K A V := by
  -- Every finite-dimensional module is a finite sum of cyclic submodules,
  -- using a `K`-basis of `V`.
  let b : Module.Basis (Fin (Module.finrank K V)) K V :=
    Module.finBasis K V
  have hsup : ⨆ i, Submodule.span A {b i} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hrepr : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    rw [hrepr]
    exact Submodule.sum_mem (⨆ i, Submodule.span A {b i}) (fun i _ => by
      have hmem : b i ∈ Submodule.span A {b i} :=
        Submodule.subset_span (Set.mem_singleton _)
      have hscalar : b.repr v i • b i =
          (algebraMap K A (b.repr v i)) • b i :=
        (IsScalarTower.algebraMap_smul A (b.repr v i) (b i)).symm
      rw [hscalar]
      exact (le_iSup (fun i => Submodule.span A {b i}) i)
        (Submodule.smul_mem (Submodule.span A {b i})
          (algebraMap K A (b.repr v i)) hmem))
  exact isZADModule_of_iSup_eq_top (fun i => Submodule.span A {b i})
    (fun i => isZADModule_span_singleton_of_quotients (b i) hquot) hsup

/-- Corollary `cor:all-cyclic`, in the same universe: for a finite-dimensional
unital algebra `A`, every finite-dimensional `A`-module is zero action
determined iff every cyclic quotient `A/I` is. -/
theorem forall_isZADModule_iff_cyclic_quotients
    {K A : Type u} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
        [IsScalarTower K A V] [FiniteDimensional K V], IsZADModule K A V) ↔
      (∀ I : Submodule A A, IsZADModule K A (A ⧸ I)) := by
  constructor
  · intro hall I
    exact hall (A ⧸ I)
  · intro hquot V _ _ _ _ _
    exact isZADModule_of_cyclic_quotients (K := K) (A := A) (V := V) hquot

end CyclicSubmodules

end Zad
end Zpd
