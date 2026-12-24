import Research.Zpd.Foundation

open Research.Zpd

/-!
# Zero action determined modules: tensor kernel and defect calculus

This module formalizes the basic definitions and general lemmas of
`papers/zpd-zad-modules.tex` (Zero Action Determined Modules for Associative
Algebras), following Hu and Xiao, *Zero action determined modules for
associative algebras*, arXiv:1707.09290.

The definitions are stated for an arbitrary bilinear left action
`act : A →ₗ[K] V →ₗ[K] V` of a `K`-vector space `A` on a `K`-vector space `V`.
This covers both ordinary modules over unital algebras and the nonunital
actions used later in the paper, without repeating the tensor construction.

Main objects:
* `zadK act = ker (actTensor act)` is the tensor kernel `K(A,V)`;
* `zadZ act = span {a ⊗ v | act a v = 0}` is the zero-action span `Z(A,V)`;
* `IsZAD act` is the zero action determined predicate (Hu--Xiao, (1.1)--(1.2));
* `zadDefect act = dim K - dim Z` is the defect.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad

section Core

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- The linear map `A ⊗_K V → V` induced by a bilinear action `act`. -/
noncomputable def actTensor (act : A →ₗ[K] V →ₗ[K] V) : A ⊗[K] V →ₗ[K] V :=
  TensorProduct.lift act

@[simp]
lemma actTensor_tmul (act : A →ₗ[K] V →ₗ[K] V) (a : A) (v : V) :
    actTensor act (a ⊗ₜ[K] v) = act a v := rfl

/-- The set of pure zero-action tensors `{a ⊗ v | act a v = 0}`. -/
def zeroActSet (act : A →ₗ[K] V →ₗ[K] V) : Set (A ⊗[K] V) :=
  {t | ∃ a v : _, act a v = 0 ∧ t = a ⊗ₜ[K] v}

/-- The tensor kernel `K(A,V) = ker (A ⊗ V → V, a ⊗ v ↦ a v)`. -/
noncomputable def zadK (act : A →ₗ[K] V →ₗ[K] V) : Submodule K (A ⊗[K] V) :=
  LinearMap.ker (actTensor act)

/-- The zero-action span `Z(A,V) = span {a ⊗ v | a v = 0}`. -/
noncomputable def zadZ (act : A →ₗ[K] V →ₗ[K] V) : Submodule K (A ⊗[K] V) :=
  Submodule.span K (zeroActSet act)

/-- Membership in `Z(A,V)` of a pure zero-action tensor. -/
lemma tmul_mem_zadZ (act : A →ₗ[K] V →ₗ[K] V) {a : A} {v : V} (h : act a v = 0) :
    a ⊗ₜ[K] v ∈ zadZ act :=
  Submodule.subset_span ⟨a, v, h, rfl⟩

/-- `Z(A,V) ⊆ K(A,V)`. -/
lemma zadZ_le_zadK (act : A →ₗ[K] V →ₗ[K] V) : zadZ act ≤ zadK act := by
  rw [zadZ, Submodule.span_le]
  rintro t ⟨a, v, h, rfl⟩
  simpa [zadK] using h

/-- Hu--Xiao definition (1.1)--(1.2): every bilinear form `f : A × V → K`
vanishing on zero-action pairs factors through `(a,v) ↦ a v`. -/
def IsZAD (act : A →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ f : A →ₗ[K] V →ₗ[K] K,
    (∀ a v, act a v = 0 → f a v = 0) →
    ∃ Φ : V →ₗ[K] K, ∀ a v, f a v = Φ (act a v)

/-- Hu--Xiao Lemma 2.3 (tensor criterion): `V` is zero action determined
if and only if `K(A,V) = Z(A,V)`. -/
theorem isZAD_iff_ker_eq (act : A →ₗ[K] V →ₗ[K] V) :
    IsZAD act ↔ LinearMap.ker (actTensor act) = zadZ act := by
  constructor
  · intro h
    refine le_antisymm ?_ (zadZ_le_zadK act)
    intro z hz
    by_contra hzZ
    obtain ⟨f, hfz, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := zadZ act) hzZ
        (inferInstance : Module.Projective K ((A ⊗[K] V) ⧸ zadZ act))
    have hfZ : ∀ y ∈ zadZ act, f y = 0 := by
      intro y hy
      have hmem : f y ∈ (zadZ act).map f := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hfker] at hmem
      simpa using hmem
    let φ : A →ₗ[K] V →ₗ[K] K := TensorProduct.curry f
    have hφ : ∀ a v, φ a v = f (a ⊗ₜ[K] v) := fun _ _ => rfl
    have hφzero : ∀ a v, act a v = 0 → φ a v = 0 := by
      intro a v hav
      rw [hφ]
      exact hfZ _ (tmul_mem_zadZ act hav)
    obtain ⟨Φ, hΦ⟩ := h φ hφzero
    have hfeq : f = Φ.comp (actTensor act) := by
      apply TensorProduct.ext'
      intro a v
      rw [← hφ, hΦ]
      rfl
    have hfz0 : f z = 0 := by
      rw [hfeq, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
    exact hfz hfz0
  · intro hker f hzero
    let Φ : A ⊗[K] V →ₗ[K] K := TensorProduct.lift f
    have hΦt : ∀ a v, Φ (a ⊗ₜ[K] v) = f a v := fun _ _ => rfl
    have hZker : zadZ act ≤ LinearMap.ker Φ := by
      rw [zadZ, Submodule.span_le]
      rintro t ⟨a, v, hav, rfl⟩
      simpa [hΦt] using hzero a v hav
    have hkerΦ : LinearMap.ker (actTensor act) ≤ LinearMap.ker Φ := by
      simpa [hker] using hZker
    let q := (LinearMap.ker (actTensor act)).liftQ Φ hkerΦ
    let e := (actTensor act).quotKerEquivRange
    let Φrange : LinearMap.range (actTensor act) →ₗ[K] K := q.comp e.symm.toLinearMap
    obtain ⟨T, hT⟩ := LinearMap.exists_extend Φrange
    refine ⟨T, ?_⟩
    intro a v
    let r : LinearMap.range (actTensor act) :=
      ⟨act a v, ⟨a ⊗ₜ[K] v, rfl⟩⟩
    have hTr : T (act a v) = Φrange r := by
      have h := congr($hT r)
      simpa [LinearMap.comp_apply] using h
    have he_apply : e (Submodule.Quotient.mk (a ⊗ₜ[K] v)) = r := by
      ext
      simp [e, r]
    have he : e.symm r = Submodule.Quotient.mk (a ⊗ₜ[K] v) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_apply]
    calc f a v = q (e.symm r) := by
          rw [he]
          simp [q, hΦt, Φ]
      _ = Φrange r := rfl
      _ = T (act a v) := hTr.symm

/-- Hu--Xiao Lemma 2.4 (elementwise criterion): for a unital action of `A`
(with unit `one` acting as the identity), `V` is zero action determined iff
`a ⊗ v - one ⊗ (a v) ∈ Z(A,V)` for all `a, v`. -/
theorem isZAD_iff_tmul_sub_mem (act : A →ₗ[K] V →ₗ[K] V) (one : A)
    (hone : act one = LinearMap.id) :
    IsZAD act ↔ ∀ (a : A) (v : V), a ⊗ₜ[K] v - (one ⊗ₜ[K] (act a v)) ∈ zadZ act := by
  constructor
  · intro h a v
    rw [isZAD_iff_ker_eq] at h
    rw [← h]
    apply LinearMap.mem_ker.mpr
    simp [actTensor_tmul, hone]
  · intro h
    rw [isZAD_iff_ker_eq]
    refine le_antisymm ?_ (zadZ_le_zadK act)
    -- The linear map `t ↦ t - one ⊗ actTensor act t` has image in `Z`.
    let mkOne : V →ₗ[K] A ⊗[K] V := TensorProduct.mk K A V one
    let f : A ⊗[K] V →ₗ[K] A ⊗[K] V :=
      LinearMap.id - mkOne.comp (actTensor act)
    have hf_tmul : ∀ (a : A) (v : V), f (a ⊗ₜ[K] v) = a ⊗ₜ[K] v - one ⊗ₜ[K] act a v := by
      intro a v
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        mkOne, TensorProduct.mk_apply, actTensor_tmul]
    have hrange : LinearMap.range f ≤ zadZ act := by
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | tmul a v =>
          rw [hf_tmul a v]
          exact h a v
      | add x y hx hy =>
          rw [map_add]
          exact Submodule.add_mem (zadZ act) hx hy
    intro t ht
    have hft : f t = t := by
      simp [f, mkOne, LinearMap.mem_ker.mp ht]
    have hmem : f t ∈ zadZ act := hrange ⟨t, rfl⟩
    rwa [hft] at hmem

/-- Hu--Xiao Lemma 2.5 (quotient closure): if `actV` is zero action
determined and `π : V → U` is a surjective `A`-equivariant linear map, then
`actU` is zero action determined. Unitality of the two actions is used to
subtract the lift of a kernel element. -/
theorem isZAD_of_surjective {U : Type*} [AddCommGroup U] [Module K U]
    (actV : A →ₗ[K] V →ₗ[K] V) (actU : A →ₗ[K] U →ₗ[K] U)
    (π : V →ₗ[K] U) (hπ : Function.Surjective π)
    (hint : ∀ a v, π (actV a v) = actU a (π v))
    (one : A) (honeV : actV one = LinearMap.id) (_honeU : actU one = LinearMap.id)
    (hV : IsZAD actV) : IsZAD actU := by
  rw [isZAD_iff_ker_eq] at hV ⊢
  refine le_antisymm ?_ (zadZ_le_zadK actU)
  -- The map `F = id ⊗ π` is surjective and sends `Z(A,V)` into `Z(A,U)`.
  let F : A ⊗[K] V →ₗ[K] A ⊗[K] U := TensorProduct.map LinearMap.id π
  have hF_tmul : ∀ a v, F (a ⊗ₜ[K] v) = a ⊗ₜ[K] π v := by
    intro a v; rfl
  have hFZ : ∀ t ∈ zadZ actV, F t ∈ zadZ actU := by
    intro t ht
    rw [zadZ] at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨a, v, hav, rfl⟩
        rw [hF_tmul]
        apply tmul_mem_zadZ
        rw [← hint a v, hav, map_zero]
    | zero => simp
    | add x y hx hy hx' hy' =>
        rw [map_add]
        exact Submodule.add_mem (zadZ actU) hx' hy'
    | smul c x hx hx' =>
        rw [map_smul]
        exact Submodule.smul_mem (zadZ actU) c hx'
  have hact_compat : ∀ t : A ⊗[K] V, π (actTensor actV t) = actTensor actU (F t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        rw [hF_tmul, actTensor_tmul, hint a v, actTensor_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  intro tU htU
  obtain ⟨tV, rfl⟩ := TensorProduct.map_surjective (g := (LinearMap.id : A →ₗ[K] A)) (g' := π) (fun x => ⟨x, rfl⟩) hπ tU
  have hw : π (actTensor actV tV) = 0 := by
    rw [hact_compat]
    simpa [zadK] using htU
  let mkOne : V →ₗ[K] A ⊗[K] V := TensorProduct.mk K A V one
  have hsub : tV - mkOne (actTensor actV tV) ∈ zadZ actV := by
    rw [← hV]
    apply LinearMap.mem_ker.mpr
    simp [mkOne, actTensor_tmul, honeV]
  have hFsub : F (tV - mkOne (actTensor actV tV)) = F tV := by
    have hzero : F (mkOne (actTensor actV tV)) = 0 := by
      change F (one ⊗ₜ[K] actTensor actV tV) = 0
      rw [hF_tmul]
      simp [hw]
    rw [map_sub, hzero, sub_zero]
  rw [← hFsub]
  exact hFZ _ hsub

/-- The product action `(v,w) ↦ (actV a v, actW a w)` on `V × W`. -/
noncomputable def prodAct {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    A →ₗ[K] (V × W) →ₗ[K] (V × W) where
  toFun := fun a =>
    { toFun := fun p => (actV a p.1, actW a p.2)
      map_add' := by intro p q; simp
      map_smul' := by intro c p; simp }
  map_add' := by intro a b; ext p <;> simp
  map_smul' := by intro c a; ext p <;> simp

@[simp]
lemma prodAct_apply {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (a : A) (p : V × W) : prodAct actV actW a p = (actV a p.1, actW a p.2) := rfl

/-- Evaluation of the product splitting on a pure tensor. -/
lemma prodRight_tmul {W : Type*} [AddCommGroup W] [Module K W]
    (a : A) (v : V) (w : W) :
    TensorProduct.prodRight K K A V W (a ⊗ₜ[K] (v, w)) =
      (a ⊗ₜ[K] v, a ⊗ₜ[K] w) :=
  TensorProduct.prodRight_tmul K K A V W a (v, w)

/-- Compatibility of `actTensor` with the tensor-product splitting
`A ⊗ (V × W) ≃ (A ⊗ V) × (A ⊗ W)`. -/
theorem actTensor_prod {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (t : A ⊗[K] (V × W)) :
    actTensor (prodAct actV actW) t =
      (actTensor actV ((TensorProduct.prodRight K K A V W t).1),
       actTensor actW ((TensorProduct.prodRight K K A V W t).2)) := by
  let e := TensorProduct.prodRight K K A V W
  let R : A ⊗[K] (V × W) →ₗ[K] V × W :=
    LinearMap.prod ((actTensor actV).comp ((LinearMap.fst K (A ⊗[K] V) (A ⊗[K] W)).comp e.toLinearMap))
      ((actTensor actW).comp ((LinearMap.snd K (A ⊗[K] V) (A ⊗[K] W)).comp e.toLinearMap))
  have hR : actTensor (prodAct actV actW) = R := by
    apply TensorProduct.ext'
    intro a p
    rcases p with ⟨v, w⟩
    change ((actV a) v, (actW a) w) =
      ((actTensor actV) (e (a ⊗ₜ[K] (v, w))).1,
       (actTensor actW) (e (a ⊗ₜ[K] (v, w))).2)
    rw [show e (a ⊗ₜ[K] (v, w)) = (a ⊗ₜ[K] v, a ⊗ₜ[K] w) from prodRight_tmul a v w]
    simp only [actTensor_tmul]
  exact DFunLike.congr_fun hR t

/-- The kernel `K(A,V ⊕ W)` splits as `K(A,V) ⊕ K(A,W)` under
`A ⊗ (V × W) ≃ (A ⊗ V) × (A ⊗ W)`. -/
theorem zadK_prod_iff {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (t : A ⊗[K] (V × W)) :
    t ∈ zadK (prodAct actV actW) ↔
      (TensorProduct.prodRight K K A V W t).1 ∈ zadK actV ∧
      (TensorProduct.prodRight K K A V W t).2 ∈ zadK actW := by
  rw [zadK, LinearMap.mem_ker, actTensor_prod]
  constructor
  · intro h
    exact ⟨(Prod.mk_eq_zero.mp h).1, (Prod.mk_eq_zero.mp h).2⟩
  · rintro ⟨h1, h2⟩
    rw [Prod.mk_eq_zero]
    exact ⟨h1, h2⟩

/-- The kernel `K(A,V ⊕ W)` also splits as `K(A,V) ⊕ K(A,W)` under
`A ⊗ (V × W) ≃ (A ⊗ V) × (A ⊗ W)`. -/
theorem zadK_prod_map {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    (zadK (prodAct actV actW)).map (TensorProduct.prodRight K K A V W).toLinearMap =
      (zadK actV).prod (zadK actW) := by
  let e := TensorProduct.prodRight K K A V W
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩
    exact Submodule.mem_prod.mpr ((zadK_prod_iff actV actW t).mp ht)
  · intro x hx
    rcases x with ⟨xV, xW⟩
    rw [Submodule.mem_prod] at hx
    refine ⟨e.symm (xV, xW), ?_, e.apply_symm_apply (xV, xW)⟩
    apply (zadK_prod_iff actV actW _).mpr
    have happly := e.apply_symm_apply (xV, xW)
    rw [happly]
    exact hx

/-- The zero-action span `Z(A,V ⊕ W)` splits as `Z(A,V) ⊕ Z(A,W)` under
`A ⊗ (V × W) ≃ (A ⊗ V) × (A ⊗ W)`. -/
theorem zadZ_prod_map {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    (zadZ (prodAct actV actW)).map (TensorProduct.prodRight K K A V W).toLinearMap =
      (zadZ actV).prod (zadZ actW) := by
  apply le_antisymm
  · -- Image of the span is generated by pairs of zero-action pure tensors.
    rw [zadZ, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, p, hp, rfl⟩, rfl⟩
    rcases p with ⟨v, w⟩
    have h1 : actV a v = 0 := (Prod.mk_eq_zero.mp hp).1
    have h2 : actW a w = 0 := (Prod.mk_eq_zero.mp hp).2
    change (TensorProduct.prodRight K K A V W (a ⊗ₜ[K] (v, w))) ∈
      (zadZ actV).prod (zadZ actW)
    rw [TensorProduct.prodRight_tmul]
    exact Submodule.mem_prod.mpr ⟨tmul_mem_zadZ actV h1, tmul_mem_zadZ actW h2⟩
  · -- Conversely every pair of zero-action tensors is hit.
    intro p hp
    rcases p with ⟨pV, pW⟩
    rcases Submodule.mem_prod.mp hp with ⟨hpV, hpW⟩
    change pV ∈ zadZ actV at hpV
    change pW ∈ zadZ actW at hpW
    -- The two coordinate inclusions are images of zero-action tensors.
    have hVgen : ∀ t ∈ zadZ actV, (t, (0 : A ⊗[K] W)) ∈
        (zadZ (prodAct actV actW)).map (TensorProduct.prodRight K K A V W).toLinearMap := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨a, v, hav, rfl⟩
          refine ⟨a ⊗ₜ[K] (v, 0), ?_, ?_⟩
          · apply tmul_mem_zadZ
            ext
            · exact hav
            · exact map_zero _
          · have hptL : (TensorProduct.prodRight K K A V W).toLinearMap
                (a ⊗ₜ[K] (v, 0)) = (a ⊗ₜ[K] v, a ⊗ₜ[K] (0 : W)) :=
              TensorProduct.prodRight_tmul K K A V W a (v, (0 : W))
            rw [hptL]
            simp only [TensorProduct.tmul_zero]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
          have h := Submodule.add_mem _ hx hy
          simpa only [Prod.mk_add_mk, add_zero] using h
      | smul c x _ hx =>
          have h := Submodule.smul_mem _ c hx
          simpa only [Prod.smul_mk, smul_zero] using h
    have hWgen : ∀ t ∈ zadZ actW, ((0 : A ⊗[K] V), t) ∈
        (zadZ (prodAct actV actW)).map (TensorProduct.prodRight K K A V W).toLinearMap := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨a, w, haw, rfl⟩
          refine ⟨a ⊗ₜ[K] (0, w), ?_, ?_⟩
          · apply tmul_mem_zadZ
            ext
            · exact map_zero _
            · exact haw
          · have hptL : (TensorProduct.prodRight K K A V W).toLinearMap
                (a ⊗ₜ[K] (0, w)) = (a ⊗ₜ[K] (0 : V), a ⊗ₜ[K] w) :=
              TensorProduct.prodRight_tmul K K A V W a ((0 : V), w)
            rw [hptL]
            simp only [TensorProduct.tmul_zero]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
          have h := Submodule.add_mem _ hx hy
          simpa only [Prod.mk_add_mk, add_zero] using h
      | smul c x _ hx =>
          have h := Submodule.smul_mem _ c hx
          simpa only [Prod.smul_mk, smul_zero] using h
    have hV := hVgen pV hpV
    have hW := hWgen pW hpW
    have hsum := Submodule.add_mem _ hV hW
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hsum

/-- Hu--Xiao Lemma 2.6: a product of two modules is zero action determined
if and only if both factors are. -/
theorem isZAD_prod {W : Type*} [AddCommGroup W] [Module K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    IsZAD (prodAct actV actW) ↔ IsZAD actV ∧ IsZAD actW := by
  rw [isZAD_iff_ker_eq, isZAD_iff_ker_eq, isZAD_iff_ker_eq]
  constructor
  · intro h
    change zadK (prodAct actV actW) = zadZ (prodAct actV actW) at h
    have hmap : (zadK (prodAct actV actW)).map
        (TensorProduct.prodRight K K A V W).toLinearMap =
        (zadZ actV).prod (zadZ actW) := by
      rw [h, zadZ_prod_map]
    constructor
    · change zadK actV = zadZ actV
      apply le_antisymm ?_ (zadZ_le_zadK actV)
      intro tV htV
      have hpair : (tV, (0 : A ⊗[K] W)) ∈ (zadK (prodAct actV actW)).map
          (TensorProduct.prodRight K K A V W).toLinearMap := by
        rw [Submodule.mem_map]
        refine ⟨(TensorProduct.prodRight K K A V W).symm (tV, 0), ?_, ?_⟩
        · apply (zadK_prod_iff actV actW _).mpr
          have happly := (TensorProduct.prodRight K K A V W).apply_symm_apply (tV, (0 : A ⊗[K] W))
          rw [happly]
          exact ⟨htV, Submodule.zero_mem _⟩
        · exact (TensorProduct.prodRight K K A V W).apply_symm_apply (tV, (0 : A ⊗[K] W))
      rw [hmap] at hpair
      exact (Submodule.mem_prod.mp hpair).1
    · change zadK actW = zadZ actW
      apply le_antisymm ?_ (zadZ_le_zadK actW)
      intro tW htW
      have hpair : ((0 : A ⊗[K] V), tW) ∈ (zadK (prodAct actV actW)).map
          (TensorProduct.prodRight K K A V W).toLinearMap := by
        rw [Submodule.mem_map]
        refine ⟨(TensorProduct.prodRight K K A V W).symm (0, tW), ?_, ?_⟩
        · apply (zadK_prod_iff actV actW _).mpr
          have happly := (TensorProduct.prodRight K K A V W).apply_symm_apply ((0 : A ⊗[K] V), tW)
          rw [happly]
          exact ⟨Submodule.zero_mem _, htW⟩
        · exact (TensorProduct.prodRight K K A V W).apply_symm_apply ((0 : A ⊗[K] V), tW)
      rw [hmap] at hpair
      exact (Submodule.mem_prod.mp hpair).2
  · rintro ⟨hV, hW⟩
    change zadK actV = zadZ actV at hV
    change zadK actW = zadZ actW at hW
    change zadK (prodAct actV actW) = zadZ (prodAct actV actW)
    apply le_antisymm ?_ (zadZ_le_zadK _)
    intro t ht
    rw [zadK_prod_iff] at ht
    let e := TensorProduct.prodRight K K A V W
    have hmemV : (e t).1 ∈ zadZ actV := by rw [← hV]; exact ht.1
    have hmemW : (e t).2 ∈ zadZ actW := by rw [← hW]; exact ht.2
    have hpair : e t ∈ (zadZ (prodAct actV actW)).map e.toLinearMap := by
      rw [zadZ_prod_map]
      exact Submodule.mem_prod.mpr ⟨hmemV, hmemW⟩
    rw [Submodule.mem_map] at hpair
    rcases hpair with ⟨s, hs, hse⟩
    have hst : s = t := e.injective hse
    rwa [← hst]

/-- The defect `δ(A,V) = dim K(A,V) - dim Z(A,V)`, as an integer. -/
noncomputable def zadDefect (act : A →ₗ[K] V →ₗ[K] V)
    [FiniteDimensional K A] [FiniteDimensional K V] : ℤ :=
  (Module.finrank K (zadK act) : ℤ) - (Module.finrank K (zadZ act) : ℤ)

/-- The defect vanishes exactly for zero action determined modules. -/
theorem zadDefect_eq_zero_iff (act : A →ₗ[K] V →ₗ[K] V)
    [FiniteDimensional K A] [FiniteDimensional K V] :
    zadDefect act = 0 ↔ IsZAD act := by
  rw [isZAD_iff_ker_eq]
  unfold zadDefect
  have hle : Module.finrank K (zadZ act) ≤ Module.finrank K (zadK act) :=
    Submodule.finrank_mono (zadZ_le_zadK act)
  constructor
  · intro h
    have hcast : (Module.finrank K (zadK act) : ℤ) =
        (Module.finrank K (zadZ act) : ℤ) := sub_eq_zero.mp h
    have heq : Module.finrank K (zadK act) = Module.finrank K (zadZ act) := by
      exact_mod_cast hcast
    exact (Submodule.eq_of_le_of_finrank_eq (zadZ_le_zadK act) heq.symm).symm
  · intro heq
    have hk : zadK act = zadZ act := heq
    rw [hk]
    simp only [sub_self]

/-- Additivity of the kernel decomposition for direct sums of finite-dimensional
modules. -/
theorem finrank_zadK_prod {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K A] [FiniteDimensional K V] [FiniteDimensional K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    Module.finrank K (zadK (prodAct actV actW)) =
      Module.finrank K (zadK actV) + Module.finrank K (zadK actW) := by
  let e := TensorProduct.prodRight K K A V W
  have hmap : (zadK (prodAct actV actW)).map e.toLinearMap =
      (zadK actV).prod (zadK actW) := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      exact Submodule.mem_prod.mpr ((zadK_prod_iff actV actW t).mp ht)
    · intro x hx
      rcases x with ⟨xV, xW⟩
      rw [Submodule.mem_prod] at hx
      refine ⟨e.symm (xV, xW), ?_, ?_⟩
      · apply (zadK_prod_iff actV actW _).mpr
        have happly := e.apply_symm_apply (xV, xW)
        rw [happly]
        exact hx
      · exact e.apply_symm_apply (xV, xW)
  calc Module.finrank K (zadK (prodAct actV actW))
      = Module.finrank K ((zadK (prodAct actV actW)).map e.toLinearMap) :=
          (LinearEquiv.finrank_map_eq e (zadK (prodAct actV actW))).symm
    _ = Module.finrank K ((zadK actV).prod (zadK actW)) := by rw [hmap]
    _ = Module.finrank K ((zadK actV) × (zadK actW)) := by
          rw [LinearEquiv.finrank_eq ((zadK actV).prodEquiv (zadK actW))]
    _ = Module.finrank K (zadK actV) + Module.finrank K (zadK actW) :=
          Module.finrank_prod

/-- Additivity of the zero-action span decomposition for direct sums. -/
theorem finrank_zadZ_prod {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K A] [FiniteDimensional K V] [FiniteDimensional K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    Module.finrank K (zadZ (prodAct actV actW)) =
      Module.finrank K (zadZ actV) + Module.finrank K (zadZ actW) := by
  let e := TensorProduct.prodRight K K A V W
  have hmap := zadZ_prod_map actV actW
  calc Module.finrank K (zadZ (prodAct actV actW))
      = Module.finrank K ((zadZ (prodAct actV actW)).map e.toLinearMap) :=
          (LinearEquiv.finrank_map_eq e (zadZ (prodAct actV actW))).symm
    _ = Module.finrank K ((zadZ actV).prod (zadZ actW)) := by rw [hmap]
    _ = Module.finrank K ((zadZ actV) × (zadZ actW)) := by
          rw [LinearEquiv.finrank_eq ((zadZ actV).prodEquiv (zadZ actW))]
    _ = Module.finrank K (zadZ actV) + Module.finrank K (zadZ actW) :=
          Module.finrank_prod

/-- Proposition `prop:direct-sum-defect`: the defect is additive on finite
direct sums. -/
theorem zadDefect_prod {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K A] [FiniteDimensional K V] [FiniteDimensional K W]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W) :
    zadDefect (prodAct actV actW) = zadDefect actV + zadDefect actW := by
  unfold zadDefect
  rw [finrank_zadK_prod, finrank_zadZ_prod]
  push_cast
  ring

end Core

end Zad
end Zpd
