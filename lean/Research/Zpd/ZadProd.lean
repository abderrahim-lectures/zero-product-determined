import Research.Zpd.ZadClosure

open Research.Zpd

/-!
# Semisimple algebras, product decompositions, and ZAD modules

This file formalizes the product/direct-sum and matrix-factor parts of
`thm:semisimple-modules` in `papers/zpd-zad-modules.tex`.

Main results:
* `isZAD_comp_of_surjective` and `zadDefect_comp_of_surjective`: reindexing an
  action along a surjective linear map leaves both the ZAD property and the
  defect unchanged.
* `blockAct`, `isZAD_blockAct`, `zadDefect_blockAct`: the action of a binary
  product algebra on a product of modules, and additivity of the defect.
* `isZADModule_prod_iff`, `zadDefect_moduleAct_prod`: block decomposition of
  an arbitrary module over a binary product algebra.
* `zadDefect_divisionRing`: exact defect formula for a module over a division
  algebra (in particular the simple module of the 1x1 matrix factor).
* `matrix_generatedByIdempotents`, `matrix_all_modules_zad`: for at least two
  rows, every module over `M_n(D)`, `D` a division ring, is ZAD.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad
namespace Semi

/-! ## Reindexing along a surjective linear map -/

section Pullback

variable {K A B V : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup V] [Module K V]

/-- The kernel of `f ⊗ id` for a surjective `f` is the image of
`ker f ⊗ V`; this is the key structural input for reindexing. -/
lemma ker_tensorMap_eq_range_of_surjective (f : A →ₗ[K] B)
    (hf : Function.Surjective f) :
    LinearMap.ker (TensorProduct.map f (LinearMap.id : V →ₗ[K] V)) =
      LinearMap.range (TensorProduct.map (LinearMap.ker f).subtype
        (LinearMap.id : V →ₗ[K] V)) := by
  let p : Submodule K A := LinearMap.ker f
  let q : A →ₗ[K] A ⧸ p := p.mkQ
  let ef : (A ⧸ p) ≃ₗ[K] B := f.quotKerEquivOfSurjective hf
  let F : A ⊗[K] V →ₗ[K] B ⊗[K] V :=
    TensorProduct.map f (LinearMap.id : V →ₗ[K] V)
  let g : (A ⧸ p) ⊗[K] V →ₗ[K] B ⊗[K] V :=
    (TensorProduct.congr ef (LinearEquiv.refl K V)).toLinearMap
  have hef_q : ∀ a : A, ef (q a) = f a := by
    intro a
    change (f.quotKerEquivOfSurjective hf) (Submodule.Quotient.mk a) = f a
    exact LinearMap.quotKerEquivOfSurjective_apply_mk f hf a
  let Fq : A ⊗[K] V →ₗ[K] (A ⧸ p) ⊗[K] V :=
    TensorProduct.map q (LinearMap.id : V →ₗ[K] V)
  have hF_eq : F = g.comp Fq := by
    apply TensorProduct.ext'
    intro a v
    change f a ⊗ₜ[K] v = ef (q a) ⊗ₜ[K] v
    rw [hef_q a]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    exact (TensorProduct.congr ef (LinearEquiv.refl K V)).injective hxy
  have hker_eq : LinearMap.ker F = LinearMap.ker Fq := by
    ext t
    simp only [LinearMap.mem_ker]
    constructor
    · intro ht
      have hgt : g (Fq t) = 0 := by
        simpa only [hF_eq, LinearMap.comp_apply] using ht
      exact hg_inj (by simpa only [map_zero] using hgt)
    · intro ht
      rw [hF_eq, LinearMap.comp_apply, ht, map_zero]
  let D : Submodule K (A ⊗[K] V) :=
    LinearMap.range (TensorProduct.map p.subtype (LinearMap.id : V →ₗ[K] V))
  let e : (A ⧸ p) ⊗[K] V ≃ₗ[K] (A ⊗[K] V) ⧸ D :=
    TensorProduct.quotientTensorEquiv (R := K) (M := A) (N := V) p
  have heFq : ∀ t : A ⊗[K] V, e (Fq t) = Submodule.Quotient.mk t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        change (TensorProduct.quotientTensorEquiv V p)
          (Submodule.Quotient.mk a ⊗ₜ[K] v) = Submodule.Quotient.mk (a ⊗ₜ[K] v)
        exact TensorProduct.quotientTensorEquiv_apply_tmul_mk p a v
    | add x y hx hy =>
        simp only [map_add]
        rw [hx, hy]
        rfl
  have hkerFq : LinearMap.ker Fq = D := by
    ext t
    constructor
    · intro ht
      have hmk : (Submodule.Quotient.mk t : (A ⊗[K] V) ⧸ D) = 0 := by
        rw [← heFq]
        simp only [LinearMap.mem_ker.mp ht, map_zero]
      exact (Submodule.Quotient.mk_eq_zero (p := D) (x := t)).mp hmk
    · intro ht
      have h0 : e (Fq t) = 0 := by
        rw [heFq]
        exact (Submodule.Quotient.mk_eq_zero (p := D) (x := t)).mpr ht
      exact e.injective (by simpa only [map_zero] using h0)
  rw [hker_eq, hkerFq]

/-- For a surjective `f` and `act` an action of `B` on `V`, the pullback
action `act ∘ f` is ZAD iff `act` is ZAD. -/
theorem isZAD_comp_of_surjective (f : A →ₗ[K] B) (hf : Function.Surjective f)
    (act : B →ₗ[K] V →ₗ[K] V) :
    IsZAD (act.comp f) ↔ IsZAD act := by
  let F : A ⊗[K] V →ₗ[K] B ⊗[K] V :=
    TensorProduct.map f (LinearMap.id : V →ₗ[K] V)
  have hF_surj : Function.Surjective F :=
    TensorProduct.map_surjective (g := f) (g' := (LinearMap.id : V →ₗ[K] V)) hf
      (fun x => ⟨x, rfl⟩)
  have hker_eq := ker_tensorMap_eq_range_of_surjective (K := K) f hf (V := V)
  have hD_le_Z : LinearMap.range
      (TensorProduct.map (LinearMap.ker f).subtype (LinearMap.id : V →ₗ[K] V)) ≤
      zadZ (act.comp f) := by
    rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_le]
    rintro _ ⟨j, v, rfl⟩
    apply tmul_mem_zadZ
    change act (f j) v = 0
    have hj : f j = 0 := j.property
    rw [hj]
    exact congrArg (fun h : V →ₗ[K] V => h v) (LinearMap.map_zero act)
  have hF_act : ∀ t : A ⊗[K] V,
      actTensor act (F t) = actTensor (act.comp f) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        simp only [F, actTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.comp_apply]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  have hFK : ∀ t : A ⊗[K] V,
      F t ∈ zadK act ↔ t ∈ zadK (act.comp f) := by
    intro t
    change actTensor act (F t) = 0 ↔ actTensor (act.comp f) t = 0
    rw [hF_act t]
  have hFZ : (zadZ (act.comp f)).map F = zadZ act := by
    apply le_antisymm
    · rw [zadZ, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, v, hav, rfl⟩, rfl⟩
      change f a ⊗ₜ[K] v ∈ zadZ act
      apply tmul_mem_zadZ
      exact hav
    · rw [zadZ, Submodule.span_le]
      rintro _ ⟨b, v, hbv, rfl⟩
      obtain ⟨a, rfl⟩ := hf b
      refine Submodule.mem_map.mpr ⟨a ⊗ₜ[K] v, ?_, rfl⟩
      apply tmul_mem_zadZ
      exact hbv
  rw [isZAD_iff_ker_eq, isZAD_iff_ker_eq]
  constructor
  · intro hZ
    apply le_antisymm ?_ (zadZ_le_zadK act)
    intro y hy
    obtain ⟨t, rfl⟩ := hF_surj y
    have htZ : t ∈ zadZ (act.comp f) := by
      rw [← hZ]
      exact (hFK t).mp hy
    have hmem : F t ∈ (zadZ (act.comp f)).map F :=
      Submodule.mem_map.mpr ⟨t, htZ, rfl⟩
    rwa [hFZ] at hmem
  · intro hZ
    apply le_antisymm ?_ (zadZ_le_zadK (act.comp f))
    intro t ht
    have hFt : F t ∈ zadZ act := by
      rw [← hZ]
      exact (hFK t).mpr ht
    have hmem : F t ∈ (zadZ (act.comp f)).map F := by
      rw [hFZ]
      exact hFt
    obtain ⟨z, hz, hzF⟩ := Submodule.mem_map.mp hmem
    have hdiff : t - z ∈ LinearMap.ker F := by
      rw [LinearMap.mem_ker, map_sub, hzF, sub_self]
    rw [hker_eq] at hdiff
    have hdiffZ : t - z ∈ zadZ (act.comp f) := hD_le_Z hdiff
    have hsum := Submodule.add_mem (zadZ (act.comp f)) hdiffZ hz
    simpa only [sub_add_cancel] using hsum

end Pullback

/-! ## Defect invariance under reindexing -/

section PullbackDefect

variable {K A B V : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup V] [Module K V]

/-- Rank-nullity for a linear map restricted to a submodule: if `G` maps `P`
onto `Q` and `ker G ≤ P`, then `finrank Q + finrank (ker G) = finrank P`. -/
lemma finrank_add_finrank_ker_of_map_eq [FiniteDimensional K A]
    (G : A →ₗ[K] B) (P : Submodule K A) (Q : Submodule K B)
    (hmap : P.map G = Q) (hker : LinearMap.ker G ≤ P) :
    Module.finrank K Q + Module.finrank K (LinearMap.ker G) =
      Module.finrank K P := by
  let GP : P →ₗ[K] Q :=
    { toFun := fun x => ⟨G x, by
        have hx : G x ∈ P.map G := Submodule.mem_map.mpr ⟨x, x.property, rfl⟩
        rwa [hmap] at hx⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add G (x : A) (y : A)
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact map_smul G c (x : A) }
  have hrange : LinearMap.range GP = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hy' : (y : B) ∈ P.map G := by
      rw [hmap]
      exact y.property
    obtain ⟨x, hxP, hxG⟩ := Submodule.mem_map.mp hy'
    refine ⟨⟨x, hxP⟩, ?_⟩
    apply Subtype.ext
    exact hxG
  let eker : LinearMap.ker GP ≃ₗ[K] LinearMap.ker G :=
    { toFun := fun x => ⟨((x.1 : P) : A), by
        have hx : G ((x.1 : P) : A) = 0 := congrArg Subtype.val x.property
        exact hx⟩
      invFun := fun y =>
        ⟨⟨y.1, hker y.property⟩, by
          apply Subtype.ext
          exact y.property⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl }
  have hrank := GP.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, LinearEquiv.finrank_eq eker] at hrank
  exact hrank

/-- Reindexing an action along a surjective linear map preserves the defect. -/
theorem zadDefect_comp_of_surjective [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K V]
    (f : A →ₗ[K] B) (hf : Function.Surjective f) (act : B →ₗ[K] V →ₗ[K] V) :
    zadDefect (act.comp f) = zadDefect act := by
  let F : A ⊗[K] V →ₗ[K] B ⊗[K] V :=
    TensorProduct.map f (LinearMap.id : V →ₗ[K] V)
  have hF_surj : Function.Surjective F :=
    TensorProduct.map_surjective (g := f) (g' := (LinearMap.id : V →ₗ[K] V)) hf
      (fun x => ⟨x, rfl⟩)
  have hker_eq := ker_tensorMap_eq_range_of_surjective (K := K) f hf (V := V)
  have hD_le_Z : LinearMap.range
      (TensorProduct.map (LinearMap.ker f).subtype (LinearMap.id : V →ₗ[K] V)) ≤
      zadZ (act.comp f) := by
    rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_le]
    rintro _ ⟨j, v, rfl⟩
    apply tmul_mem_zadZ
    change act (f j) v = 0
    have hj : f j = 0 := j.property
    rw [hj]
    exact congrArg (fun h : V →ₗ[K] V => h v) (LinearMap.map_zero act)
  have hker_le_Z : LinearMap.ker F ≤ zadZ (act.comp f) := by
    rw [hker_eq]
    exact hD_le_Z
  have hF_act : ∀ t : A ⊗[K] V,
      actTensor act (F t) = actTensor (act.comp f) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        simp only [F, actTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.comp_apply]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  have hFK : ∀ t : A ⊗[K] V,
      F t ∈ zadK act ↔ t ∈ zadK (act.comp f) := by
    intro t
    change actTensor act (F t) = 0 ↔ actTensor (act.comp f) t = 0
    rw [hF_act t]
  have hFZ : (zadZ (act.comp f)).map F = zadZ act := by
    apply le_antisymm
    · rw [zadZ, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, v, hav, rfl⟩, rfl⟩
      change f a ⊗ₜ[K] v ∈ zadZ act
      apply tmul_mem_zadZ
      exact hav
    · rw [zadZ, Submodule.span_le]
      rintro _ ⟨b, v, hbv, rfl⟩
      obtain ⟨a, rfl⟩ := hf b
      refine Submodule.mem_map.mpr ⟨a ⊗ₜ[K] v, ?_, rfl⟩
      apply tmul_mem_zadZ
      exact hbv
  have hFK_map : (zadK (act.comp f)).map F = zadK act := by
    apply le_antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact (hFK t).mpr ht
    · intro y hy
      obtain ⟨t, rfl⟩ := hF_surj y
      exact Submodule.mem_map.mpr ⟨t, (hFK t).mp hy, rfl⟩
  have hdimK := finrank_add_finrank_ker_of_map_eq (K := K) F
    (zadK (act.comp f)) (zadK act) hFK_map
    (hker_le_Z.trans (zadZ_le_zadK (act.comp f)))
  have hdimZ := finrank_add_finrank_ker_of_map_eq (K := K) F
    (zadZ (act.comp f)) (zadZ act) hFZ hker_le_Z
  unfold zadDefect
  rw [← hdimK, ← hdimZ]
  push_cast
  ring

end PullbackDefect

/-! ## Block actions of a product algebra -/

section BlockAct

variable {K A₁ A₂ V₁ V₂ : Type*} [Field K]
  [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- The blockwise action of a binary product algebra `A₁ × A₂` on `V₁ × V₂`. -/
noncomputable def blockAct
    (act₁ : A₁ →ₗ[K] V₁ →ₗ[K] V₁) (act₂ : A₂ →ₗ[K] V₂ →ₗ[K] V₂) :
    (A₁ × A₂) →ₗ[K] (V₁ × V₂) →ₗ[K] (V₁ × V₂) where
  toFun := fun a =>
    { toFun := fun v => (act₁ a.1 v.1, act₂ a.2 v.2)
      map_add' := by
        intro x y
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        rfl
      map_smul' := by
        intro c x
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul]
        rfl }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    rw [LinearMap.add_apply]
    change (act₁ (a.1 + b.1) v.1, act₂ (a.2 + b.2) v.2) =
      (act₁ a.1 v.1, act₂ a.2 v.2) + (act₁ b.1 v.1, act₂ b.2 v.2)
    rw [map_add, map_add]
    rfl
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply]
    change (act₁ (c • a).1 v.1, act₂ (c • a).2 v.2) =
      c • (act₁ a.1 v.1, act₂ a.2 v.2)
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul]
    rfl

/-- Evaluation of `blockAct` on a pair. -/
@[simp]
lemma blockAct_apply (act₁ : A₁ →ₗ[K] V₁ →ₗ[K] V₁)
    (act₂ : A₂ →ₗ[K] V₂ →ₗ[K] V₂) (a : A₁ × A₂) (v : V₁ × V₂) :
    blockAct act₁ act₂ a v = (act₁ a.1 v.1, act₂ a.2 v.2) := rfl

/-- `blockAct` is the product action of the two actions pulled back along the
two projections of the product algebra. -/
lemma blockAct_eq_prodAct (act₁ : A₁ →ₗ[K] V₁ →ₗ[K] V₁)
    (act₂ : A₂ →ₗ[K] V₂ →ₗ[K] V₂) :
    blockAct act₁ act₂ =
      prodAct (act₁.comp (LinearMap.fst K A₁ A₂))
        (act₂.comp (LinearMap.snd K A₁ A₂)) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro v
  rfl

/-- The first projection `A₁ × A₂ → A₁` is surjective. -/
lemma fst_surjective : Function.Surjective (LinearMap.fst K A₁ A₂) := by
  intro x
  exact ⟨(x, 0), rfl⟩

/-- The second projection `A₁ × A₂ → A₂` is surjective. -/
lemma snd_surjective : Function.Surjective (LinearMap.snd K A₁ A₂) := by
  intro x
  exact ⟨(0, x), rfl⟩

/-- ZAD for the block action of a product algebra is equivalent to ZAD of both
factor actions. -/
theorem isZAD_blockAct (act₁ : A₁ →ₗ[K] V₁ →ₗ[K] V₁)
    (act₂ : A₂ →ₗ[K] V₂ →ₗ[K] V₂) :
    IsZAD (blockAct act₁ act₂) ↔ IsZAD act₁ ∧ IsZAD act₂ := by
  rw [blockAct_eq_prodAct, isZAD_prod]
  have h1 : IsZAD (act₁.comp (LinearMap.fst K A₁ A₂)) ↔ IsZAD act₁ :=
    isZAD_comp_of_surjective (K := K) (A := A₁ × A₂) (B := A₁) (V := V₁)
      (LinearMap.fst K A₁ A₂) fst_surjective act₁
  have h2 : IsZAD (act₂.comp (LinearMap.snd K A₁ A₂)) ↔ IsZAD act₂ :=
    isZAD_comp_of_surjective (K := K) (A := A₁ × A₂) (B := A₂) (V := V₂)
      (LinearMap.snd K A₁ A₂) snd_surjective act₂
  exact and_congr h1 h2

/-- The defect of the block action of a product algebra is the sum of the
defects of the two factor actions. -/
theorem zadDefect_blockAct [FiniteDimensional K A₁] [FiniteDimensional K A₂]
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (act₁ : A₁ →ₗ[K] V₁ →ₗ[K] V₁) (act₂ : A₂ →ₗ[K] V₂ →ₗ[K] V₂) :
    zadDefect (blockAct act₁ act₂) = zadDefect act₁ + zadDefect act₂ := by
  rw [blockAct_eq_prodAct, zadDefect_prod]
  have h1 : zadDefect (act₁.comp (LinearMap.fst K A₁ A₂)) = zadDefect act₁ :=
    zadDefect_comp_of_surjective (K := K) (A := A₁ × A₂) (B := A₁) (V := V₁)
      (LinearMap.fst K A₁ A₂) fst_surjective act₁
  have h2 : zadDefect (act₂.comp (LinearMap.snd K A₁ A₂)) = zadDefect act₂ :=
    zadDefect_comp_of_surjective (K := K) (A := A₁ × A₂) (B := A₂) (V := V₂)
      (LinearMap.snd K A₁ A₂) snd_surjective act₂
  rw [h1, h2]

end BlockAct

/-! ## Invariance under a linear equivalence -/

section LinearEquivCongr

variable {K A V W : Type*} [Field K]
  [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The tensor map induced by an equivariant linear isomorphism sends the
kernel and the zero-action span of one action onto those of the other. -/
private lemma tensorMap_ker_zadZ_of_linearEquiv (φ : V ≃ₗ[K] W)
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (hφ : ∀ a v, φ (actV a v) = actW a (φ v)) :
    let Φ : A ⊗[K] V →ₗ[K] A ⊗[K] W :=
      (TensorProduct.congr (LinearEquiv.refl K A) φ).toLinearMap
    (∀ t, Φ t ∈ zadK actW ↔ t ∈ zadK actV) ∧
      (zadZ actV).map Φ = zadZ actW := by
  intro Φ
  have hΦ_tmul : ∀ a v, Φ (a ⊗ₜ[K] v) = a ⊗ₜ[K] φ v := by
    intro a v
    rfl
  have hΦ_act : ∀ t : A ⊗[K] V,
      actTensor actW (Φ t) = φ (actTensor actV t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        simp only [Φ, actTensor_tmul, hΦ_tmul, hφ]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  have hΦK : ∀ t : A ⊗[K] V,
      Φ t ∈ zadK actW ↔ t ∈ zadK actV := by
    intro t
    change actTensor actW (Φ t) = 0 ↔ actTensor actV t = 0
    rw [hΦ_act t, φ.map_eq_zero_iff]
  have hΦZ : (zadZ actV).map Φ = zadZ actW := by
    apply le_antisymm
    · rw [zadZ, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, v, hav, rfl⟩, rfl⟩
      change a ⊗ₜ[K] φ v ∈ zadZ actW
      apply tmul_mem_zadZ
      rw [← hφ a v, hav, map_zero]
    · rw [zadZ, Submodule.span_le]
      rintro _ ⟨b, w, hbw, rfl⟩
      let v : V := φ.symm w
      have hφv : φ v = w := φ.apply_symm_apply w
      have hbv : actV b v = 0 := by
        apply φ.map_eq_zero_iff.mp
        rw [hφ b v, hφv]
        exact hbw
      refine Submodule.mem_map.mpr ⟨b ⊗ₜ[K] v, ?_, ?_⟩
      · apply tmul_mem_zadZ
        exact hbv
      · rw [hΦ_tmul, hφv]
  exact ⟨hΦK, hΦZ⟩

/-- Transport of the ZAD property along an equivariant linear isomorphism. -/
theorem isZAD_congr_of_linearEquiv (φ : V ≃ₗ[K] W)
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (hφ : ∀ a v, φ (actV a v) = actW a (φ v)) :
    IsZAD actV ↔ IsZAD actW := by
  let Φe : A ⊗[K] V ≃ₗ[K] A ⊗[K] W :=
    TensorProduct.congr (LinearEquiv.refl K A) φ
  let Φ : A ⊗[K] V →ₗ[K] A ⊗[K] W := Φe.toLinearMap
  obtain ⟨hΦK, hmapZ⟩ :=
    tensorMap_ker_zadZ_of_linearEquiv φ actV actW hφ
  have hΦZmem : ∀ t : A ⊗[K] V,
      Φ t ∈ zadZ actW ↔ t ∈ zadZ actV := by
    intro t
    constructor
    · intro ht
      rw [← hmapZ] at ht
      obtain ⟨z, hz, hzΦ⟩ := Submodule.mem_map.mp ht
      have hzt : z = t := Φe.injective hzΦ
      rwa [← hzt]
    · intro ht
      rw [← hmapZ]
      exact Submodule.mem_map.mpr ⟨t, ht, rfl⟩
  rw [isZAD_iff_ker_eq, isZAD_iff_ker_eq]
  constructor
  · intro h
    apply le_antisymm ?_ (zadZ_le_zadK actW)
    intro y hy
    obtain ⟨t, rfl⟩ := Φe.surjective y
    have htK : t ∈ LinearMap.ker (actTensor actV) := (hΦK t).mp hy
    have htZ : t ∈ zadZ actV := by rwa [h] at htK
    have hmem : Φ t ∈ (zadZ actV).map Φ :=
      Submodule.mem_map.mpr ⟨t, htZ, rfl⟩
    rwa [hmapZ] at hmem
  · intro h
    apply le_antisymm ?_ (zadZ_le_zadK actV)
    intro t ht
    have hΦtK : Φ t ∈ LinearMap.ker (actTensor actW) := (hΦK t).mpr ht
    have hΦtZ : Φ t ∈ zadZ actW := by rwa [h] at hΦtK
    exact (hΦZmem t).mp hΦtZ

/-- Transport of the defect along an equivariant linear isomorphism. -/
theorem zadDefect_congr_of_linearEquiv [FiniteDimensional K A]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (φ : V ≃ₗ[K] W)
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (hφ : ∀ a v, φ (actV a v) = actW a (φ v)) :
    zadDefect actV = zadDefect actW := by
  let Φe : A ⊗[K] V ≃ₗ[K] A ⊗[K] W :=
    TensorProduct.congr (LinearEquiv.refl K A) φ
  let Φ : A ⊗[K] V →ₗ[K] A ⊗[K] W := Φe.toLinearMap
  obtain ⟨hΦK, hmapZ⟩ :=
    tensorMap_ker_zadZ_of_linearEquiv φ actV actW hφ
  have hmapK : (zadK actV).map Φ = zadK actW := by
    apply le_antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact (hΦK t).mpr ht
    · intro y hy
      obtain ⟨t, rfl⟩ := Φe.surjective y
      exact Submodule.mem_map.mpr ⟨t, (hΦK t).mp hy, rfl⟩
  have hKfin : Module.finrank K (zadK actV) = Module.finrank K (zadK actW) := by
    rw [← LinearEquiv.finrank_map_eq Φe (zadK actV)]
    rw [show (zadK actV).map (Φe : A ⊗[K] V →ₗ[K] A ⊗[K] W) = zadK actW from hmapK]
  have hZfin : Module.finrank K (zadZ actV) = Module.finrank K (zadZ actW) := by
    rw [← LinearEquiv.finrank_map_eq Φe (zadZ actV)]
    rw [show (zadZ actV).map (Φe : A ⊗[K] V →ₗ[K] A ⊗[K] W) = zadZ actW from hmapZ]
  unfold zadDefect
  rw [hKfin, hZfin]

end LinearEquivCongr

/-! ## Block decomposition of modules over a binary product algebra -/

section ProdHelpers

variable {K A₁ A₂ V : Type*} [Field K]
  [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
  [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
  [IsScalarTower K (A₁ × A₂) V]

/-- The first central idempotent `(1, 0)` of a binary product algebra. -/
def idemFirst (A₁ A₂ : Type*) [One A₁] [Zero A₂] : A₁ × A₂ := (1, 0)

/-- The second central idempotent `(0, 1)` of a binary product algebra. -/
def idemSecond (A₁ A₂ : Type*) [Zero A₁] [One A₂] : A₁ × A₂ := (0, 1)

@[simp] lemma idemFirst_mul_self :
    idemFirst A₁ A₂ * idemFirst A₁ A₂ = idemFirst A₁ A₂ := by
  ext
  · change (1 : A₁) * 1 = 1
    rw [one_mul]
  · change (0 : A₂) * 0 = 0
    rw [zero_mul]

@[simp] lemma idemSecond_mul_self :
    idemSecond A₁ A₂ * idemSecond A₁ A₂ = idemSecond A₁ A₂ := by
  ext
  · change (0 : A₁) * 0 = 0
    rw [zero_mul]
  · change (1 : A₂) * 1 = 1
    rw [one_mul]

@[simp] lemma idemFirst_mul_idemSecond :
    idemFirst A₁ A₂ * idemSecond A₁ A₂ = 0 := by
  ext
  · change (1 : A₁) * 0 = 0
    rw [one_mul]
  · change (0 : A₂) * 1 = 0
    rw [zero_mul]

@[simp] lemma idemSecond_mul_idemFirst :
    idemSecond A₁ A₂ * idemFirst A₁ A₂ = 0 := by
  ext
  · change (0 : A₁) * 1 = 0
    rw [zero_mul]
  · change (1 : A₂) * 0 = 0
    rw [one_mul]

@[simp] lemma idemFirst_add_idemSecond :
    idemFirst A₁ A₂ + idemSecond A₁ A₂ = 1 := by
  ext
  · change (1 : A₁) + 0 = 1
    rw [add_zero]
  · change (0 : A₂) + 1 = 1
    rw [zero_add]

@[simp] lemma idemFirst_mul_block (a : A₁) :
    idemFirst A₁ A₂ * (a, (0 : A₂)) = (a, (0 : A₂)) := by
  ext
  · change (1 : A₁) * a = a
    rw [one_mul]
  · change (0 : A₂) * 0 = 0
    rw [zero_mul]

@[simp] lemma block_mul_idemFirst (a : A₁) :
    (a, (0 : A₂)) * idemFirst A₁ A₂ = (a, (0 : A₂)) := by
  ext
  · change a * 1 = a
    rw [mul_one]
  · change 0 * 0 = 0
    rw [zero_mul]

@[simp] lemma idemSecond_mul_block (a : A₂) :
    idemSecond A₁ A₂ * ((0 : A₁), a) = ((0 : A₁), a) := by
  ext
  · change 0 * 0 = 0
    rw [zero_mul]
  · change (1 : A₂) * a = a
    rw [one_mul]

@[simp] lemma block_mul_idemSecond (a : A₂) :
    ((0 : A₁), a) * idemSecond A₁ A₂ = ((0 : A₁), a) := by
  ext
  · change 0 * 0 = 0
    rw [zero_mul]
  · change a * 1 = a
    rw [mul_one]

lemma blockFirst_mul_blockFirst (a b : A₁) :
    ((a * b, (0 : A₂)) : A₁ × A₂) =
      (a, (0 : A₂)) * (b, (0 : A₂)) := by
  ext
  · rfl
  · change (0 : A₂) = 0 * 0
    rw [zero_mul]

lemma blockFirst_add_blockFirst (a b : A₁) :
    ((a + b, (0 : A₂)) : A₁ × A₂) =
      (a, (0 : A₂)) + (b, (0 : A₂)) := by
  ext
  · rfl
  · change (0 : A₂) = 0 + 0
    rw [add_zero]

lemma blockSecond_mul_blockSecond (a b : A₂) :
    (((0 : A₁), a * b) : A₁ × A₂) =
      ((0 : A₁), a) * ((0 : A₁), b) := by
  ext
  · change (0 : A₁) = 0 * 0
    rw [zero_mul]
  · rfl

lemma blockSecond_add_blockSecond (a b : A₂) :
    (((0 : A₁), a + b) : A₁ × A₂) =
      ((0 : A₁), a) + ((0 : A₁), b) := by
  ext
  · change (0 : A₁) = 0 + 0
    rw [add_zero]
  · rfl

/-- Scalar multiplication by `K` commutes with the action of any element of
the product algebra on a module `V`. -/
lemma smul_K_comm (e : A₁ × A₂) (c : K) (v : V) :
    e • (c • v) = c • (e • v) := by
  calc e • (c • v)
      = e • ((algebraMap K (A₁ × A₂)) c • v) := by
          rw [← IsScalarTower.algebraMap_smul (A₁ × A₂) c v]
    _ = (e * (algebraMap K (A₁ × A₂)) c) • v := by
          rw [← mul_smul]
    _ = ((algebraMap K (A₁ × A₂)) c * e) • v := by
          rw [← Algebra.commutes]
    _ = (algebraMap K (A₁ × A₂)) c • (e • v) := by
          rw [mul_smul]
    _ = c • (e • v) := by
          rw [IsScalarTower.algebraMap_smul (A₁ × A₂) c (e • v)]

end ProdHelpers

/-- The fixed-point subspace `(1,0) V` of a module over a binary product
algebra. -/
noncomputable def fixedFirst (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] : Submodule K V where
  carrier := {v : V | idemFirst A₁ A₂ • v = v}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, smul_zero]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_K_comm (K := K) (A₁ := A₁) (A₂ := A₂) (V := V), hx]

/-- The fixed-point subspace `(0,1) V` of a module over a binary product
algebra. -/
noncomputable def fixedSecond (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] : Submodule K V where
  carrier := {v : V | idemSecond A₁ A₂ • v = v}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, smul_zero]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_K_comm (K := K) (A₁ := A₁) (A₂ := A₂) (V := V), hx]

/-- The first block component of a module over `A₁ × A₂` is a module over
`A₁` via `a₁ ↦ (a₁, 0)`. -/
noncomputable instance fixedFirstModule (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] :
    Module A₁ (fixedFirst K A₁ A₂ V) where
  smul := fun a x =>
    ⟨(a, (0 : A₂)) • (x : V), by
      change idemFirst A₁ A₂ • ((a, (0 : A₂)) • (x : V)) = (a, (0 : A₂)) • (x : V)
      rw [← mul_smul, idemFirst_mul_block]⟩
  one_smul := by
    intro x
    apply Subtype.ext
    change idemFirst A₁ A₂ • (x : V) = (x : V)
    exact x.property
  mul_smul := by
    intro a b x
    apply Subtype.ext
    change ((a * b, (0 : A₂)) : A₁ × A₂) • (x : V) =
      (a, (0 : A₂)) • ((b, (0 : A₂)) • (x : V))
    rw [blockFirst_mul_blockFirst a b, mul_smul]
  smul_zero := by
    intro a
    apply Subtype.ext
    change (a, (0 : A₂)) • (0 : V) = 0
    exact smul_zero (a, (0 : A₂))
  smul_add := by
    intro a x y
    apply Subtype.ext
    change (a, (0 : A₂)) • ((x : V) + (y : V)) =
      (a, (0 : A₂)) • (x : V) + (a, (0 : A₂)) • (y : V)
    exact smul_add (a, (0 : A₂)) (x : V) (y : V)
  add_smul := by
    intro a b x
    apply Subtype.ext
    change (((a + b, (0 : A₂)) : A₁ × A₂)) • (x : V) =
      (a, (0 : A₂)) • (x : V) + (b, (0 : A₂)) • (x : V)
    rw [blockFirst_add_blockFirst a b]
    exact add_smul (a, (0 : A₂)) (b, (0 : A₂)) (x : V)
  zero_smul := by
    intro x
    apply Subtype.ext
    change ((0 : A₁), (0 : A₂)) • (x : V) = 0
    exact zero_smul (A₁ × A₂) (x : V)

/-- Compatibility of the `K`-scalar action and the `A₁`-action on the first
block component. -/
noncomputable instance fixedFirstIsScalarTower (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] :
    IsScalarTower K A₁ (fixedFirst K A₁ A₂ V) where
  smul_assoc := by
    intro c a x
    apply Subtype.ext
    change (((c • a, (0 : A₂)) : A₁ × A₂)) • (x : V) =
      c • (((a, (0 : A₂)) : A₁ × A₂) • (x : V))
    calc ((c • a, (0 : A₂)) : A₁ × A₂) • (x : V)
        = (c • ((a, (0 : A₂)) : A₁ × A₂)) • (x : V) := by
            congr 1
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_zero]
      _ = ((algebraMap K (A₁ × A₂)) c * ((a, (0 : A₂)) : A₁ × A₂)) • (x : V) := by
            rw [Algebra.smul_def]
      _ = (algebraMap K (A₁ × A₂)) c •
            (((a, (0 : A₂)) : A₁ × A₂) • (x : V)) := by
            rw [mul_smul]
      _ = c • (((a, (0 : A₂)) : A₁ × A₂) • (x : V)) := by
            rw [IsScalarTower.algebraMap_smul (A₁ × A₂) c]

/-- The second block component of a module over `A₁ × A₂` is a module over
`A₂` via `a₂ ↦ (0, a₂)`. -/
noncomputable instance fixedSecondModule (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] :
    Module A₂ (fixedSecond K A₁ A₂ V) where
  smul := fun a x =>
    ⟨((0 : A₁), a) • (x : V), by
      change idemSecond A₁ A₂ • (((0 : A₁), a) • (x : V)) =
        ((0 : A₁), a) • (x : V)
      rw [← mul_smul, idemSecond_mul_block]⟩
  one_smul := by
    intro x
    apply Subtype.ext
    change idemSecond A₁ A₂ • (x : V) = (x : V)
    exact x.property
  mul_smul := by
    intro a b x
    apply Subtype.ext
    change (((0 : A₁), a * b) : A₁ × A₂) • (x : V) =
      ((0 : A₁), a) • (((0 : A₁), b) • (x : V))
    rw [blockSecond_mul_blockSecond a b, mul_smul]
  smul_zero := by
    intro a
    apply Subtype.ext
    change ((0 : A₁), a) • (0 : V) = 0
    exact smul_zero ((0 : A₁), a)
  smul_add := by
    intro a x y
    apply Subtype.ext
    change ((0 : A₁), a) • ((x : V) + (y : V)) =
      ((0 : A₁), a) • (x : V) + ((0 : A₁), a) • (y : V)
    exact smul_add ((0 : A₁), a) (x : V) (y : V)
  add_smul := by
    intro a b x
    apply Subtype.ext
    change (((0 : A₁), a + b) : A₁ × A₂) • (x : V) =
      ((0 : A₁), a) • (x : V) + ((0 : A₁), b) • (x : V)
    rw [blockSecond_add_blockSecond a b]
    exact add_smul ((0 : A₁), a) ((0 : A₁), b) (x : V)
  zero_smul := by
    intro x
    apply Subtype.ext
    change ((0 : A₁), (0 : A₂)) • (x : V) = 0
    exact zero_smul (A₁ × A₂) (x : V)

/-- Compatibility of the `K`-scalar action and the `A₂`-action on the second
block component. -/
noncomputable instance fixedSecondIsScalarTower (K A₁ A₂ V : Type*) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
    [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
    [IsScalarTower K (A₁ × A₂) V] :
    IsScalarTower K A₂ (fixedSecond K A₁ A₂ V) where
  smul_assoc := by
    intro c a x
    apply Subtype.ext
    change (((0 : A₁), c • a) : A₁ × A₂) • (x : V) =
      c • (((0 : A₁), a) : A₁ × A₂) • (x : V)
    calc (((0 : A₁), c • a) : A₁ × A₂) • (x : V)
        = (c • ((0 : A₁), a) : A₁ × A₂) • (x : V) := by
            congr 1
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_zero]
      _ = ((algebraMap K (A₁ × A₂)) c * ((0 : A₁), a) : A₁ × A₂) • (x : V) := by
            rw [Algebra.smul_def]
      _ = (algebraMap K (A₁ × A₂)) c •
            ((((0 : A₁), a) : A₁ × A₂) • (x : V)) := by
            rw [mul_smul]
      _ = c • ((((0 : A₁), a) : A₁ × A₂) • (x : V)) := by
            rw [IsScalarTower.algebraMap_smul (A₁ × A₂) c]

section ProdModuleDecomp

variable {K A₁ A₂ V : Type*} [Field K]
  [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]
  [AddCommGroup V] [Module K V] [Module (A₁ × A₂) V]
  [IsScalarTower K (A₁ × A₂) V]

/-- The canonical `K`-linear decomposition `V ≃ (1,0)V × (0,1)V`. -/
noncomputable def prodDecompEquiv :
    V ≃ₗ[K] fixedFirst K A₁ A₂ V × fixedSecond K A₁ A₂ V where
  toFun := fun v =>
    (⟨idemFirst A₁ A₂ • v, by
        change idemFirst A₁ A₂ • (idemFirst A₁ A₂ • v) = idemFirst A₁ A₂ • v
        rw [← mul_smul, idemFirst_mul_self]⟩,
      ⟨idemSecond A₁ A₂ • v, by
        change idemSecond A₁ A₂ • (idemSecond A₁ A₂ • v) = idemSecond A₁ A₂ • v
        rw [← mul_smul, idemSecond_mul_self]⟩)
  invFun := fun w => (w.1 : V) + (w.2 : V)
  left_inv := by
    intro v
    change idemFirst A₁ A₂ • v + idemSecond A₁ A₂ • v = v
    rw [← add_smul, idemFirst_add_idemSecond, one_smul]
  right_inv := by
    intro w
    rcases w with ⟨w₁, w₂⟩
    apply Prod.ext
    · apply Subtype.ext
      change idemFirst A₁ A₂ • ((w₁ : V) + (w₂ : V)) = (w₁ : V)
      rw [smul_add]
      have h₁ : idemFirst A₁ A₂ • (w₁ : V) = (w₁ : V) := w₁.property
      have h₂ : idemFirst A₁ A₂ • (w₂ : V) = 0 := by
        have hp : idemSecond A₁ A₂ • (w₂ : V) = (w₂ : V) := w₂.property
        calc idemFirst A₁ A₂ • (w₂ : V)
            = idemFirst A₁ A₂ • (idemSecond A₁ A₂ • (w₂ : V)) := by rw [hp]
          _ = (idemFirst A₁ A₂ * idemSecond A₁ A₂) • (w₂ : V) := by rw [← mul_smul]
          _ = 0 := by rw [idemFirst_mul_idemSecond, zero_smul]
      rw [h₁, h₂, add_zero]
    · apply Subtype.ext
      change idemSecond A₁ A₂ • ((w₁ : V) + (w₂ : V)) = (w₂ : V)
      rw [smul_add]
      have h₁ : idemSecond A₁ A₂ • (w₁ : V) = 0 := by
        have hp : idemFirst A₁ A₂ • (w₁ : V) = (w₁ : V) := w₁.property
        calc idemSecond A₁ A₂ • (w₁ : V)
            = idemSecond A₁ A₂ • (idemFirst A₁ A₂ • (w₁ : V)) := by rw [hp]
          _ = (idemSecond A₁ A₂ * idemFirst A₁ A₂) • (w₁ : V) := by rw [← mul_smul]
          _ = 0 := by rw [idemSecond_mul_idemFirst, zero_smul]
      have h₂ : idemSecond A₁ A₂ • (w₂ : V) = (w₂ : V) := w₂.property
      rw [h₁, h₂, zero_add]
  map_add' := by
    intro v w
    apply Prod.ext
    · apply Subtype.ext
      change idemFirst A₁ A₂ • (v + w) =
        idemFirst A₁ A₂ • v + idemFirst A₁ A₂ • w
      rw [smul_add]
    · apply Subtype.ext
      change idemSecond A₁ A₂ • (v + w) =
        idemSecond A₁ A₂ • v + idemSecond A₁ A₂ • w
      rw [smul_add]
  map_smul' := by
    intro c v
    apply Prod.ext
    · apply Subtype.ext
      change idemFirst A₁ A₂ • (c • v) = c • (idemFirst A₁ A₂ • v)
      rw [smul_K_comm]
    · apply Subtype.ext
      change idemSecond A₁ A₂ • (c • v) = c • (idemSecond A₁ A₂ • v)
      rw [smul_K_comm]

/-- The decomposition equivalence intertwines the `A₁ × A₂`-action on `V`
with the block action on the two idempotent components. -/
lemma prodDecompEquiv_intertwine (a : A₁ × A₂) (v : V) :
    prodDecompEquiv (moduleAct K (A₁ × A₂) V a v) =
      blockAct (moduleAct K A₁ (fixedFirst K A₁ A₂ V))
        (moduleAct K A₂ (fixedSecond K A₁ A₂ V)) a (prodDecompEquiv v) := by
  apply Prod.ext
  · apply Subtype.ext
    change idemFirst A₁ A₂ • (a • v) =
      ((a.1, (0 : A₂)) : A₁ × A₂) • (idemFirst A₁ A₂ • v)
    calc idemFirst A₁ A₂ • (a • v)
        = (idemFirst A₁ A₂ * a) • v := by rw [← mul_smul]
      _ = ((a.1, (0 : A₂)) : A₁ × A₂) • (idemFirst A₁ A₂ • v) := by
          rw [← mul_smul]
          congr 1
          ext <;> simp only [Prod.fst_mul, Prod.snd_mul, idemFirst, idemSecond,
            one_mul, zero_mul, mul_one, mul_zero]
  · apply Subtype.ext
    change idemSecond A₁ A₂ • (a • v) =
      (((0 : A₁), a.2) : A₁ × A₂) • (idemSecond A₁ A₂ • v)
    calc idemSecond A₁ A₂ • (a • v)
        = (idemSecond A₁ A₂ * a) • v := by rw [← mul_smul]
      _ = (((0 : A₁), a.2) : A₁ × A₂) • (idemSecond A₁ A₂ • v) := by
          rw [← mul_smul]
          congr 1
          ext <;> simp only [Prod.fst_mul, Prod.snd_mul, idemFirst, idemSecond,
            one_mul, zero_mul, mul_one, mul_zero]

/-- Block decomposition of ZAD modules over a binary product algebra. -/
theorem isZADModule_prod_iff :
    IsZADModule K (A₁ × A₂) V ↔
      IsZADModule K A₁ (fixedFirst K A₁ A₂ V) ∧
        IsZADModule K A₂ (fixedSecond K A₁ A₂ V) := by
  have hiff := isZAD_congr_of_linearEquiv prodDecompEquiv
    (moduleAct K (A₁ × A₂) V)
    (blockAct (moduleAct K A₁ (fixedFirst K A₁ A₂ V))
      (moduleAct K A₂ (fixedSecond K A₁ A₂ V)))
    prodDecompEquiv_intertwine
  unfold IsZADModule
  rw [hiff, isZAD_blockAct]

/-- Additivity of the defect over the two block components of a module over a
binary product algebra. -/
theorem zadDefect_moduleAct_prod [FiniteDimensional K A₁] [FiniteDimensional K A₂]
    [FiniteDimensional K V] :
    zadDefect (moduleAct K (A₁ × A₂) V) =
      zadDefect (moduleAct K A₁ (fixedFirst K A₁ A₂ V)) +
        zadDefect (moduleAct K A₂ (fixedSecond K A₁ A₂ V)) := by
  have hiff := zadDefect_congr_of_linearEquiv prodDecompEquiv
    (moduleAct K (A₁ × A₂) V)
    (blockAct (moduleAct K A₁ (fixedFirst K A₁ A₂ V))
      (moduleAct K A₂ (fixedSecond K A₁ A₂ V)))
    prodDecompEquiv_intertwine
  rw [hiff, zadDefect_blockAct]

end ProdModuleDecomp

end Semi
end Zad
end Zpd
