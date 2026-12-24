import Research.Zpd.Foundation

open Research.Zpd

/-!
# Nonunital decomposition for zero action determined modules

This file formalizes Theorem `thm:nonunital-decomposition` and Corollary
`cor:nonunital-regular` of `papers/zpd-zad-modules.tex`.

The algebra is `A = S ⊕ N` with `S` a unital associative `K`-algebra and `N`
a (possibly nonunital) algebra with `N² = 0`.  In particular `A` is not unital
unless `N = 0`, and an `A`-module is a module in the nonunital sense.

We first record the general definitions of the tensor kernel `K(A,V)`, the
zero-action tensor span `Z(A,V)`, the zero action determined predicate and the
defect, for a general bilinear action `act : A →ₗ[K] V →ₗ[K] V` (no unitality
of `A` and no identity axiom is assumed).
-/

open scoped TensorProduct
open LinearMap

namespace Zpd

variable {K : Type*} [Field K]

/-! ## General tensor kernel and zero-action span for a bilinear action -/

section Action

variable {A V : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- The linear map `A ⊗[K] V → V` induced by a bilinear action
`act : A →ₗ[K] V →ₗ[K] V`. -/
noncomputable def actionTensor (act : A →ₗ[K] V →ₗ[K] V) : A ⊗[K] V →ₗ[K] V :=
  TensorProduct.lift act

@[simp]
lemma actionTensor_tmul (act : A →ₗ[K] V →ₗ[K] V) (a : A) (v : V) :
    actionTensor act (a ⊗ₜ[K] v) = act a v :=
  rfl

/-- `K(A,V) = ker(A ⊗ V → V)` for the action `act`. -/
noncomputable def actionK (act : A →ₗ[K] V →ₗ[K] V) : Submodule K (A ⊗[K] V) :=
  LinearMap.ker (actionTensor act)

/-- `Z(A,V) = span {a ⊗ v | act a v = 0}`. -/
noncomputable def actionZ (act : A →ₗ[K] V →ₗ[K] V) : Submodule K (A ⊗[K] V) :=
  Submodule.span K {t : A ⊗[K] V | ∃ a v, act a v = 0 ∧ t = a ⊗ₜ[K] v}

lemma mem_actionK_iff (act : A →ₗ[K] V →ₗ[K] V) (t : A ⊗[K] V) :
    t ∈ actionK act ↔ actionTensor act t = 0 :=
  LinearMap.mem_ker

lemma mem_actionK_tmul (act : A →ₗ[K] V →ₗ[K] V) {a : A} {v : V}
    (h : act a v = 0) : a ⊗ₜ[K] v ∈ actionK act := by
  rw [mem_actionK_iff, actionTensor_tmul]
  exact h

lemma tmul_mem_actionZ (act : A →ₗ[K] V →ₗ[K] V) {a : A} {v : V}
    (h : act a v = 0) : a ⊗ₜ[K] v ∈ actionZ act :=
  Submodule.subset_span ⟨a, v, h, rfl⟩

lemma actionZ_le_actionK (act : A →ₗ[K] V →ₗ[K] V) :
    actionZ act ≤ actionK act := by
  rw [actionZ, Submodule.span_le]
  rintro t ⟨a, v, h, rfl⟩
  exact mem_actionK_tmul act h

/-- `V` is zero action determined for the bilinear action `act` when
`K(A,V) = Z(A,V)`. -/
def IsZAD (act : A →ₗ[K] V →ₗ[K] V) : Prop :=
  actionK act = actionZ act

lemma IsZAD.le {act : A →ₗ[K] V →ₗ[K] V} (h : IsZAD act) : actionK act ≤ actionZ act := by
  rw [h]

lemma isZAD_iff {act : A →ₗ[K] V →ₗ[K] V} :
    IsZAD act ↔ actionK act = actionZ act := Iff.rfl

/-- The defect `δ(A,V) = dim K(A,V) - dim Z(A,V)`.  Only used in the
finite-dimensional setting; it is nonnegative because `Z ⊆ K`. -/
noncomputable def actionDefect [FiniteDimensional K (A ⊗[K] V)]
    (act : A →ₗ[K] V →ₗ[K] V) : ℕ :=
  Module.finrank K (actionK act) - Module.finrank K (actionZ act)

lemma actionDefect_eq_zero_iff [FiniteDimensional K (A ⊗[K] V)]
    (act : A →ₗ[K] V →ₗ[K] V) :
    actionDefect act = 0 ↔ IsZAD act := by
  rw [actionDefect, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact (Submodule.eq_of_le_of_finrank_le (actionZ_le_actionK act) h).symm
  · intro h
    rw [h]

end Action

/-! ## Restriction of a bilinear action to an invariant submodule -/

section Restrict

variable {A V : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Restrict a bilinear action to an invariant submodule `p`. -/
noncomputable def restrictAction (act : A →ₗ[K] V →ₗ[K] V) (p : Submodule K V)
    (hp : ∀ a x, x ∈ p → act a x ∈ p) : A →ₗ[K] p →ₗ[K] p :=
  LinearMap.mk₂ K (fun a x => ⟨act a (x : V), hp a x x.2⟩)
    (fun a₁ a₂ x => by
      ext
      simp only [Submodule.coe_add]
      simpa using congrFun (map_add act a₁ a₂) (x : V))
    (fun c a x => by
      ext
      simp only [Submodule.coe_smul]
      simpa using congrFun (map_smul act c a) (x : V))
    (fun a x₁ x₂ => by
      ext
      simp only [Submodule.coe_add]
      exact map_add (act a) (x₁ : V) (x₂ : V))
    (fun c a x => by
      ext
      simp only [Submodule.coe_smul]
      exact map_smul (act a) c (x : V))

@[simp]
lemma restrictAction_apply (act : A →ₗ[K] V →ₗ[K] V) (p : Submodule K V)
    (hp : ∀ a x, x ∈ p → act a x ∈ p) (a : A) (x : p) :
    (restrictAction act p hp a x : V) = act a (x : V) :=
  rfl

end Restrict

/-! ## The nonunital algebra `A = S ⊕ N` with `N² = 0` -/

section Decomp

variable {S N V : Type*}
  [Ring S] [Algebra K S]
  [AddCommGroup N] [Module K N]
  [AddCommGroup V] [Module K V]

/-- A bilinear action of `A = S × N` on `V`, where the product on `A` is
`(s,n)(s',n') = (s s', 0)` (componentwise product and `N² = 0`). -/
structure DecompAction (K S N V : Type*)
    [Field K] [Ring S] [Algebra K S]
    [AddCommGroup N] [Module K N]
    [AddCommGroup V] [Module K V] where
  act : (S × N) →ₗ[K] V →ₗ[K] V
  assoc : ∀ (a b : S × N) (v : V),
    act (a.1 * b.1, 0) v = act a (act b v)

namespace DecompAction

variable (ac : DecompAction K S N V)

/-- The `S`-part of the action, `s ↦ act (s,0)`. -/
noncomputable def actS : S →ₗ[K] V →ₗ[K] V :=
  ac.act.comp (LinearMap.inl K S N)

/-- The `N`-part of the action, `n ↦ act (0,n)`. -/
noncomputable def actN : N →ₗ[K] V →ₗ[K] V :=
  ac.act.comp (LinearMap.inr K S N)

@[simp] lemma actS_apply (s : S) (v : V) : ac.actS s v = ac.act (s, 0) v := rfl
@[simp] lemma actN_apply (n : N) (v : V) : ac.actN n v = ac.act (0, n) v := rfl
lemma act_pair_apply (s : S) (n : N) (v : V) :
    ac.act (s, n) v = ac.actS s v + ac.actN n v := by
  have h : (s, n) = (s, 0) + (0, n) := by
    ext
    · simp only [Prod.fst_add, add_zero]
    · simp only [Prod.snd_add, zero_add]
  rw [h, map_add]
  rfl

lemma actS_mul (s t : S) (v : V) : ac.actS (s * t) v = ac.actS s (ac.actS t v) := by
  simpa [actS, LinearMap.comp_apply] using ac.assoc (s, 0) (t, 0) v

@[simp] lemma act_zero_apply (v : V) : ac.act (0 : S × N) v = 0 := by
  rw [map_zero]
  rfl

lemma actN_mul_zero (n m : N) (v : V) : ac.actN n (ac.actN m v) = 0 := by
  have h := ac.assoc (0, n) (0, m) v
  have h0 : ((0 : S) * 0, (0 : N)) = (0 : S × N) := by
    ext
    · simp only [MulZeroClass.zero_mul, Prod.fst_zero]
    · rfl
  rw [h0] at h
  simp only [actN_apply]
  rw [← h]
  exact ac.act_zero_apply v

lemma actS_actN_zero (s : S) (n : N) (v : V) : ac.actS s (ac.actN n v) = 0 := by
  have h := ac.assoc (s, 0) (0, n) v
  have h0 : (s * (0 : S), (0 : N)) = (0 : S × N) := by
    ext
    · simp only [MulZeroClass.mul_zero, Prod.fst_zero]
    · rfl
  rw [h0] at h
  simp only [actS_apply, actN_apply]
  rw [← h]
  exact ac.act_zero_apply v

lemma actN_actS_zero (n : N) (s : S) (v : V) : ac.actN n (ac.actS s v) = 0 := by
  have h := ac.assoc (0, n) (s, 0) v
  have h0 : ((0 : S) * s, (0 : N)) = (0 : S × N) := by
    ext
    · simp only [MulZeroClass.zero_mul, Prod.fst_zero]
    · rfl
  rw [h0] at h
  simp only [actS_apply, actN_apply]
  rw [← h]
  exact ac.act_zero_apply v

/-- The idempotent `E` given by the action of `e = (1_S, 0)`. -/
noncomputable def E : V →ₗ[K] V := ac.act (1, 0)

@[simp] lemma E_apply (v : V) : ac.E v = ac.actS 1 v := rfl

lemma E_idem : ac.E.comp ac.E = ac.E := by
  ext v
  change ac.act (1, 0) (ac.act (1, 0) v) = ac.act (1, 0) v
  rw [← ac.assoc (1, 0) (1, 0) v]
  simp only [one_mul]

lemma E_idempotentElem : IsIdempotentElem ac.E := by
  -- `IsIdempotentElem` for endomorphisms is multiplication, i.e. composition
  change ac.E * ac.E = ac.E
  exact ac.E_idem

/-- `U = E V`, the image of the idempotent `E`. -/
noncomputable def Usub : Submodule K V := LinearMap.range ac.E

/-- `W = ker E`, the kernel of the idempotent `E`. -/
noncomputable def Wsub : Submodule K V := LinearMap.ker ac.E

lemma isCompl_UsbWsub : IsCompl ac.Usub ac.Wsub :=
  ac.E_idempotentElem.isCompl

/-- The projection `E` acts as the identity on `U = range E`. -/
lemma E_eq_self_of_mem_U {u : V} (hu : u ∈ ac.Usub) : ac.E u = u :=
  (ac.E_idempotentElem.mem_range_iff).mp hu

lemma actS_mem_U (s : S) (v : V) : ac.actS s v ∈ ac.Usub := by
  refine ⟨ac.actS s v, ?_⟩
  change ac.act (1, 0) (ac.act (s, 0) v) = ac.act (s, 0) v
  rw [← ac.assoc (1, 0) (s, 0) v]
  simp only [one_mul]

lemma actS_maps_U (s : S) {x : V} (hx : x ∈ ac.Usub) : ac.actS s x ∈ ac.Usub :=
  ac.actS_mem_U s x

lemma actS_eq_actS_comp_E (s : S) : ac.actS s = (ac.actS s).comp ac.E := by
  ext v
  change ac.act (s, 0) v = ac.act (s, 0) (ac.act (1, 0) v)
  rw [← ac.assoc (s, 0) (1, 0) v]
  simp only [mul_one]

lemma actS_kills_W (s : S) {w : V} (hw : w ∈ ac.Wsub) : ac.actS s w = 0 := by
  have hw' : ac.E w = 0 := hw
  rw [ac.actS_eq_actS_comp_E s]
  change ac.actS s (ac.E w) = 0
  rw [hw']
  exact map_zero (ac.actS s)

lemma actN_kills_U (n : N) {u : V} (hu : u ∈ ac.Usub) : ac.actN n u = 0 := by
  rw [← ac.E_eq_self_of_mem_U hu]
  change ac.actN n (ac.E u) = 0
  change ac.act (0, n) (ac.act (1, 0) u) = 0
  rw [← ac.assoc (0, n) (1, 0) u]
  simp only [MulZeroClass.zero_mul]
  exact ac.act_zero_apply u

lemma E_actN_zero (n : N) (v : V) : ac.E (ac.actN n v) = 0 := by
  change ac.act (1, 0) (ac.act (0, n) v) = 0
  rw [← ac.assoc (1, 0) (0, n) v]
  simp only [MulZeroClass.mul_zero]
  exact ac.act_zero_apply v

lemma actN_maps_W (n : N) {w : V} (hw : w ∈ ac.Wsub) : ac.actN n w ∈ ac.Wsub :=
  ac.E_actN_zero n w

lemma actS_one_on_U (u : ac.Usub) : ac.actS 1 (u : V) = u := by
  change ac.E (u : V) = (u : V)
  exact ac.E_eq_self_of_mem_U u.2

/-- The restricted unital `S`-action on `U = EV`. -/
noncomputable def actSU : S →ₗ[K] ac.Usub →ₗ[K] ac.Usub :=
  restrictAction ac.actS ac.Usub (fun s x hx => ac.actS_maps_U s hx)

/-- The restricted `N`-action on `W = ker E`. -/
noncomputable def actNW : N →ₗ[K] ac.Wsub →ₗ[K] ac.Wsub :=
  restrictAction ac.actN ac.Wsub (fun n x hx => ac.actN_maps_W n hx)

@[simp] lemma actSU_apply (s : S) (u : ac.Usub) :
    (ac.actSU s u : V) = ac.actS s (u : V) := rfl
@[simp] lemma actNW_apply (n : N) (w : ac.Wsub) :
    (ac.actNW n w : V) = ac.actN n (w : V) := rfl

lemma actSU_mul (s t : S) (u : ac.Usub) :
    ac.actSU (s * t) u = ac.actSU s (ac.actSU t u) := by
  apply Subtype.ext
  simp only [actSU_apply]
  exact ac.actS_mul s t (u : V)

lemma actSU_one (u : ac.Usub) : ac.actSU 1 u = u := by
  apply Subtype.ext
  exact ac.actS_one_on_U u

lemma actNW_mul_zero (n m : N) (w : ac.Wsub) :
    ac.actNW n (ac.actNW m w) = 0 := by
  apply Subtype.ext
  simp only [actNW_apply]
  change ac.actN n (ac.actN m (w : V)) = 0
  exact ac.actN_mul_zero n m (w : V)

/-! ### The Peirce decomposition `V ≃ U × W` and the four tensor blocks -/

/-- The linear equivalence `U × W ≃ₗ V` coming from `V = U ⊕ W`. -/
noncomputable def eUW : (ac.Usub × ac.Wsub) ≃ₗ[K] V :=
  Submodule.prodEquivOfIsCompl ac.Usub ac.Wsub ac.isCompl_UsbWsub

lemma eUW_apply (u : ac.Usub) (w : ac.Wsub) :
    ac.eUW (u, w) = (u : V) + (w : V) :=
  Submodule.coe_prodEquivOfIsCompl' ac.Usub ac.Wsub ac.isCompl_UsbWsub (u, w)

lemma eUW_symm_fst (v : V) : ((ac.eUW.symm v).1 : V) = ac.E v := by
  change (ac.Usub.projectionOnto ac.Wsub ac.isCompl_UsbWsub v : V) = ac.E v
  rw [Submodule.coe_projectionOnto_apply]
  change (LinearMap.range ac.E).projection (LinearMap.ker ac.E) ac.isCompl_UsbWsub v = ac.E v
  rw [← ac.E_idempotentElem.eq_projection]

lemma eUW_symm_add (v : V) :
    ((ac.eUW.symm v).1 : V) + ((ac.eUW.symm v).2 : V) = v := by
  have h := ac.eUW.apply_symm_apply v
  simpa [eUW, Submodule.coe_prodEquivOfIsCompl'] using h

lemma eUW_symm_snd (v : V) : ((ac.eUW.symm v).2 : V) = v - ac.E v := by
  have hsum := ac.eUW_symm_add v
  have hfst := ac.eUW_symm_fst v
  calc
    ((ac.eUW.symm v).2 : V)
        = (((ac.eUW.symm v).1 : V) + ((ac.eUW.symm v).2 : V)) - ((ac.eUW.symm v).1 : V) := by
          abel
    _ = v - ac.E v := by rw [hsum, hfst]

/-- Tensor product decomposition on one side: `M ⊗ V ≃ (M ⊗ U) × (M ⊗ W)`. -/
noncomputable def tensorSide (M : Type*) [AddCommGroup M] [Module K M] :
    M ⊗[K] V ≃ₗ[K] ((M ⊗[K] ac.Usub) × (M ⊗[K] ac.Wsub)) :=
  (TensorProduct.congr (LinearEquiv.refl K M) ac.eUW.symm).trans
    (TensorProduct.prodRight K K M ac.Usub ac.Wsub)

lemma tensorSide_tmul (M : Type*) [AddCommGroup M] [Module K M] (m : M) (v : V) :
    ac.tensorSide M (m ⊗ₜ[K] v) =
      (m ⊗ₜ[K] (ac.eUW.symm v).1, m ⊗ₜ[K] (ac.eUW.symm v).2) := by
  simp only [tensorSide, LinearEquiv.trans_apply, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.congr_tmul, TensorProduct.prodRight_tmul]
  rfl

/-- The four-block tensor decomposition
`(S × N) ⊗ V ≃ (S ⊗ U) × (S ⊗ W) × (N ⊗ U) × (N ⊗ W)`. -/
noncomputable def tensorDecomp :
    (S × N) ⊗[K] V ≃ₗ[K]
      (((S ⊗[K] ac.Usub) × (S ⊗[K] ac.Wsub)) ×
      ((N ⊗[K] ac.Usub) × (N ⊗[K] ac.Wsub))) :=
  (TensorProduct.prodLeft K K S N V).trans
    ((ac.tensorSide S).prodCongr (ac.tensorSide N))

/-- The codomain type of `tensorDecomp`, regrouping the four tensor blocks. -/
abbrev blockSpace :=
  (((S ⊗[K] ac.Usub) × (S ⊗[K] ac.Wsub)) ×
    ((N ⊗[K] ac.Usub) × (N ⊗[K] ac.Wsub)))

lemma tensorDecomp_tmul (s : S) (n : N) (v : V) :
    ac.tensorDecomp ((s, n) ⊗ₜ[K] v) =
      ((s ⊗ₜ[K] (ac.eUW.symm v).1, s ⊗ₜ[K] (ac.eUW.symm v).2),
       (n ⊗ₜ[K] (ac.eUW.symm v).1, n ⊗ₜ[K] (ac.eUW.symm v).2)) := by
  simp only [tensorDecomp, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    Prod.map_apply]
  rw [TensorProduct.prodLeft_tmul]
  simp only [tensorSide_tmul]

/-! ### Coordinates of `eUW.symm` on `U` and `W` -/

lemma eUW_symm_apply_coe_U (u : ac.Usub) :
    ac.eUW.symm (u : V) = (u, 0) := by
  apply ac.eUW.injective
  rw [ac.eUW.apply_symm_apply, ac.eUW_apply]
  simp only [Submodule.coe_zero, add_zero]

lemma eUW_symm_apply_coe_W (w : ac.Wsub) :
    ac.eUW.symm (w : V) = (0, w) := by
  apply ac.eUW.injective
  rw [ac.eUW.apply_symm_apply, ac.eUW_apply]
  simp only [Submodule.coe_zero, zero_add]

/-- The four single-block inverse images under `tensorDecomp`. -/
lemma tensorDecomp_symm_SU (s : S) (u : ac.Usub) :
    ac.tensorDecomp.symm (((s ⊗ₜ[K] u, 0), (0, 0))) =
      (s, 0) ⊗ₜ[K] (u : V) := by
  apply ac.tensorDecomp.injective
  rw [LinearEquiv.apply_symm_apply, ac.tensorDecomp_tmul, ac.eUW_symm_apply_coe_U]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]

lemma tensorDecomp_symm_SW (s : S) (w : ac.Wsub) :
    ac.tensorDecomp.symm (((0, s ⊗ₜ[K] w), (0, 0))) =
      (s, 0) ⊗ₜ[K] (w : V) := by
  apply ac.tensorDecomp.injective
  rw [LinearEquiv.apply_symm_apply, ac.tensorDecomp_tmul, ac.eUW_symm_apply_coe_W]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]

lemma tensorDecomp_symm_NU (n : N) (u : ac.Usub) :
    ac.tensorDecomp.symm (((0, 0), (n ⊗ₜ[K] u, 0))) =
      (0, n) ⊗ₜ[K] (u : V) := by
  apply ac.tensorDecomp.injective
  rw [LinearEquiv.apply_symm_apply, ac.tensorDecomp_tmul, ac.eUW_symm_apply_coe_U]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]

lemma tensorDecomp_symm_NW (n : N) (w : ac.Wsub) :
    ac.tensorDecomp.symm (((0, 0), (0, n ⊗ₜ[K] w))) =
      (0, n) ⊗ₜ[K] (w : V) := by
  apply ac.tensorDecomp.injective
  rw [LinearEquiv.apply_symm_apply, ac.tensorDecomp_tmul, ac.eUW_symm_apply_coe_W]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]

/-! ### The key formula: the action tensor is block diagonal -/

lemma actionTensor_act_eq (t : (S × N) ⊗[K] V) :
    actionTensor ac.act t =
      ((actionTensor ac.actSU) ((ac.tensorDecomp t).1.1) : V) +
      ((actionTensor ac.actNW) ((ac.tensorDecomp t).2.2) : V) := by
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
      rcases a with ⟨s, n⟩
      rw [actionTensor_tmul, ac.tensorDecomp_tmul]
      simp only [actionTensor_tmul, actSU_apply, actNW_apply]
      let hu : ac.Usub := (ac.eUW.symm v).1
      let hw : ac.Wsub := (ac.eUW.symm v).2
      have hv : (hu : V) + (hw : V) = v := ac.eUW_symm_add v
      rw [ac.act_pair_apply]
      calc
        ac.actS s v + ac.actN n v
            = ac.actS s ((hu : V) + (hw : V)) + ac.actN n ((hu : V) + (hw : V)) := by
                rw [hv]
        _ = (ac.actS s hu + ac.actS s hw) + (ac.actN n hu + ac.actN n hw) := by
              rw [map_add, map_add]
        _ = ac.actS s hu + ac.actN n hw := by
              rw [ac.actS_kills_W s hw.2, ac.actN_kills_U n hu.2]
              simp only [add_zero, zero_add]
  | add x y hx hy =>
      simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      abel

/-- The zero-action condition on `(s,n) ⊗ v` splits into the `S`-part on `U`
and the `N`-part on `W`. -/
lemma act_eq_zero_iff (s : S) (n : N) (v : V) :
    ac.act (s, n) v = 0 ↔
      ac.actSU s (ac.eUW.symm v).1 = 0 ∧ ac.actNW n (ac.eUW.symm v).2 = 0 := by
  let hu : ac.Usub := (ac.eUW.symm v).1
  let hw : ac.Wsub := (ac.eUW.symm v).2
  have hv : (hu : V) + (hw : V) = v := ac.eUW_symm_add v
  have hmain : ac.act (s, n) v =
      (ac.actSU s hu : V) + (ac.actNW n hw : V) := by
    rw [ac.act_pair_apply]
    calc
      ac.actS s v + ac.actN n v
          = ac.actS s ((hu : V) + (hw : V)) + ac.actN n ((hu : V) + (hw : V)) := by
              rw [hv]
      _ = (ac.actS s hu + ac.actS s hw) + (ac.actN n hu + ac.actN n hw) := by
            rw [map_add, map_add]
      _ = ac.actS s hu + ac.actN n hw := by
            rw [ac.actS_kills_W s hw.2, ac.actN_kills_U n hu.2]
            simp only [add_zero, zero_add]
      _ = (ac.actSU s hu : V) + (ac.actNW n hw : V) := rfl
  have hzero : ∀ (u : ac.Usub) (w : ac.Wsub),
      (u : V) + (w : V) = 0 ↔ u = 0 ∧ w = 0 := by
    intro u w
    constructor
    · intro h
      have h' : ac.eUW (u, w) = ac.eUW (0, 0) := by
        rw [ac.eUW_apply, ac.eUW_apply]
        simpa using h
      have hinj := ac.eUW.injective h'
      constructor
      · apply Subtype.ext
        simpa using congrArg (fun p : ac.Usub × ac.Wsub => (p.1 : V)) hinj
      · apply Subtype.ext
        simpa using congrArg (fun p : ac.Usub × ac.Wsub => (p.2 : V)) hinj
    · rintro ⟨rfl, rfl⟩
      simp only [Submodule.coe_zero, add_zero]
  rw [hmain, hzero]

/-! ### The four-block descriptions of `K` and `Z` -/

lemma mem_actionK_act_iff (t : (S × N) ⊗[K] V) :
    t ∈ actionK ac.act ↔
      (ac.tensorDecomp t).1.1 ∈ actionK ac.actSU ∧
      (ac.tensorDecomp t).2.2 ∈ actionK ac.actNW := by
  rw [mem_actionK_iff, ac.actionTensor_act_eq]
  have hzero : ∀ (u : ac.Usub) (w : ac.Wsub),
      (u : V) + (w : V) = 0 ↔ u = 0 ∧ w = 0 := by
    intro u w
    constructor
    · intro h
      have h' : ac.eUW (u, w) = ac.eUW (0, 0) := by
        rw [ac.eUW_apply, ac.eUW_apply]
        simpa using h
      have hinj := ac.eUW.injective h'
      constructor
      · apply Subtype.ext
        simpa using congrArg (fun p : ac.Usub × ac.Wsub => (p.1 : V)) hinj
      · apply Subtype.ext
        simpa using congrArg (fun p : ac.Usub × ac.Wsub => (p.2 : V)) hinj
    · rintro ⟨rfl, rfl⟩
      simp only [Submodule.coe_zero, add_zero]
  rw [hzero]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [mem_actionK_iff]
      exact h1
    · rw [mem_actionK_iff]
      exact h2
  · rintro ⟨h1, h2⟩
    constructor
    · rw [mem_actionK_iff] at h1
      exact h1
    · rw [mem_actionK_iff] at h2
      exact h2

/-- The subspace of `(S × N) ⊗ V` corresponding to the four-block kernel
`K(S,U) ⊕ (S ⊗ W) ⊕ (N ⊗ U) ⊕ K(N,W)`. -/
noncomputable def KBlock : Submodule K ((S × N) ⊗[K] V) :=
  (((actionK ac.actSU).prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
    ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod (actionK ac.actNW))).comap
      ac.tensorDecomp.toLinearMap

/-- The subspace of `(S × N) ⊗ V` corresponding to the four-block zero-action
span `Z(S,U) ⊕ (S ⊗ W) ⊕ (N ⊗ U) ⊕ Z(N,W)`. -/
noncomputable def ZBlock : Submodule K ((S × N) ⊗[K] V) :=
  (((actionZ ac.actSU).prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
    ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod (actionZ ac.actNW))).comap
      ac.tensorDecomp.toLinearMap

/-- `K(A,V)` is the direct sum of the four blocks. -/
theorem actionK_act_eq_block : actionK ac.act = ac.KBlock := by
  ext t
  rw [KBlock, Submodule.mem_comap]
  simp only [Submodule.mem_prod, Submodule.mem_top, true_and, and_true]
  exact ac.mem_actionK_act_iff t

/-! ### The zero-action span in four blocks -/

lemma tensorDecomp_symm_mem_Z_SU (s : S) (u : ac.Usub) (h : ac.actSU s u = 0) :
    ac.tensorDecomp.symm (((s ⊗ₜ[K] u, 0), (0, 0))) ∈ actionZ ac.act := by
  rw [ac.tensorDecomp_symm_SU]
  apply tmul_mem_actionZ
  have h' : (ac.actSU s u : V) = 0 := by rw [h]; rfl
  simpa only [actS_apply, actSU_apply] using h'

lemma tensorDecomp_symm_mem_Z_SW (s : S) (w : ac.Wsub) :
    ac.tensorDecomp.symm (((0, s ⊗ₜ[K] w), (0, 0))) ∈ actionZ ac.act := by
  rw [ac.tensorDecomp_symm_SW]
  apply tmul_mem_actionZ
  simpa only [actS_apply] using ac.actS_kills_W s w.2

lemma tensorDecomp_symm_mem_Z_NU (n : N) (u : ac.Usub) :
    ac.tensorDecomp.symm (((0, 0), (n ⊗ₜ[K] u, 0))) ∈ actionZ ac.act := by
  rw [ac.tensorDecomp_symm_NU]
  apply tmul_mem_actionZ
  simpa only [actN_apply] using ac.actN_kills_U n u.2

lemma tensorDecomp_symm_mem_Z_NW (n : N) (w : ac.Wsub) (h : ac.actNW n w = 0) :
    ac.tensorDecomp.symm (((0, 0), (0, n ⊗ₜ[K] w))) ∈ actionZ ac.act := by
  rw [ac.tensorDecomp_symm_NW]
  apply tmul_mem_actionZ
  have h' : (ac.actNW n w : V) = 0 := by rw [h]; rfl
  simpa only [actN_apply, actNW_apply] using h'

lemma tensorDecomp_symm_mem_Z_SU_of_mem (x : S ⊗[K] ac.Usub)
    (hx : x ∈ actionZ ac.actSU) :
    ac.tensorDecomp.symm ((x, 0), (0, 0)) ∈ actionZ ac.act := by
  refine Submodule.span_induction
    (p := fun z _ => ac.tensorDecomp.symm ((z, 0), (0, 0)) ∈ actionZ ac.act)
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨s, u, hzero, rfl⟩
    exact ac.tensorDecomp_symm_mem_Z_SU s u hzero
  · rw [show (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
        ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) = (0 : ac.blockSpace) by
      ext <;> rfl, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy
    rw [show (((x + y, 0), (0, 0)) : ac.blockSpace) =
        ((x, 0), (0, 0)) + ((y, 0), (0, 0)) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x _ ih
    rw [show (((c • x, 0), (0, 0)) : ac.blockSpace) =
        c • (((x, 0), (0, 0)) : ac.blockSpace) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

lemma tensorDecomp_symm_mem_Z_SW_of_mem (x : S ⊗[K] ac.Wsub) :
    ac.tensorDecomp.symm ((0, x), (0, 0)) ∈ actionZ ac.act := by
  induction x using TensorProduct.induction_on with
  | zero =>
      rw [show (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
          ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) = (0 : ac.blockSpace) by
        ext <;> rfl, map_zero]
      exact Submodule.zero_mem _
  | tmul s w => exact ac.tensorDecomp_symm_mem_Z_SW s w
  | add x y hx hy =>
      change ac.tensorDecomp.symm (((0 : S ⊗[K] ac.Usub), x + y),
        ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) ∈ actionZ ac.act
      rw [show (((0 : S ⊗[K] ac.Usub), x + y),
          ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) =
          ((0, x), (0, 0)) + ((0, y), (0, 0)) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
      rw [map_add]
      exact Submodule.add_mem _ hx hy

lemma tensorDecomp_symm_mem_Z_NU_of_mem (x : N ⊗[K] ac.Usub) :
    ac.tensorDecomp.symm ((0, 0), (x, 0)) ∈ actionZ ac.act := by
  induction x using TensorProduct.induction_on with
  | zero =>
      rw [show (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
          ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) = (0 : ac.blockSpace) by
        ext <;> rfl, map_zero]
      exact Submodule.zero_mem _
  | tmul n u => exact ac.tensorDecomp_symm_mem_Z_NU n u
  | add x y hx hy =>
      change ac.tensorDecomp.symm (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
        (x + y, (0 : N ⊗[K] ac.Wsub))) ∈ actionZ ac.act
      rw [show (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
          (x + y, (0 : N ⊗[K] ac.Wsub))) =
          ((0, 0), (x, 0)) + ((0, 0), (y, 0)) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
      rw [map_add]
      exact Submodule.add_mem _ hx hy

lemma tensorDecomp_symm_mem_Z_NW_of_mem (x : N ⊗[K] ac.Wsub)
    (hx : x ∈ actionZ ac.actNW) :
    ac.tensorDecomp.symm ((0, 0), (0, x)) ∈ actionZ ac.act := by
  refine Submodule.span_induction
    (p := fun z _ => ac.tensorDecomp.symm ((0, 0), (0, z)) ∈ actionZ ac.act)
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨n, w, hzero, rfl⟩
    exact ac.tensorDecomp_symm_mem_Z_NW n w hzero
  · rw [show (((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
        ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) = (0 : ac.blockSpace) by
      ext <;> rfl, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy
    rw [show (((0, 0), ((0 : N ⊗[K] ac.Usub), x + y)) : ac.blockSpace) =
        ((0, 0), (0, x)) + ((0, 0), (0, y)) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x _ ih
    rw [show (((0, 0), ((0 : N ⊗[K] ac.Usub), c • x)) : ac.blockSpace) =
        c • (((0, 0), (0, x)) : ac.blockSpace) by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.smul_mk, add_zero, zero_add, smul_zero]]
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

lemma tensorDecomp_symm_mem_Z_of_mem (x1 : S ⊗[K] ac.Usub) (x2 : S ⊗[K] ac.Wsub)
    (x3 : N ⊗[K] ac.Usub) (x4 : N ⊗[K] ac.Wsub)
    (h1 : x1 ∈ actionZ ac.actSU) (h4 : x4 ∈ actionZ ac.actNW) :
    ac.tensorDecomp.symm ((x1, x2), (x3, x4)) ∈ actionZ ac.act := by
  have hsplit : (((x1, x2), (x3, x4)) : ac.blockSpace) =
      ((x1, 0), (0, 0)) + ((0, x2), (0, 0)) + ((0, 0), (x3, 0)) +
        ((0, 0), (0, x4)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, map_add, map_add, map_add]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (ac.tensorDecomp_symm_mem_Z_SU_of_mem x1 h1)
        (ac.tensorDecomp_symm_mem_Z_SW_of_mem x2))
      (ac.tensorDecomp_symm_mem_Z_NU_of_mem x3))
    (ac.tensorDecomp_symm_mem_Z_NW_of_mem x4 h4)

theorem actionZ_act_le_block : actionZ ac.act ≤ ac.ZBlock := by
  rw [actionZ, Submodule.span_le]
  rintro t ⟨a, v, hav, rfl⟩
  rcases a with ⟨s, n⟩
  change ac.tensorDecomp ((s, n) ⊗ₜ[K] v) ∈
    (((actionZ ac.actSU).prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
      ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod (actionZ ac.actNW)))
  rw [ac.tensorDecomp_tmul]
  simp only [Submodule.mem_prod, Submodule.mem_top, true_and, and_true]
  obtain ⟨hSU, hNW⟩ := (ac.act_eq_zero_iff s n v).mp hav
  exact ⟨tmul_mem_actionZ ac.actSU hSU, tmul_mem_actionZ ac.actNW hNW⟩

theorem block_le_actionZ_act : ac.ZBlock ≤ actionZ ac.act := by
  intro t ht
  rw [ZBlock, Submodule.mem_comap] at ht
  simp only [Submodule.mem_prod, Submodule.mem_top, true_and, and_true] at ht
  obtain ⟨h1, h4⟩ := ht
  rw [← ac.tensorDecomp.symm_apply_apply t]
  exact ac.tensorDecomp_symm_mem_Z_of_mem _ _ _ _ h1 h4

/-- `Z(A,V)` is the direct sum of the four blocks. -/
theorem actionZ_act_eq_block : actionZ ac.act = ac.ZBlock :=
  le_antisymm ac.actionZ_act_le_block ac.block_le_actionZ_act

/-! ### The zero action determined criterion and defect additivity -/

/-- Equality of preimages under a linear equivalence is equality of the
submodules. -/
lemma comap_eq_comap_iff_general {M M' : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (e : M ≃ₗ[K] M')
    {P Q : Submodule K M'} :
    P.comap e.toLinearMap = Q.comap e.toLinearMap ↔ P = Q := by
  constructor
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ P.comap e.toLinearMap ↔ x ∈ Q.comap e.toLinearMap := by
      rw [h]
    simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap] using hx
  · intro h
    rw [h]

/-- Equality of the two four-block product submodules reduces to equality of
the two non-trivial factors. -/
lemma prod_top_eq_iff
    (P Q : Submodule K (S ⊗[K] ac.Usub))
    (R T : Submodule K (N ⊗[K] ac.Wsub)) :
    ((P.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
        ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod R)) =
      ((Q.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
        ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod T)) ↔ P = Q ∧ R = T := by
  constructor
  · intro h
    constructor
    · ext x
      have hx : (((x, (0 : S ⊗[K] ac.Wsub)),
          ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) : ac.blockSpace) ∈
          ((P.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
            ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod R)) ↔
          (((x, (0 : S ⊗[K] ac.Wsub)),
            ((0 : N ⊗[K] ac.Usub), (0 : N ⊗[K] ac.Wsub))) : ac.blockSpace) ∈
          ((Q.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
            ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod T)) := by
        rw [h]
      simpa only [Submodule.mem_prod, Submodule.mem_top, and_true, true_and,
        Submodule.zero_mem] using hx
    · ext x
      have hx : ((((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
          ((0 : N ⊗[K] ac.Usub), x)) : ac.blockSpace) ∈
          ((P.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
            ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod R)) ↔
          ((((0 : S ⊗[K] ac.Usub), (0 : S ⊗[K] ac.Wsub)),
            ((0 : N ⊗[K] ac.Usub), x)) : ac.blockSpace) ∈
          ((Q.prod (⊤ : Submodule K (S ⊗[K] ac.Wsub))).prod
            ((⊤ : Submodule K (N ⊗[K] ac.Usub)).prod T)) := by
        rw [h]
      simpa only [Submodule.mem_prod, Submodule.mem_top, and_true, true_and,
        Submodule.zero_mem] using hx
  · rintro ⟨hP, hR⟩
    rw [hP, hR]

/-- The zero action determined property splits over the two Peirce summands
`U = EV` (over `S`) and `W = ker E` (over `N`). -/
theorem isZAD_iff :
    IsZAD ac.act ↔ IsZAD ac.actSU ∧ IsZAD ac.actNW := by
  unfold IsZAD
  rw [ac.actionK_act_eq_block, ac.actionZ_act_eq_block, KBlock, ZBlock]
  rw [comap_eq_comap_iff_general ac.tensorDecomp]
  exact ac.prod_top_eq_iff _ _ _ _

/-- Theorem `thm:nonunital-decomposition` (module-theoretic part): the
decomposition `V = U ⊕ W`, the four-block descriptions of `K` and `Z`, and
the splitting of the zad property. -/
theorem nonunital_decomposition :
    IsCompl ac.Usub ac.Wsub ∧
    actionK ac.act = ac.KBlock ∧
    actionZ ac.act = ac.ZBlock ∧
    (IsZAD ac.act ↔ IsZAD ac.actSU ∧ IsZAD ac.actNW) :=
  ⟨ac.isCompl_UsbWsub, ac.actionK_act_eq_block, ac.actionZ_act_eq_block, ac.isZAD_iff⟩

/-! ### Defect additivity in finite dimension -/

section Defect

variable [FiniteDimensional K S] [FiniteDimensional K N] [FiniteDimensional K V]

/-- Finrank of a product submodule is the sum of the finranks. -/
lemma finrank_submodule_prod_general {M M' : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M] [FiniteDimensional K M']
    (P : Submodule K M) (Q : Submodule K M') :
    Module.finrank K (P.prod Q) = Module.finrank K P + Module.finrank K Q := by
  rw [LinearEquiv.finrank_eq (Submodule.prodEquiv P Q)]
  exact Module.finrank_prod

/-- Finrank of the preimage of a product submodule under a linear
equivalence is the sum of the finranks. -/
lemma finrank_comap_prod2_general {M M1 M2 : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup M1] [Module K M1]
    [AddCommGroup M2] [Module K M2] [FiniteDimensional K M] [FiniteDimensional K M1]
    [FiniteDimensional K M2] (e : M ≃ₗ[K] (M1 × M2))
    (P : Submodule K M1) (Q : Submodule K M2) :
    Module.finrank K ((P.prod Q).comap e.toLinearMap) =
      Module.finrank K P + Module.finrank K Q := by
  have hmap : Submodule.map e.toLinearMap ((P.prod Q).comap e.toLinearMap) = P.prod Q :=
    Submodule.map_comap_eq_of_surjective e.surjective (P.prod Q)
  rw [← LinearEquiv.finrank_map_eq e ((P.prod Q).comap e.toLinearMap), hmap]
  exact finrank_submodule_prod_general P Q

/-- Finrank of the four-block kernel submodule. -/
lemma finrank_KBlock :
    Module.finrank K ac.KBlock =
      Module.finrank K (actionK ac.actSU) +
      Module.finrank K (⊤ : Submodule K (S ⊗[K] ac.Wsub)) +
      Module.finrank K (⊤ : Submodule K (N ⊗[K] ac.Usub)) +
      Module.finrank K (actionK ac.actNW) := by
  rw [KBlock]
  rw [finrank_comap_prod2_general ac.tensorDecomp]
  rw [finrank_submodule_prod_general, finrank_submodule_prod_general]
  ac_rfl

/-- Finrank of the four-block zero-action span. -/
lemma finrank_ZBlock :
    Module.finrank K ac.ZBlock =
      Module.finrank K (actionZ ac.actSU) +
      Module.finrank K (⊤ : Submodule K (S ⊗[K] ac.Wsub)) +
      Module.finrank K (⊤ : Submodule K (N ⊗[K] ac.Usub)) +
      Module.finrank K (actionZ ac.actNW) := by
  rw [ZBlock]
  rw [finrank_comap_prod2_general ac.tensorDecomp]
  rw [finrank_submodule_prod_general, finrank_submodule_prod_general]
  ac_rfl

/-- Elementary natural-number subtraction lemma used for defect additivity. -/
lemma nat_sub_add_add_add (a b c d e₁ e₂ : ℕ) (hba : b ≤ a) (hdc : d ≤ c) :
    (a + e₁ + e₂ + c) - (b + e₁ + e₂ + d) = (a - b) + (c - d) := by
  have hle : b + e₁ + e₂ + d ≤ a + e₁ + e₂ + c := by
    exact add_le_add (add_le_add (add_le_add hba (le_refl e₁)) (le_refl e₂)) hdc
  rw [Nat.sub_eq_iff_eq_add hle]
  have ha : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
  have hc : c = d + (c - d) := (Nat.add_sub_of_le hdc).symm
  conv_lhs => rw [ha, hc]
  ring

/-- The defect splits additively over `U` and `W`:
`δ_A(V) = δ_S(U) + δ_N(W)`. -/
theorem actionDefect_eq :
    actionDefect ac.act = actionDefect ac.actSU + actionDefect ac.actNW := by
  rw [actionDefect, actionDefect, actionDefect,
    ac.actionK_act_eq_block, ac.actionZ_act_eq_block]
  rw [ac.finrank_KBlock, ac.finrank_ZBlock]
  rw [finrank_top, finrank_top]
  exact nat_sub_add_add_add
    (Module.finrank K (actionK ac.actSU)) (Module.finrank K (actionZ ac.actSU))
    (Module.finrank K (actionK ac.actNW)) (Module.finrank K (actionZ ac.actNW))
    (Module.finrank K (S ⊗[K] ac.Wsub)) (Module.finrank K (N ⊗[K] ac.Usub))
    (Submodule.finrank_mono (actionZ_le_actionK ac.actSU))
    (Submodule.finrank_mono (actionZ_le_actionK ac.actNW))

/-- Theorem `thm:nonunital-decomposition` including the defect formula
`δ_A(V) = δ_S(U) + δ_N(W)` in finite dimension. -/
theorem nonunital_decomposition_defect :
    IsCompl ac.Usub ac.Wsub ∧
    actionK ac.act = ac.KBlock ∧
    actionZ ac.act = ac.ZBlock ∧
    (IsZAD ac.act ↔ IsZAD ac.actSU ∧ IsZAD ac.actNW) ∧
    actionDefect ac.act = actionDefect ac.actSU + actionDefect ac.actNW :=
  ⟨ac.isCompl_UsbWsub, ac.actionK_act_eq_block, ac.actionZ_act_eq_block,
    ac.isZAD_iff, ac.actionDefect_eq⟩

end Defect

end DecompAction

end Decomp

/-! ## Invariance of the zad property under isomorphism of modules -/

section IsomorphismInvariance

variable {A V W : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If two bilinear actions are intertwined by a linear equivalence `e`, then
their zero action determined properties agree. -/
lemma isZAD_congr (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (e : V ≃ₗ[K] W) (he : ∀ a v, e (actV a v) = actW a (e v)) :
    IsZAD actV ↔ IsZAD actW := by
  let et : A ⊗[K] V ≃ₗ[K] A ⊗[K] W :=
    TensorProduct.congr (LinearEquiv.refl K A) e
  have het_tmul : ∀ (a : A) (v : V), et (a ⊗ₜ[K] v) = a ⊗ₜ[K] e v := by
    intro a v
    exact TensorProduct.congr_tmul _ _ a v
  have het_symm_tmul : ∀ (a : A) (w : W),
      et.symm (a ⊗ₜ[K] w) = a ⊗ₜ[K] e.symm w := by
    intro a w
    apply et.injective
    rw [et.apply_symm_apply, het_tmul, e.apply_symm_apply]
  have hK : ∀ t : A ⊗[K] V, et t ∈ actionK actW ↔ t ∈ actionK actV := by
    intro t
    have hcomp : actionTensor actW (et t) = e (actionTensor actV t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a v => rw [het_tmul, actionTensor_tmul, actionTensor_tmul, he a v]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [mem_actionK_iff, mem_actionK_iff]
    constructor
    · intro h
      apply e.injective
      rw [map_zero, ← hcomp]
      exact h
    · intro h
      rw [hcomp, h, map_zero]
  have hes : ∀ a w, e.symm (actW a w) = actV a (e.symm w) := by
    intro a w
    apply e.injective
    rw [e.apply_symm_apply, he a (e.symm w), e.apply_symm_apply]
  have hZ_fwd : ∀ t : A ⊗[K] V, t ∈ actionZ actV → et t ∈ actionZ actW := by
    intro t ht
    refine Submodule.span_induction
      (p := fun z _ => et z ∈ actionZ actW) ?_ ?_ ?_ ?_ ht
    · rintro z ⟨a, v, hzero, rfl⟩
      rw [het_tmul]
      apply tmul_mem_actionZ
      rw [← he a v, hzero, map_zero]
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ih
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  have hZ_inv : ∀ u : A ⊗[K] W, u ∈ actionZ actW → et.symm u ∈ actionZ actV := by
    intro u hu
    refine Submodule.span_induction
      (p := fun z _ => et.symm z ∈ actionZ actV) ?_ ?_ ?_ ?_ hu
    · rintro z ⟨a, w, hzero, rfl⟩
      rw [het_symm_tmul]
      apply tmul_mem_actionZ
      rw [← hes a w, hzero, map_zero]
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ih
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  have hZ : ∀ t : A ⊗[K] V, et t ∈ actionZ actW ↔ t ∈ actionZ actV := by
    intro t
    constructor
    · intro h
      have h' := hZ_inv (et t) h
      simpa only [LinearEquiv.symm_apply_apply] using h'
    · exact hZ_fwd t
  constructor
  · intro h
    ext u
    obtain ⟨t, rfl⟩ := et.surjective u
    rw [hK t, hZ t, h]
  · intro h
    ext t
    constructor
    · intro ht
      have h1 : et t ∈ actionK actW := (hK t).mpr ht
      have h2 : et t ∈ actionZ actW := by
        rwa [h] at h1
      exact (hZ t).mp h2
    · intro ht
      have h2 : et t ∈ actionZ actW := (hZ t).mpr ht
      have h1 : et t ∈ actionK actW := by
        rwa [← h] at h2
      exact (hK t).mp h1

end IsomorphismInvariance

/-! ## Regular module of `A = S ⊕ N` and Corollary `cor:nonunital-regular` -/

section RegularModule

variable {S N : Type*} [Ring S] [Algebra K S]
  [AddCommGroup N] [Module K N]

/-! ### A general zero-action lemma -/

section ZeroAction

variable {A V : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

lemma actionK_eq_top_of_action_zero (act : A →ₗ[K] V →ₗ[K] V)
    (h : ∀ a v, act a v = 0) : actionK act = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t
  rw [mem_actionK_iff]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v => simpa using h a v
  | add x y hx hy => rw [map_add, hx, hy, zero_add]

lemma actionZ_eq_top_of_action_zero (act : A →ₗ[K] V →ₗ[K] V)
    (h : ∀ a v, act a v = 0) : actionZ act = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a v => exact tmul_mem_actionZ act (h a v)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- If a bilinear action is identically zero, the module is zero action
determined. -/
lemma isZAD_of_action_zero (act : A →ₗ[K] V →ₗ[K] V)
    (h : ∀ a v, act a v = 0) : IsZAD act := by
  unfold IsZAD
  rw [actionK_eq_top_of_action_zero act h, actionZ_eq_top_of_action_zero act h]

end ZeroAction

/-! ### The regular action on `S × N` -/

/-- The regular action of `A = S × N` on itself, with product
`(s,n) * (s',n') = (s s', 0)`. -/
noncomputable def regularAct : (S × N) →ₗ[K] (S × N) →ₗ[K] (S × N) :=
  LinearMap.mk₂ K (fun a v : S × N => (a.1 * v.1, (0 : N)))
    (by
      intro a₁ a₂ v
      ext
      · change (a₁.1 + a₂.1) * v.1 = a₁.1 * v.1 + a₂.1 * v.1
        exact add_mul a₁.1 a₂.1 v.1
      · simp only [Prod.snd_add, add_zero])
    (by
      intro c a v
      ext
      · change (c • a.1) * v.1 = c • (a.1 * v.1)
        exact Algebra.smul_mul_assoc c a.1 v.1
      · simp only [Prod.smul_mk, Prod.snd_zero, smul_zero])
    (by
      intro a v₁ v₂
      ext
      · change a.1 * (v₁.1 + v₂.1) = a.1 * v₁.1 + a.1 * v₂.1
        exact mul_add a.1 v₁.1 v₂.1
      · simp only [Prod.snd_add, add_zero])
    (by
      intro c a v
      ext
      · change a.1 * (c • v.1) = c • (a.1 * v.1)
        exact Algebra.mul_smul_comm c a.1 v.1
      · simp only [Prod.smul_mk, Prod.snd_zero, smul_zero])

@[simp] lemma regularAct_apply (a v : S × N) :
    regularAct (K := K) a v = (a.1 * v.1, (0 : N)) :=
  rfl

/-- The regular module of `A = S ⊕ N` as a `DecompAction`. -/
noncomputable def regularDecompAction : DecompAction K S N (S × N) where
  act := regularAct
  assoc := by
    intro a b v
    ext
    · change (a.1 * b.1) * v.1 = a.1 * (b.1 * v.1)
      exact mul_assoc a.1 b.1 v.1
    · rfl

lemma regular_E_apply (v : S × N) :
    (regularDecompAction (K := K) (S := S) (N := N)).E v = (v.1, (0 : N)) := by
  change regularAct (1, 0) v = _
  rw [regularAct_apply]
  simp only [one_mul]

lemma regular_mem_U_iff (v : S × N) :
    v ∈ (regularDecompAction (K := K) (S := S) (N := N)).Usub ↔ v.2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    change ((regularDecompAction (K := K) (S := S) (N := N)).E x).2 = 0
    rw [regular_E_apply]
  · intro hv
    refine ⟨v, ?_⟩
    rw [regular_E_apply]
    ext
    · rfl
    · exact hv.symm

lemma regular_mem_W_iff (v : S × N) :
    v ∈ (regularDecompAction (K := K) (S := S) (N := N)).Wsub ↔ v.1 = 0 := by
  constructor
  · intro hv
    have h : (regularDecompAction (K := K) (S := S) (N := N)).E v = 0 := hv
    rw [regular_E_apply] at h
    exact congrArg (fun p : S × N => p.1) h
  · intro hv
    change (regularDecompAction (K := K) (S := S) (N := N)).E v = 0
    rw [regular_E_apply]
    ext
    · exact hv
    · rfl

/-- The isomorphism between the left regular `S`-module and
`U = E(S × N)`. -/
noncomputable def regUEquiv : S ≃ₗ[K] (regularDecompAction (K := K) (S := S) (N := N)).Usub where
  toFun s := ⟨(s, (0 : N)), (regular_mem_U_iff _).mpr rfl⟩
  invFun u := (u : S × N).1
  map_add' s t := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    change ((s + t, (0 : N)) : S × N) =
      ((s, (0 : N)) : S × N) + ((t, (0 : N)) : S × N)
    ext
    · rfl
    · simp only [Prod.snd_add, Prod.snd_zero, zero_add]
  map_smul' c s := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    change ((c • s, (0 : N)) : S × N) = c • ((s, (0 : N)) : S × N)
    ext
    · rfl
    · simp only [Prod.smul_mk, Prod.snd_zero, smul_zero]
  left_inv s := rfl
  right_inv u := by
    apply Subtype.ext
    ext
    · rfl
    · have hu2 : (u : S × N).2 = 0 := (regular_mem_U_iff _).mp u.2
      exact hu2.symm

lemma regUEquiv_actSU (s t : S) :
    (regularDecompAction (K := K) (S := S) (N := N)).actSU s
      ((regUEquiv (K := K) (S := S) (N := N)) t) =
      (regUEquiv (K := K) (S := S) (N := N)) (s * t) := by
  apply Subtype.ext
  change regularAct (s, 0) ((t, 0) : S × N) = (s * t, 0)
  rw [regularAct_apply]

lemma regular_actNW_eq_zero (n : N) (w : (regularDecompAction (K := K) (S := S) (N := N)).Wsub) :
    (regularDecompAction (K := K) (S := S) (N := N)).actNW n w = 0 := by
  apply Subtype.ext
  change regularAct (0, n) (w : S × N) = (0 : S × N)
  rw [regularAct_apply]
  ext
  · exact MulZeroClass.zero_mul ((w : S × N).1)
  · rfl

/-- The restricted `S`-action on `U` is isomorphic to the left regular
`S`-module. -/
lemma isZAD_regular_U_iff :
    IsZAD (regularDecompAction (K := K) (S := S) (N := N)).actSU ↔ IsZAD (LinearMap.mul K S) := by
  exact (isZAD_congr (LinearMap.mul K S) (regularDecompAction (K := K) (S := S) (N := N)).actSU
    (regUEquiv (K := K) (S := S) (N := N)) (fun s t => (regUEquiv_actSU s t).symm)).symm

/-- The regular `S`-module is zero action determined iff `S` is zero product
determined (translation of Hu--Xiao Lemma 3.1 into the Foundation predicate). -/
lemma isZAD_mul_iff_isZPDAlgebra :
    IsZAD (LinearMap.mul K S) ↔ IsZPDAlgebra (K := K) (A := S) := by
  unfold IsZAD IsZPDAlgebra
  exact (isZPD_iff_ker_eq (LinearMap.mul K S)).symm

/-- Corollary `cor:nonunital-regular`: the regular module of `S ⊕ N` is zero
action determined iff `S` is zero product determined. -/
theorem nonunital_regular_zad_iff :
    IsZAD (regularDecompAction (K := K) (S := S) (N := N)).act ↔ IsZPDAlgebra (K := K) (A := S) := by
  rw [(regularDecompAction (K := K) (S := S) (N := N)).isZAD_iff]
  constructor
  · rintro ⟨hSU, _⟩
    exact isZAD_mul_iff_isZPDAlgebra.mp (isZAD_regular_U_iff.mp hSU)
  · intro h
    refine ⟨isZAD_regular_U_iff.mpr (isZAD_mul_iff_isZPDAlgebra.mpr h), ?_⟩
    exact isZAD_of_action_zero _ regular_actNW_eq_zero

end RegularModule

end Zpd
