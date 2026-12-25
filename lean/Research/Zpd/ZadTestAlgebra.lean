import Research.Zpd.ZadTruncated
import Research.Zpd.ZadNonunital
import Research.Zpd.ZadConcrete
import Mathlib.Algebra.Algebra.Unitization

open Research.Zpd

/-!
# The test algebra `A₇ = K[t]/(t^5) ⊕ N₂`

This file formalizes Corollary `cor:test-algebra` of
`papers/zpd-zad-modules.tex`.

The algebra `A₇ = K[t]/(t^5) ⊕ N₂` is modelled as `TruncAlg K 5 × (Fin 2 → K)`
with modules in the `DecompAction` sense of `ZadNonunital.lean`; for the
unitization clause the zero algebra `N₂` is packaged as `N2 K` with zero
multiplication and `A7 K = TruncAlg K 5 × N2 K`.

* clause (i): an explicit two-dimensional failing `A₇`-module `J₂` of defect `1`
  exists (with `N₂` acting by zero), while every `A₇`-module of dimension `< 2`
  is zero action determined;
* clause (ii): the five-dimensional module `W₅` with `S = K[t]/(t^5)` acting by
  zero is zero action determined;
* clause (iii): the regular `A₇`-module has dimension `7` and defect `10`;
* clause (iv): the unitization of `A₇` is isomorphic to `S × (K ⊕ N₂)`.
-/

open scoped TensorProduct
open LinearMap
open Zpd.ZadTruncated

namespace Zpd
namespace ZadTestAlgebra

variable {K : Type*} [Field K]

/-! ## Defect invariance under an intertwining linear equivalence -/

section DefectCongr

/-- If two bilinear actions are intertwined by a linear equivalence `e`, then
their defects agree.  This is the numerical refinement of `Zpd.isZAD_congr`. -/
lemma actionDefect_congr {A V W : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K (A ⊗[K] V)] [FiniteDimensional K (A ⊗[K] W)]
    (actV : A →ₗ[K] V →ₗ[K] V) (actW : A →ₗ[K] W →ₗ[K] W)
    (e : V ≃ₗ[K] W) (he : ∀ a v, e (actV a v) = actW a (e v)) :
    Zpd.actionDefect actV = Zpd.actionDefect actW := by
  -- The induced linear equivalence on the tensor products.
  let et : A ⊗[K] V ≃ₗ[K] A ⊗[K] W :=
    TensorProduct.congr (LinearEquiv.refl K A) e
  have het_tmul : ∀ (a : A) (v : V), et (a ⊗ₜ[K] v) = a ⊗ₜ[K] e v := by
    intro a v
    exact TensorProduct.congr_tmul _ _ a v
  have hcomp : ∀ t : A ⊗[K] V, actionTensor actW (et t) = e (actionTensor actV t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v => rw [het_tmul, actionTensor_tmul, actionTensor_tmul, he a v]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- Membership in the kernels is preserved by `et`.
  have hK : ∀ t : A ⊗[K] V, et t ∈ actionK actW ↔ t ∈ actionK actV := by
    intro t
    rw [mem_actionK_iff, mem_actionK_iff]
    constructor
    · intro h
      apply e.injective
      rw [map_zero, ← hcomp]
      exact h
    · intro h
      rw [hcomp, h, map_zero]
  -- Symmetrically for the inverse.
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
      have hsym_tmul : et.symm (a ⊗ₜ[K] w) = a ⊗ₜ[K] e.symm w := by
        apply et.injective
        rw [et.apply_symm_apply, het_tmul, e.apply_symm_apply]
      rw [hsym_tmul]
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
  -- The two `K`-submodules `actionK` (resp. `actionZ`) have equal dimension.
  have hmapK : (actionK actV).map et.toLinearMap = actionK actW := by
    apply Submodule.ext
    intro u
    constructor
    · intro hu
      rw [Submodule.mem_map] at hu
      rcases hu with ⟨t, ht, rfl⟩
      exact (hK t).mpr ht
    · intro hu
      rw [Submodule.mem_map]
      refine ⟨et.symm u, ?_, et.apply_symm_apply u⟩
      exact (hK (et.symm u)).mp (by simpa only [LinearEquiv.apply_symm_apply] using hu)
  have hmapZ : (actionZ actV).map et.toLinearMap = actionZ actW := by
    apply Submodule.ext
    intro u
    constructor
    · intro hu
      rw [Submodule.mem_map] at hu
      rcases hu with ⟨t, ht, rfl⟩
      exact (hZ t).mpr ht
    · intro hu
      rw [Submodule.mem_map]
      refine ⟨et.symm u, ?_, et.apply_symm_apply u⟩
      exact (hZ (et.symm u)).mp (by simpa only [LinearEquiv.apply_symm_apply] using hu)
  have hfinK : Module.finrank K (actionK actV) = Module.finrank K (actionK actW) := by
    calc Module.finrank K (actionK actV)
        = Module.finrank K ((actionK actV).map et.toLinearMap) :=
          (LinearEquiv.finrank_map_eq et (actionK actV)).symm
      _ = Module.finrank K (actionK actW) := by rw [hmapK]
  have hfinZ : Module.finrank K (actionZ actV) = Module.finrank K (actionZ actW) := by
    calc Module.finrank K (actionZ actV)
        = Module.finrank K ((actionZ actV).map et.toLinearMap) :=
          (LinearEquiv.finrank_map_eq et (actionZ actV)).symm
      _ = Module.finrank K (actionZ actW) := by rw [hmapZ]
  unfold actionDefect
  rw [hfinK, hfinZ]

end DefectCongr

/-! ## Small-dimensional modules are zero action determined -/

section SmallDim

/-- A tensor product with a subsingleton right factor is a subsingleton. -/
lemma subsingleton_tensor_of_subsingleton_right {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [Subsingleton V] :
    Subsingleton (A ⊗[K] V) := by
  constructor
  intro x y
  have hzero : ∀ z : A ⊗[K] V, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hzero x, hzero y]

/-- Every bilinear action on a subsingleton space is zero action determined. -/
lemma isZAD_of_subsingleton {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [Subsingleton V] (act : A →ₗ[K] V →ₗ[K] V) :
    IsZAD act := by
  have hsub : Subsingleton (A ⊗[K] V) := subsingleton_tensor_of_subsingleton_right
  have hK : actionK act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    rw [mem_actionK_iff]
    exact Subsingleton.elim _ _
  have hZ : actionZ act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    have ht : t = 0 := Subsingleton.elim t 0
    rw [ht]
    exact Submodule.zero_mem _
  unfold IsZAD
  rw [hK, hZ]

/-- The defect of a bilinear action on a subsingleton space vanishes. -/
lemma actionDefect_eq_zero_of_subsingleton {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [Subsingleton V] (act : A →ₗ[K] V →ₗ[K] V)
    [FiniteDimensional K (A ⊗[K] V)] :
    Zpd.actionDefect act = 0 := by
  have hK : actionK act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    rw [mem_actionK_iff]
    exact Subsingleton.elim _ _
  have hZ : actionZ act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    have ht : t = 0 := Subsingleton.elim t 0
    rw [ht]
    exact Submodule.zero_mem _
  unfold actionDefect
  rw [hK, hZ, Nat.sub_self]

/-- A module with `finrank = 0` is a subsingleton. -/
lemma subsingleton_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : Module.finrank K V = 0) : Subsingleton V := by
  constructor
  intro x y
  let b : Module.Basis (Fin 0) K V := (Module.finBasis K V).reindex (finCongr h)
  have hx : x = 0 := by
    have hz := b.sum_repr x
    simpa using hz.symm
  have hy : y = 0 := by
    have hz := b.sum_repr y
    simpa using hz.symm
  rw [hx, hy]

/-- Every finite-dimensional module of dimension at most one over any bilinear
action is zero action determined. -/
lemma isZAD_of_finrank_le_one {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (act : A →ₗ[K] V →ₗ[K] V) (hV : Module.finrank K V ≤ 1) :
    IsZAD act := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV with h0 | h1
  · have : Subsingleton V := subsingleton_of_finrank_eq_zero h0
    exact isZAD_of_subsingleton act
  · -- One-dimensional case: every element of `A ⊗ V` is a pure tensor `a ⊗ b₀`.
    let β : Module.Basis (Fin (Module.finrank K V)) K V := Module.finBasis K V
    let b : Module.Basis (Fin 1) K V := β.reindex (finCongr h1)
    let b0 : V := b 0
    have hb0 : b0 ≠ 0 := fun h => b.ne_zero 0 h
    have hspan : ∀ w : V, ∃ c : K, c • b0 = w :=
      (finrank_eq_one_iff_of_ne_zero' b0 hb0).mp h1
    have hpure : ∀ t : A ⊗[K] V, ∃ a : A, t = a ⊗ₜ[K] b0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a v =>
        rcases hspan v with ⟨c, hc⟩
        refine ⟨c • a, ?_⟩
        rw [← hc]
        exact (TensorProduct.smul_tmul c a b0).symm
      | add x y hx hy =>
        rcases hx with ⟨a1, h1⟩
        rcases hy with ⟨a2, h2⟩
        refine ⟨a1 + a2, ?_⟩
        rw [h1, h2, TensorProduct.add_tmul]
    apply le_antisymm _ (actionZ_le_actionK act)
    intro t ht
    rcases hpure t with ⟨a, ha⟩
    rw [ha] at ht ⊢
    rw [mem_actionK_iff, actionTensor_tmul] at ht
    exact tmul_mem_actionZ act ht

/-- If every action vanishes, the defect vanishes. -/
lemma actionDefect_eq_zero_of_action_zero {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K (A ⊗[K] V)]
    (act : A →ₗ[K] V →ₗ[K] V) (h : ∀ a v, act a v = 0) :
    Zpd.actionDefect act = 0 := by
  have hK : actionK act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    rw [mem_actionK_iff]
    have hzero : ∀ z : A ⊗[K] V, actionTensor act z = 0 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a v => rw [actionTensor_tmul]; exact h a v
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    exact hzero t
  have hZ : actionZ act = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v => exact tmul_mem_actionZ act (h a v)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  unfold actionDefect
  rw [hK, hZ, Nat.sub_self]

/-- The integer-valued `Zad.zadDefect` is the cast of `Zpd.actionDefect`. -/
lemma zadDefect_eq_natCast_actionDefect {A V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K A] [FiniteDimensional K V]
    (act : A →ₗ[K] V →ₗ[K] V) :
    Zad.zadDefect act = (Zpd.actionDefect act : ℤ) := by
  unfold Zad.zadDefect Zpd.actionDefect
  have h1 : Module.finrank K (Zad.zadK act) = Module.finrank K (Zpd.actionK act) := rfl
  have h2 : Module.finrank K (Zad.zadZ act) = Module.finrank K (Zpd.actionZ act) := rfl
  rw [h1, h2]
  have hle : Module.finrank K (Zpd.actionZ act) ≤ Module.finrank K (Zpd.actionK act) :=
    Submodule.finrank_mono (actionZ_le_actionK act)
  exact (Nat.cast_sub hle).symm

end SmallDim

/-! ## Multiplicativity of `truncAction` -/

section TruncActionMul

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The ring homomorphism `K[X] →+* End_K(V)` evaluating `X` at `T`. -/
noncomputable def polyEvalHom (T : V →ₗ[K] V) : Polynomial K →+* Module.End K V where
  toFun := fun p => Polynomial.eval₂ (algebraMap K (Module.End K V)) T p
  map_one' := Polynomial.eval₂_one (algebraMap K (Module.End K V)) T
  map_zero' := Polynomial.eval₂_zero (algebraMap K (Module.End K V)) T
  map_add' := fun _ _ => Polynomial.eval₂_add (algebraMap K (Module.End K V)) T
  map_mul' := fun _ q =>
    Polynomial.eval₂_mul_noncomm (algebraMap K (Module.End K V)) T
      (fun k => Algebra.commutes (q.coeff k) T)

lemma polyEvalHom_X (T : V →ₗ[K] V) :
    polyEvalHom (K := K) T Polynomial.X = T :=
  Polynomial.eval₂_X (algebraMap K (Module.End K V)) T

lemma polyEvalHom_C (T : V →ₗ[K] V) (c : K) :
    polyEvalHom (K := K) T (Polynomial.C c) = algebraMap K (Module.End K V) c :=
  Polynomial.eval₂_C (algebraMap K (Module.End K V)) T

/-- The ring homomorphism `K[t]/(t^m) →+* End_K(V)` sending `t` to `T` when `T^m = 0`. -/
noncomputable def truncMulHom (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) :
    TruncAlg K m →+* Module.End K V :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial K) ^ m}) (polyEvalHom T)
    (fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      rcases hg with ⟨y, rfl⟩
      rw [map_mul, map_pow, polyEvalHom_X, hT, zero_mul])

lemma truncMulHom_mk (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) (g : Polynomial K) :
    truncMulHom m T hT (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ m) g) =
      polyEvalHom T g :=
  Ideal.Quotient.lift_mk _ _ _

lemma truncMulHom_root (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) :
    truncMulHom m T hT (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m)) = T := by
  change truncMulHom m T hT
    (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ m) Polynomial.X) = T
  rw [truncMulHom_mk]
  exact polyEvalHom_X T

lemma truncMulHom_basis (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) (i : Fin m) :
    truncMulHom m T hT (truncBasis (K := K) m i) = T ^ (i : ℕ) := by
  rw [truncBasis_apply, map_pow, truncMulHom_root m T hT]

lemma truncMulHom_algebraMap (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) (c : K) :
    truncMulHom m T hT (algebraMap K (TruncAlg K m) c) =
      algebraMap K (Module.End K V) c := by
  have h : algebraMap K (TruncAlg K m) c =
      AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ m) (Polynomial.C c) := rfl
  rw [h, truncMulHom_mk]
  exact polyEvalHom_C T c

lemma truncMulHom_smul (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) (c : K) (x : TruncAlg K m) :
    truncMulHom m T hT (c • x) = c • truncMulHom m T hT x := by
  rw [Algebra.smul_def c x, map_mul, truncMulHom_algebraMap,
    Algebra.smul_def c (truncMulHom m T hT x)]

/-- `truncMulHom` packaged as a `K`-linear map. -/
noncomputable def truncMulLin (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) :
    TruncAlg K m →ₗ[K] Module.End K V where
  toFun := truncMulHom m T hT
  map_add' := map_add (truncMulHom m T hT)
  map_smul' := truncMulHom_smul m T hT

/-- `truncAction m T` is the linear map underlying the ring homomorphism
`truncMulHom m T hT`. -/
lemma truncMulLin_eq_truncAction (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) :
    truncMulLin (K := K) m T hT = truncAction (K := K) m T := by
  apply (truncBasis (K := K) m).ext
  intro i
  apply LinearMap.ext
  intro v
  have hL : truncMulLin (K := K) m T hT (truncBasis (K := K) m i) = T ^ (i : ℕ) :=
    truncMulHom_basis m T hT i
  rw [hL, truncAction_basis]

/-- `truncAction m T` is multiplicative in the algebra variable when `T^m = 0`. -/
theorem truncAction_mul (m : ℕ) (T : V →ₗ[K] V) (hT : T ^ m = 0) (a b : TruncAlg K m) :
    truncAction (K := K) m T (a * b) =
      (truncAction (K := K) m T a).comp (truncAction (K := K) m T b) := by
  have hfun : ∀ x : TruncAlg K m,
      truncAction (K := K) m T x = truncMulHom m T hT x := by
    intro x
    rw [← truncMulLin_eq_truncAction (K := K) m T hT]
    rfl
  rw [hfun, hfun, hfun, map_mul]
  rfl

/-- `t` acts by the identity on a cyclic block of a truncated algebra. -/
lemma truncAction_one (m : ℕ) (hm : 1 ≤ m) (T : V →ₗ[K] V) :
    truncAction (K := K) m T (1 : TruncAlg K m) = LinearMap.id := by
  have h0 : (1 : TruncAlg K m) = truncBasis (K := K) m ⟨0, hm⟩ := by
    rw [truncBasis_apply, pow_zero]
  rw [h0]
  apply LinearMap.ext
  intro v
  rw [truncAction_basis]
  have hval : ((⟨0, hm⟩ : Fin m) : ℕ) = 0 := rfl
  rw [hval, pow_zero]
  rfl

end TruncActionMul

/-! ## Clause (i): the two-dimensional failing `A₇`-module `J₂` -/

section ClauseOne

/-- The action of `A₇ = K[t]/(t^5) ⊕ N₂` on `J₂ = K²`: the algebra `S = K[t]/(t^5)`
acts through the Jordan block `t ↦ jordanShift 2` and `N₂` acts by zero. -/
noncomputable def j2Act (K : Type*) [Field K] :
    (TruncAlg K 5 × (Fin 2 → K)) →ₗ[K] JMod K 2 →ₗ[K] JMod K 2 :=
  (truncActionJ (K := K) 5 2).comp (LinearMap.fst K (TruncAlg K 5) (Fin 2 → K))

@[simp] lemma j2Act_apply (a : TruncAlg K 5 × (Fin 2 → K)) (v : JMod K 2) :
    j2Act K a v = truncActionJ (K := K) 5 2 a.1 v := rfl

/-- `J₂` as an `A₇`-module in the sense of `DecompAction`. -/
noncomputable def j2Decomp : DecompAction K (TruncAlg K 5) (Fin 2 → K) (JMod K 2) where
  act := j2Act K
  assoc := by
    intro a b v
    change truncAction (K := K) 5 (jordanShift 2) (a.1 * b.1) v =
      truncAction (K := K) 5 (jordanShift 2) a.1
        (truncAction (K := K) 5 (jordanShift 2) b.1 v)
    have hT5 : jordanShift (K := K) 2 ^ 5 = 0 := by
      calc jordanShift (K := K) 2 ^ 5
          = jordanShift (K := K) 2 ^ 2 * jordanShift (K := K) 2 ^ 3 := by
            rw [← pow_add]
        _ = 0 := by
            rw [jordanShift_pow_k_eq_zero 2, zero_mul]
    have hmul : truncAction (K := K) 5 (jordanShift 2) (a.1 * b.1) =
        (truncAction (K := K) 5 (jordanShift 2) a.1).comp
          (truncAction (K := K) 5 (jordanShift 2) b.1) :=
      truncAction_mul (K := K) (V := JMod K 2) 5 (jordanShift 2) hT5 a.1 b.1
    rw [hmul]
    rfl

/-- The idempotent `E = act (1,0)` acts as the identity on `J₂`. -/
lemma j2Decomp_E_eq_id : (j2Decomp (K := K)).E = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change truncAction (K := K) 5 (jordanShift 2) (1 : TruncAlg K 5) v = v
  have h : truncAction (K := K) 5 (jordanShift 2) (1 : TruncAlg K 5) =
      LinearMap.id :=
    truncAction_one (K := K) (V := JMod K 2) 5 (by norm_num) (jordanShift 2)
  rw [h]
  rfl

/-- The `N₂`-part of the action on `J₂` is zero. -/
lemma j2Decomp_actN_eq_zero (n : Fin 2 → K) :
    (j2Decomp (K := K)).actN n = 0 := by
  apply LinearMap.ext
  intro v
  change truncActionJ (K := K) 5 2 (0 : TruncAlg K 5) v = 0
  rw [map_zero]
  rfl

/-- `U = EJ₂` is all of `J₂`. -/
lemma j2Decomp_Usub_eq_top : (j2Decomp (K := K)).Usub = ⊤ := by
  rw [DecompAction.Usub, j2Decomp_E_eq_id, LinearMap.range_id]

/-- `W = ker E` is trivial for `J₂`. -/
lemma j2Decomp_Wsub_subsingleton : Subsingleton (j2Decomp (K := K)).Wsub := by
  constructor
  intro u v
  apply Subtype.ext
  have hu : (u : JMod K 2) = 0 := by
    have h : (j2Decomp (K := K)).E (u : JMod K 2) = 0 := u.2
    rw [j2Decomp_E_eq_id] at h
    simpa only [LinearMap.id_apply] using h
  have hv : (v : JMod K 2) = 0 := by
    have h : (j2Decomp (K := K)).E (v : JMod K 2) = 0 := v.2
    rw [j2Decomp_E_eq_id] at h
    simpa only [LinearMap.id_apply] using h
  rw [hu, hv]

/-- The identification of `J₂` with `U = EJ₂`. -/
noncomputable def j2UEquiv : JMod K 2 ≃ₗ[K] (j2Decomp (K := K)).Usub where
  toFun v := ⟨v, by rw [j2Decomp_Usub_eq_top]; exact Submodule.mem_top⟩
  invFun u := (u : JMod K 2)
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  left_inv := by intro v; rfl
  right_inv := by intro u; rfl

/-- `j2UEquiv` intertwines the `S`-action on `J₂` with `actSU`. -/
lemma j2UEquiv_act (a : TruncAlg K 5) (v : JMod K 2) :
    j2UEquiv (K := K) (truncActionJ (K := K) 5 2 a v) =
      (j2Decomp (K := K)).actSU a (j2UEquiv (K := K) v) := by
  apply Subtype.ext
  rfl

/-- `δ(A₅, J₂) = 1`: the action `truncActionJ 5 2` has defect `1`. -/
lemma actionDefect_truncActionJ_five_two :
    Zpd.actionDefect (truncActionJ (K := K) 5 2) = 1 := by
  have hd := ZadTruncated.defect_J (K := K) 5 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zadDefect_eq_natCast_actionDefect (truncActionJ (K := K) 5 2)
  rw [h2] at hd
  have hc : Nat.choose 2 2 = 1 := Nat.choose_self 2
  rw [hc, Nat.cast_one] at hd
  exact_mod_cast hd

/-- The defect of the two-dimensional `A₇`-module `J₂` is `1`. -/
lemma j2Decomp_defect_eq : Zpd.actionDefect (j2Decomp (K := K)).act = 1 := by
  rw [(j2Decomp (K := K)).actionDefect_eq]
  have hU : Zpd.actionDefect (j2Decomp (K := K)).actSU =
      Zpd.actionDefect (truncActionJ (K := K) 5 2) :=
    (actionDefect_congr (truncActionJ (K := K) 5 2) (j2Decomp (K := K)).actSU
      (j2UEquiv (K := K)) (j2UEquiv_act)).symm
  have hW : Zpd.actionDefect (j2Decomp (K := K)).actNW = 0 := by
    have := j2Decomp_Wsub_subsingleton (K := K)
    exact actionDefect_eq_zero_of_subsingleton _
  rw [hU, hW, add_zero]
  exact actionDefect_truncActionJ_five_two

/-- The two-dimensional `A₇`-module `J₂` is not zero action determined. -/
lemma j2Decomp_not_isZAD : ¬ IsZAD (j2Decomp (K := K)).act := by
  intro h
  have hzero : Zpd.actionDefect (j2Decomp (K := K)).act = 0 := by
    unfold Zpd.actionDefect
    rw [h]
    exact Nat.sub_self _
  rw [j2Decomp_defect_eq] at hzero
  exact Nat.one_ne_zero hzero

/-- Every one-dimensional `A₇`-module (in the `DecompAction` sense) is zero
action determined. -/
theorem isZAD_of_finrank_one_decompAction {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ac : DecompAction K (TruncAlg K 5) (Fin 2 → K) V)
    (hV : Module.finrank K V = 1) : IsZAD ac.act :=
  isZAD_of_finrank_le_one ac.act (le_of_eq hV)

/-- Clause (i) of `cor:test-algebra`: there is a two-dimensional failing
`A₇`-module `J₂` of defect `1` with `N₂` acting by zero, and every
`A₇`-module of dimension `< 2` is zero action determined. -/
theorem cor_test_algebra_part_i :
    Module.finrank K (JMod K 2) = 2 ∧
    Zpd.actionDefect (j2Decomp (K := K)).act = 1 ∧
    ¬ IsZAD (j2Decomp (K := K)).act ∧
    (∀ n : Fin 2 → K, (j2Decomp (K := K)).actN n = 0) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V < 2 →
      ∀ ac : DecompAction K (TruncAlg K 5) (Fin 2 → K) V, IsZAD ac.act) :=
  ⟨ZadTruncated.finrank_JMod 2, j2Decomp_defect_eq, j2Decomp_not_isZAD,
    j2Decomp_actN_eq_zero,
    fun hV ac => isZAD_of_finrank_le_one ac.act (Nat.lt_succ_iff.mp hV)⟩

end ClauseOne

/-! ## Clause (ii): `W₅` with `S` acting by zero is zero action determined -/

section ClauseTwo

/-- The action of `A₇` on `W₅`: the algebra `S = K[t]/(t^5)` acts by zero and
`N₂` acts through the table of `W₅`. -/
noncomputable def w5Act :
    (TruncAlg K 5 × (Fin 2 → K)) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  ((ZadConcrete.N2.modW5 K).actBilin).comp
    (LinearMap.snd K (TruncAlg K 5) (Fin 2 → K))

/-- The action `a · v` induced by the `W₅` table vanishes in the coordinates
`0, 1, 4` of the output. -/
lemma modW5_actVec_coord_zero (b : Fin 2 → K) (v : Fin 5 → K) (j : Fin 5)
    (hj : j = 0 ∨ j = 1 ∨ j = 4) :
    (ZadConcrete.N2.modW5 K).actVec b v j = 0 := by
  fin_cases j <;>
    simp_all [ZadConcrete.ModTable.actVec_apply, ZadConcrete.N2.modW5,
      ZadConcrete.N2.actW5]

/-- The `W₅` table vanishes on the input coordinates `2, 3`. -/
lemma modW5_actW5_eq_zero_of_mem (i : Fin 2) (j l : Fin 5) (hj : j = 2 ∨ j = 3) :
    (ZadConcrete.N2.modW5 K).act i j l = 0 := by
  rcases hj with rfl | rfl <;> fin_cases i <;> fin_cases l <;>
    simp_all [ZadConcrete.N2.modW5, ZadConcrete.N2.actW5]

/-- The `W₅` action is square zero: `a · (b · v) = 0`. -/
lemma modW5_actVec_actVec (a b : Fin 2 → K) (v : Fin 5 → K) :
    (ZadConcrete.N2.modW5 K).actVec a ((ZadConcrete.N2.modW5 K).actVec b v) = 0 := by
  funext l
  rw [ZadConcrete.ModTable.actVec_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0 ∨ j = 1 ∨ j = 4
  · rw [modW5_actVec_coord_zero b v j hj, mul_zero, zero_mul]
  · have hj23 : j = 2 ∨ j = 3 := by
      fin_cases j <;> simp_all
    rw [modW5_actW5_eq_zero_of_mem i j l hj23, mul_zero]

/-- The `A₇`-module `W₅`: `S` acts by zero, `N₂` through `modW5`. -/
noncomputable def w5Decomp :
    DecompAction K (TruncAlg K 5) (Fin 2 → K) (Fin 5 → K) where
  act := w5Act
  assoc := by
    intro a b v
    change (ZadConcrete.N2.modW5 K).actVec (0 : Fin 2 → K) v =
      (ZadConcrete.N2.modW5 K).actVec a.2 ((ZadConcrete.N2.modW5 K).actVec b.2 v)
    rw [modW5_actVec_actVec a.2 b.2 v]
    have hzero : (ZadConcrete.N2.modW5 K).actVec (0 : Fin 2 → K) v = 0 := by
      funext l
      simp [ZadConcrete.ModTable.actVec_apply]
    rw [hzero]

/-- The idempotent `E` acts by zero on `W₅`. -/
lemma w5Decomp_E_eq_zero : (w5Decomp (K := K)).E = 0 := by
  apply LinearMap.ext
  intro v
  change (ZadConcrete.N2.modW5 K).actVec (0 : Fin 2 → K) v = 0
  funext l
  simp [ZadConcrete.ModTable.actVec_apply]

/-- The `S`-part of the action on `W₅` is zero. -/
lemma w5Decomp_actS_eq_zero (s : TruncAlg K 5) :
    (w5Decomp (K := K)).actS s = 0 := by
  apply LinearMap.ext
  intro v
  change (ZadConcrete.N2.modW5 K).actBilin (0 : Fin 2 → K) v = 0
  rw [map_zero]
  rfl

/-- `U = EW₅` is trivial. -/
lemma w5Decomp_Usub_subsingleton : Subsingleton (w5Decomp (K := K)).Usub := by
  constructor
  intro u v
  apply Subtype.ext
  have hu : (u : Fin 5 → K) = 0 := by
    have h : (u : Fin 5 → K) ∈ LinearMap.range (w5Decomp (K := K)).E := u.2
    rw [w5Decomp_E_eq_zero] at h
    simp only [LinearMap.mem_range, LinearMap.zero_apply] at h
    obtain ⟨x, hx⟩ := h
    exact hx.symm
  have hv : (v : Fin 5 → K) = 0 := by
    have h : (v : Fin 5 → K) ∈ LinearMap.range (w5Decomp (K := K)).E := v.2
    rw [w5Decomp_E_eq_zero] at h
    simp only [LinearMap.mem_range, LinearMap.zero_apply] at h
    obtain ⟨x, hx⟩ := h
    exact hx.symm
  rw [hu, hv]

/-- The identification of `W₅` with `W = ker E`. -/
noncomputable def w5WEquiv : (Fin 5 → K) ≃ₗ[K] (w5Decomp (K := K)).Wsub where
  toFun v := ⟨v, by
    show (w5Decomp (K := K)).E v = 0
    rw [w5Decomp_E_eq_zero]
    rfl⟩
  invFun w := (w : Fin 5 → K)
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  left_inv := by intro v; rfl
  right_inv := by intro w; rfl

/-- `w5WEquiv` intertwines the `N₂`-action on `W₅` with `actNW`. -/
lemma w5WEquiv_act (n : Fin 2 → K) (v : Fin 5 → K) :
    w5WEquiv (K := K) ((ZadConcrete.N2.modW5 K).actBilin n v) =
      (w5Decomp (K := K)).actNW n (w5WEquiv (K := K) v) := by
  apply Subtype.ext
  rfl

/-- Clause (ii) of `cor:test-algebra`: `W₅` with `S` acting by zero is zero
action determined. -/
theorem w5Decomp_isZAD : IsZAD (w5Decomp (K := K)).act := by
  rw [(w5Decomp (K := K)).isZAD_iff]
  constructor
  · have : Subsingleton (w5Decomp (K := K)).Usub := w5Decomp_Usub_subsingleton (K := K)
    exact isZAD_of_subsingleton _
  · have h1 : IsZAD (ZadConcrete.N2.modW5 K).actBilin :=
      show (ZadConcrete.N2.modW5 K).IsZad from ZadConcrete.N2.isZad_W5 (K := K)
    exact (isZAD_congr (ZadConcrete.N2.modW5 K).actBilin (w5Decomp (K := K)).actNW
      (w5WEquiv (K := K)) (w5WEquiv_act (K := K))).mp h1

/-- Clause (ii) of `cor:test-algebra`, packaged with the dimension of `W₅`
and the fact that the `S`-action is zero. -/
theorem cor_test_algebra_part_ii :
    Module.finrank K (Fin 5 → K) = 5 ∧
      (∀ s : TruncAlg K 5, (w5Decomp (K := K)).actS s = 0) ∧
      IsZAD (w5Decomp (K := K)).act := by
  refine ⟨?_, w5Decomp_actS_eq_zero, w5Decomp_isZAD⟩
  rw [Module.finrank_fin_fun]

end ClauseTwo

/-! ## Clause (iii): the regular `A₇`-module has dimension `7` and defect `10` -/

section ClauseThree

/-- Dimension of the test algebra `A₇ = K[t]/(t^5) ⊕ N₂`. -/
lemma finrank_A7 : Module.finrank K (TruncAlg K 5 × (Fin 2 → K)) = 7 := by
  rw [Module.finrank_prod, ZadTruncated.finrank_truncAlg, Module.finrank_fin_fun]

/-- The basis-change equivalence `K[t]/(t^5) ≃ J₅`. -/
noncomputable def truncBasisEquiv : TruncAlg K 5 ≃ₗ[K] JMod K 5 :=
  (truncBasis (K := K) 5).equiv (stdBasis (K := K) 5) (Equiv.refl (Fin 5))

lemma truncBasisEquiv_apply (i : Fin 5) :
    truncBasisEquiv (K := K) (truncBasis (K := K) 5 i) = stdBasis (K := K) 5 i :=
  Module.Basis.equiv_apply _ _ _ _

/-- Products of the standard basis elements of `K[t]/(t^m)`. -/
lemma truncBasis_mul (m : ℕ) (i j : Fin m) :
    truncBasis (K := K) m i * truncBasis (K := K) m j =
      if h : (i : ℕ) + (j : ℕ) < m then
        truncBasis (K := K) m ⟨(i : ℕ) + (j : ℕ), h⟩ else 0 := by
  rw [truncBasis_apply (K := K) m i, truncBasis_apply (K := K) m j, ← pow_add]
  by_cases h : (i : ℕ) + (j : ℕ) < m
  · rw [dite_eq_left h, truncBasis_apply]
  · rw [dite_eq_right h]
    exact root_pow_eq_zero (K := K) (Nat.le_of_not_lt h)

/-- `truncBasisEquiv` converts multiplication of basis vectors into the
truncated action on `J₅`. -/
lemma truncBasisEquiv_mul (i j : Fin 5) :
    truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * truncBasis (K := K) 5 j) =
      truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i) (stdBasis (K := K) 5 j) := by
  rw [truncBasis_mul (K := K) 5 i j, truncActionJ_basis]
  by_cases h : (i : ℕ) + (j : ℕ) < 5
  · have h' : (j : ℕ) + (i : ℕ) < 5 := by rw [Nat.add_comm]; exact h
    rw [dite_eq_left h, dite_eq_left h', truncBasisEquiv_apply]
    congr 1
    exact Fin.ext (Nat.add_comm (i : ℕ) (j : ℕ))
  · have h' : ¬ ((j : ℕ) + (i : ℕ) < 5) := by rw [Nat.add_comm]; exact h
    rw [dite_eq_right h, dite_eq_right h']
    exact map_zero _

/-- Left multiplication by the basis element `t^i` is intertwined with the
truncated action on `J₅`. -/
lemma truncBasisEquiv_mul_basis_left (i : Fin 5) (b : TruncAlg K 5) :
    truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * b) =
      truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i) (truncBasisEquiv (K := K) b) := by
  let L : TruncAlg K 5 →ₗ[K] JMod K 5 :=
    { toFun := fun x => truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * x)
      map_add' := by intro x y; rw [mul_add, map_add]
      map_smul' := by intro c x; rw [Algebra.mul_smul_comm, map_smul]; rfl }
  let R : TruncAlg K 5 →ₗ[K] JMod K 5 :=
    { toFun := fun x => truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i)
        (truncBasisEquiv (K := K) x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by intro c x; rw [map_smul, map_smul]; rfl }
  have hLR : L = R := by
    apply (truncBasis (K := K) 5).ext
    intro j
    show truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * truncBasis (K := K) 5 j) =
      truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i)
        (truncBasisEquiv (K := K) (truncBasis (K := K) 5 j))
    rw [truncBasisEquiv_apply, truncBasisEquiv_mul]
  show truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * b) =
      truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i) (truncBasisEquiv (K := K) b)
  exact congrArg (fun f : TruncAlg K 5 →ₗ[K] JMod K 5 => f b) hLR

/-- The regular `S`-action on `S = K[t]/(t^5)` is intertwined with the
truncated action on `J₅`. -/
lemma truncBasisEquiv_moduleAct (a b : TruncAlg K 5) :
    truncBasisEquiv (K := K)
        (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5) a b) =
      truncActionJ (K := K) 5 5 a (truncBasisEquiv (K := K) b) := by
  let L : TruncAlg K 5 →ₗ[K] JMod K 5 :=
    { toFun := fun x => truncBasisEquiv (K := K) (x * b)
      map_add' := by intro x y; rw [add_mul, map_add]
      map_smul' := by intro c x; rw [Algebra.smul_mul_assoc, map_smul]; rfl }
  let R : TruncAlg K 5 →ₗ[K] JMod K 5 :=
    { toFun := fun x => truncActionJ (K := K) 5 5 x (truncBasisEquiv (K := K) b)
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro c x; rw [map_smul]; rfl }
  have hLR : L = R := by
    apply (truncBasis (K := K) 5).ext
    intro i
    show truncBasisEquiv (K := K) (truncBasis (K := K) 5 i * b) =
      truncActionJ (K := K) 5 5 (truncBasis (K := K) 5 i) (truncBasisEquiv (K := K) b)
    exact truncBasisEquiv_mul_basis_left i b
  show truncBasisEquiv (K := K) (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5) a b) =
      truncActionJ (K := K) 5 5 a (truncBasisEquiv (K := K) b)
  exact congrArg (fun f : TruncAlg K 5 →ₗ[K] JMod K 5 => f a) hLR

/-- The defect of the regular `S`-module is `δ(S, S) = binom(5,2) = 10`. -/
lemma actionDefect_regular_S :
    Zpd.actionDefect (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5)) = 10 := by
  have hcongr : Zpd.actionDefect (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5)) =
      Zpd.actionDefect (truncActionJ (K := K) 5 5) :=
    actionDefect_congr (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5))
      (truncActionJ (K := K) 5 5) (truncBasisEquiv (K := K))
      (fun a b => truncBasisEquiv_moduleAct a b)
  rw [hcongr]
  have hd := ZadTruncated.defect_J (K := K) 5 5 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zadDefect_eq_natCast_actionDefect (truncActionJ (K := K) 5 5)
  rw [h2] at hd
  have hc : Nat.choose 5 2 = 10 := by
    rw [Nat.choose_two_right]
  rw [hc] at hd
  exact_mod_cast hd

/-- The restricted `S`-action on `U` in the regular `A₇`-module is intertwined
with the left regular `S`-module. -/
lemma actionDefect_regular_actSU :
    Zpd.actionDefect
        (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).actSU =
      Zpd.actionDefect (Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5)) := by
  have h := actionDefect_congr
    (actV := Zad.moduleAct K (TruncAlg K 5) (TruncAlg K 5))
    (actW := (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).actSU)
    (e := regUEquiv (K := K) (S := TruncAlg K 5) (N := Fin 2 → K))
    (fun s u => (regUEquiv_actSU (K := K) (S := TruncAlg K 5) (N := Fin 2 → K) s u).symm)
  exact h.symm

/-- Clause (iii) of `cor:test-algebra`, defect part: the regular `A₇`-module has
defect `10`. -/
lemma actionDefect_regular_A7 :
    Zpd.actionDefect
      (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).act = 10 := by
  rw [DecompAction.actionDefect_eq]
  have hU : Zpd.actionDefect
      (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).actSU = 10 := by
    rw [actionDefect_regular_actSU]
    exact actionDefect_regular_S
  have hW : Zpd.actionDefect
      (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).actNW = 0 :=
    actionDefect_eq_zero_of_action_zero _
      (fun n w => regular_actNW_eq_zero (K := K) (S := TruncAlg K 5) (N := Fin 2 → K) n w)
  rw [hU, hW, add_zero]

/-- Clause (iii) of `cor:test-algebra`: the regular `A₇`-module has dimension `7`
and defect `10`. -/
theorem cor_test_algebra_part_iii :
    Module.finrank K (TruncAlg K 5 × (Fin 2 → K)) = 7 ∧
      Zpd.actionDefect
        (regularDecompAction (K := K) (S := TruncAlg K 5) (N := Fin 2 → K)).act = 10 :=
  ⟨finrank_A7, actionDefect_regular_A7⟩

end ClauseThree

/-! ## Clause (iv): the unitization `A₇^# ≃ₐ[K] S × (K ⊕ N₂)` -/

section ClauseFour

/-- The two-dimensional zero algebra `N₂` with basis `x, y`, modelled as
`Fin 2 → K` with all products zero. -/
def N2 (K : Type*) [Field K] : Type _ := Fin 2 → K

namespace N2

instance instZero : Zero (N2 K) := inferInstanceAs (Zero (Fin 2 → K))
instance instAdd : Add (N2 K) := inferInstanceAs (Add (Fin 2 → K))
instance instNeg : Neg (N2 K) := inferInstanceAs (Neg (Fin 2 → K))
instance instSub : Sub (N2 K) := inferInstanceAs (Sub (Fin 2 → K))
instance instSMul : SMul K (N2 K) := inferInstanceAs (SMul K (Fin 2 → K))
instance instAddCommGroup : AddCommGroup (N2 K) :=
  inferInstanceAs (AddCommGroup (Fin 2 → K))
instance instModule : Module K (N2 K) := inferInstanceAs (Module K (Fin 2 → K))
instance instMul : Mul (N2 K) := ⟨fun _ _ => 0⟩

/-- Every product in `N₂` is zero. -/
lemma mul_eq_zero (a b : N2 K) : a * b = 0 := rfl

/-- The zero algebra `N₂` is two-dimensional. -/
lemma finrank_N2 : Module.finrank K (N2 K) = 2 := by
  change Module.finrank K (Fin 2 → K) = 2
  rw [Module.finrank_fin_fun]

instance instMulZeroClass : MulZeroClass (N2 K) where
  zero_mul _ := rfl
  mul_zero _ := rfl

instance instDistrib : Distrib (N2 K) where
  left_distrib _ _ _ := (add_zero (0 : N2 K)).symm
  right_distrib _ _ _ := (add_zero (0 : N2 K)).symm

instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (N2 K) where
  zero_mul _ := rfl
  mul_zero _ := rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (N2 K) :=
  { (inferInstance : AddCommGroup (N2 K)),
    (inferInstance : NonUnitalNonAssocSemiring (N2 K)) with }

instance instNonUnitalRing : NonUnitalRing (N2 K) :=
  { (inferInstance : NonUnitalNonAssocRing (N2 K)) with
    mul_assoc _ _ _ := rfl }

instance instIsScalarTower : IsScalarTower K (N2 K) (N2 K) where
  smul_assoc r a b := by
    change (r • a) * b = r • (a * b)
    rw [mul_eq_zero, mul_eq_zero, smul_zero]

instance instSMulCommClass : SMulCommClass K (N2 K) (N2 K) where
  smul_comm r a b := by
    change r • (a * b) = a • (r • b)
    rw [mul_eq_zero, smul_zero]
    rfl

end N2

/-- The test algebra `A₇ = K[t]/(t^5) × N₂` with coordinatewise product
(so `N₂² = 0`). -/
abbrev A7 (K : Type*) [Field K] : Type _ := TruncAlg K 5 × N2 K

/-- The product in `A₇` has zero second component. -/
lemma A7_mul_apply (a b : A7 K) : a * b = (a.1 * b.1, (0 : N2 K)) := by
  apply Prod.ext
  · rfl
  · exact N2.mul_eq_zero a.2 b.2

/-- The unitization isomorphism `A₇^# ≃ₐ[K] S × (K ⊕ N₂)`, explicitly
`(λ, (s, n)) ↦ (s + λ • 1, (λ, n))` with inverse
`(t, (λ, n)) ↦ (λ, (t - λ • 1, n))`. -/
noncomputable def unitizationEquiv (K : Type*) [Field K] :
    Unitization K (A7 K) ≃ₐ[K] TruncAlg K 5 × Unitization K (N2 K) where
  toFun x := (x.snd.1 + algebraMap K (TruncAlg K 5) x.fst,
    Unitization.mk (x.fst, x.snd.2))
  invFun y := Unitization.mk (y.2.fst,
    (y.1 - algebraMap K (TruncAlg K 5) y.2.fst, y.2.snd))
  left_inv x := by
    apply Unitization.ext
    · rfl
    · apply Prod.ext
      · change x.snd.1 + algebraMap K (TruncAlg K 5) x.fst -
          algebraMap K (TruncAlg K 5) x.fst = x.snd.1
        exact add_sub_cancel_right _ _
      · rfl
  right_inv y := by
    apply Prod.ext
    · change y.1 - algebraMap K (TruncAlg K 5) y.2.fst +
        algebraMap K (TruncAlg K 5) y.2.fst = y.1
      exact sub_add_cancel _ _
    · apply Unitization.ext
      · rfl
      · rfl
  map_add' x y := by
    apply Prod.ext
    · change (x.snd.1 + y.snd.1) +
          algebraMap K (TruncAlg K 5) (x.fst + y.fst) =
        (x.snd.1 + algebraMap K (TruncAlg K 5) x.fst) +
          (y.snd.1 + algebraMap K (TruncAlg K 5) y.fst)
      rw [map_add]
      abel
    · apply Unitization.ext
      · rfl
      · rfl
  map_mul' x y := by
    apply Prod.ext
    · change (x.fst • y.snd.1 + y.fst • x.snd.1 + x.snd.1 * y.snd.1) +
          algebraMap K (TruncAlg K 5) (x.fst * y.fst) =
        (x.snd.1 + algebraMap K (TruncAlg K 5) x.fst) *
          (y.snd.1 + algebraMap K (TruncAlg K 5) y.fst)
      rw [map_mul, Algebra.smul_def, Algebra.smul_def]
      ring
    · apply Unitization.ext
      · rfl
      · change x.fst • y.snd.2 + y.fst • x.snd.2 + x.snd.2 * y.snd.2 =
          x.fst • y.snd.2 + y.fst • x.snd.2 + x.snd.2 * y.snd.2
        rfl
  map_smul' c x := by
    apply Prod.ext
    · change c • x.snd.1 +
          algebraMap K (TruncAlg K 5) (c • x.fst) =
        c • (x.snd.1 + algebraMap K (TruncAlg K 5) x.fst)
      have hc : c • x.fst = c * x.fst := rfl
      rw [hc, map_mul, smul_add,
        Algebra.smul_def c (algebraMap K (TruncAlg K 5) x.fst)]
    · apply Unitization.ext
      · rfl
      · rfl

/-- Clause (iv) of `cor:test-algebra`: the unitization of `A₇` is isomorphic
to `S × (K ⊕ N₂)`. -/
theorem cor_test_algebra_part_iv :
    Nonempty (Unitization K (A7 K) ≃ₐ[K] TruncAlg K 5 × Unitization K (N2 K)) :=
  ⟨unitizationEquiv K⟩

end ClauseFour

end ZadTestAlgebra
end Zpd

/-! ## Paper wrappers for `cor:test-algebra` -/

namespace Zpd
namespace PaperZadModules

/-- Corollary `cor:test-algebra` (i). -/
theorem paper_cor_test_algebra_part_i {K : Type*} [Field K] :
    Module.finrank K (ZadTruncated.JMod K 2) = 2 ∧
    Zpd.actionDefect (ZadTestAlgebra.j2Decomp (K := K)).act = 1 ∧
    ¬ Zpd.IsZAD (ZadTestAlgebra.j2Decomp (K := K)).act ∧
    (∀ n : Fin 2 → K, (ZadTestAlgebra.j2Decomp (K := K)).actN n = 0) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V < 2 →
      ∀ ac : Zpd.DecompAction K (ZadTruncated.TruncAlg K 5) (Fin 2 → K) V,
        Zpd.IsZAD ac.act) :=
  ZadTestAlgebra.cor_test_algebra_part_i (K := K)

/-- Corollary `cor:test-algebra` (ii). -/
theorem paper_cor_test_algebra_part_ii {K : Type*} [Field K] :
    Module.finrank K (Fin 5 → K) = 5 ∧
      (∀ s : ZadTruncated.TruncAlg K 5,
        (ZadTestAlgebra.w5Decomp (K := K)).actS s = 0) ∧
      Zpd.IsZAD (ZadTestAlgebra.w5Decomp (K := K)).act :=
  ZadTestAlgebra.cor_test_algebra_part_ii (K := K)

/-- Corollary `cor:test-algebra` (iii). -/
theorem paper_cor_test_algebra_part_iii {K : Type*} [Field K] :
    Module.finrank K (ZadTruncated.TruncAlg K 5 × (Fin 2 → K)) = 7 ∧
      Zpd.actionDefect
        (Zpd.regularDecompAction (K := K)
          (S := ZadTruncated.TruncAlg K 5) (N := Fin 2 → K)).act = 10 :=
  ZadTestAlgebra.cor_test_algebra_part_iii (K := K)

/-- Corollary `cor:test-algebra` (iv). -/
theorem paper_cor_test_algebra_part_iv {K : Type*} [Field K] :
    Nonempty (Unitization K (ZadTestAlgebra.A7 K) ≃ₐ[K]
      ZadTruncated.TruncAlg K 5 × Unitization K (ZadTestAlgebra.N2 K)) :=
  ZadTestAlgebra.cor_test_algebra_part_iv (K := K)

end PaperZadModules
end Zpd