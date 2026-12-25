import Mathlib
import Research.Zpd.ZadT2

open Research.Zpd

/-!
# Classification of finite-dimensional modules over `T_2(F)`

This file formalizes the remaining part of `cor:matrix-cycle-modules`(i) of
`papers/zpd-zad-modules.tex`: the rank decomposition of a finite-dimensional
`T_2(F)`-module
`V ≃ S_1^{dim V_1 - r} ⊕ S_2^{dim V_2 - r} ⊕ P^r` (`r = rank A_12`), the
indecomposability and pairwise non-isomorphism of the three models `S_1`, `S_2`
and `P`, and the resulting classification of the finite-dimensional
indecomposable `T_2(F)`-modules.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

-- `SMul (T2 F)` on model modules has several candidates; raise heartbeat limit.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Zpd
namespace ZadT2

/-! ## Action identities for `E_1`, `E_2`, `A_12` -/

section ActionIdentities

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [Module (T2 F) V] [IsScalarTower F (T2 F) V]

/-- `A_12` composed with itself is zero (`E_12^2 = 0`). -/
lemma A12_A12_apply (v : V) : A12 (F := F) (A12 (F := F) v) = 0 := by
  rw [A12_apply, A12_apply, ← mul_smul, arr_mul_arr, zero_smul]

/-- `E_1` composed with `E_1` is `E_1`. -/
lemma E1_comp_E1 : (E1 (F := F) : V →ₗ[F] V).comp E1 = E1 := by
  ext v
  exact E1_idem_apply v

/-- `E_2` composed with `E_2` is `E_2`. -/
lemma E2_comp_E2 : (E2 (F := F) : V →ₗ[F] V).comp E2 = E2 := by
  ext v
  exact E2_idem_apply v

/-- `E_1` composed with `E_2` is zero. -/
lemma E1_comp_E2 : (E1 (F := F) : V →ₗ[F] V).comp E2 = 0 := by
  ext v
  exact E1_E2_apply v

/-- `E_2` composed with `E_1` is zero. -/
lemma E2_comp_E1 : (E2 (F := F) : V →ₗ[F] V).comp E1 = 0 := by
  ext v
  exact E2_E1_apply v

/-- `E_1` composed with `A_12` is `A_12`. -/
lemma E1_comp_A12 : (E1 (F := F) : V →ₗ[F] V).comp A12 = A12 := by
  ext v
  exact E1_A12_apply v

/-- `E_2` composed with `A_12` is zero. -/
lemma E2_comp_A12 : (E2 (F := F) : V →ₗ[F] V).comp A12 = 0 := by
  ext v
  exact E2_A12_apply v

/-- `A_12` composed with `E_1` is zero. -/
lemma A12_comp_E1 : (A12 (F := F) : V →ₗ[F] V).comp E1 = 0 := by
  ext v
  exact A12_E1_apply v

/-- `A_12` composed with `E_2` is `A_12`. -/
lemma A12_comp_E2 : (A12 (F := F) : V →ₗ[F] V).comp E2 = A12 := by
  ext v
  exact A12_E2_apply v

/-- `A_12` composed with `A_12` is zero. -/
lemma A12_comp_A12 : (A12 (F := F) : V →ₗ[F] V).comp A12 = 0 := by
  ext v
  exact A12_A12_apply v

/-- The `T_2(F)`-action in coordinates:
`x • v = x_{00} E_1 v + x_{01} A_12 v + x_{11} E_2 v`. -/
lemma T2_smul_eq (x : T2 F) (v : V) :
    x • v = x.1 0 0 • E1 (F := F) v + x.1 0 1 • A12 (F := F) v +
      x.1 1 1 • E2 (F := F) v := by
  have hx : x = x.1 0 0 • (e1 : T2 F) + x.1 0 1 • (arr : T2 F) +
      x.1 1 1 • (e2 : T2 F) := eq_components x
  conv_lhs => rw [hx]
  rw [add_smul, add_smul, smul_assoc, smul_assoc, smul_assoc]
  rw [← E1_apply, ← A12_apply, ← E2_apply]

/-- A vector fixed by `E_1` is annihilated by `E_2`. -/
lemma E2_eq_zero_of_E1_eq {v : V} (hv : E1 (F := F) v = v) :
    E2 (F := F) v = 0 := by
  rw [← hv]
  exact E2_E1_apply v

/-- A vector fixed by `E_2` is annihilated by `E_1`. -/
lemma E1_eq_zero_of_E2_eq {v : V} (hv : E2 (F := F) v = v) :
    E1 (F := F) v = 0 := by
  rw [← hv]
  exact E1_E2_apply v

/-- A vector fixed by `E_1` is annihilated by `A_12`. -/
lemma A12_eq_zero_of_E1_eq {v : V} (hv : E1 (F := F) v = v) :
    A12 (F := F) v = 0 := by
  rw [← hv]
  exact A12_E1_apply v

/-- On the `E_1`-part the action factors through the `(0,0)`-entry. -/
lemma smul_of_E1_eq {v : V} (hv : E1 (F := F) v = v) (x : T2 F) :
    x • v = x.1 0 0 • v := by
  rw [T2_smul_eq, hv, E2_eq_zero_of_E1_eq hv, A12_eq_zero_of_E1_eq hv]
  simp only [smul_zero, add_zero]

/-- On `V_2` the action is `x • v = x_{01} A_12 v + x_{11} v`. -/
lemma smul_of_E2_eq {v : V} (hv : E2 (F := F) v = v) (x : T2 F) :
    x • v = x.1 0 1 • A12 (F := F) v + x.1 1 1 • v := by
  rw [T2_smul_eq, hv, E1_eq_zero_of_E2_eq hv]
  simp only [smul_zero, zero_add]

/-- On the kernel of `A_12` inside `V_2`, the action factors through the
`(1,1)`-entry. -/
lemma smul_of_E2_eq_of_A12_eq_zero {v : V} (hv : E2 (F := F) v = v)
    (hav : A12 (F := F) v = 0) (x : T2 F) :
    x • v = x.1 1 1 • v := by
  rw [smul_of_E2_eq hv, hav]
  simp only [smul_zero, zero_add]

end ActionIdentities

/-! ## General scalar compatibility for `T_2(F)`-modules -/

section GeneralModule

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
  [Module (T2 F) W] [IsScalarTower F (T2 F) W]

/-- The `F`-scalar action equals scalar action through `algebraMap F (T_2(F))`. -/
lemma algebraMap_smul_eq (c : F) (w : W) :
    (algebraMap F (T2 F) c) • w = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- A `T_2(F)`-linear map is automatically `F`-linear. -/
lemma map_f_smul {W' : Type*} [AddCommGroup W'] [Module F W']
    [Module (T2 F) W'] [IsScalarTower F (T2 F) W']
    (φ : W →ₗ[T2 F] W') (c : F) (w : W) :
    φ (c • w) = c • φ w := by
  rw [← algebraMap_smul_eq (F := F) c w, map_smul, algebraMap_smul_eq c (φ w)]

end GeneralModule

/-! ## The idempotent decomposition `V = V_1 ⊕ V_2` -/

section IdempotentDecomposition

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [Module (T2 F) V] [IsScalarTower F (T2 F) V]

/-- The `F`-subspace `V_1 = {v | E_1 v = v}` fixed by `E_1`. -/
noncomputable def V1f : Submodule F V where
  carrier := {v : V | E1 (F := F) v = v}
  add_mem' := by
    intro x y hx hy
    change E1 (F := F) (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := by
    change E1 (F := F) 0 = 0
    simp only [map_zero]
  smul_mem' := by
    intro c x hx
    change E1 (F := F) (c • x) = c • x
    rw [map_smul, hx]

/-- The `F`-subspace `V_2 = {v | E_2 v = v}` fixed by `E_2`. -/
noncomputable def V2f : Submodule F V where
  carrier := {v : V | E2 (F := F) v = v}
  add_mem' := by
    intro x y hx hy
    change E2 (F := F) (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := by
    change E2 (F := F) 0 = 0
    simp only [map_zero]
  smul_mem' := by
    intro c x hx
    change E2 (F := F) (c • x) = c • x
    rw [map_smul, hx]

@[simp] lemma mem_V1f {v : V} :
    v ∈ V1f (F := F) (V := V) ↔ E1 (F := F) v = v := Iff.rfl

@[simp] lemma mem_V2f {v : V} :
    v ∈ V2f (F := F) (V := V) ↔ E2 (F := F) v = v := Iff.rfl

/-- `V_1` and `V_2` intersect trivially. -/
lemma V1f_inf_V2f : V1f (F := F) (V := V) ⊓ V2f = ⊥ := by
  refine (Submodule.eq_bot_iff (V1f (F := F) (V := V) ⊓ V2f (F := F) (V := V))).mpr ?_
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [mem_V1f] at h1
  rw [mem_V2f] at h2
  have h := E1_E2_apply (F := F) x
  rw [h2, h1] at h
  exact h

/-- `V_1 + V_2 = V`. -/
lemma V1f_sup_V2f : V1f (F := F) (V := V) ⊔ V2f = ⊤ := by
  apply le_antisymm le_top
  intro v _
  rw [Submodule.mem_sup]
  refine ⟨E1 (F := F) v, ?_, E2 (F := F) v, ?_, E1_add_E2 v⟩
  · rw [mem_V1f]; exact E1_idem_apply v
  · rw [mem_V2f]; exact E2_idem_apply v

/-- `V = V_1 ⊕ V_2`. -/
lemma isCompl_V1f_V2f : IsCompl (V1f (F := F) (V := V)) (V2f (F := F) (V := V)) :=
  ⟨disjoint_iff.mpr V1f_inf_V2f, codisjoint_iff.mpr V1f_sup_V2f⟩

/-- Membership in `V_1` characterized by annihilation by `E_2`. -/
lemma mem_V1f_iff_E2_eq_zero {v : V} :
    v ∈ V1f (F := F) (V := V) ↔ E2 (F := F) v = 0 := by
  constructor
  · intro hv
    rw [← mem_V1f.mp hv]
    exact E2_E1_apply v
  · intro hv
    rw [mem_V1f]
    have h := E1_add_E2 (F := F) v
    rw [hv, add_zero] at h
    exact h

/-- Membership in `V_2` characterized by annihilation by `E_1`. -/
lemma mem_V2f_iff_E1_eq_zero {v : V} :
    v ∈ V2f (F := F) (V := V) ↔ E1 (F := F) v = 0 := by
  constructor
  · intro hv
    rw [← mem_V2f.mp hv]
    exact E1_E2_apply v
  · intro hv
    rw [mem_V2f]
    have h := E1_add_E2 (F := F) v
    rw [hv, zero_add] at h
    exact h

/-- Two vectors in `V_1` and `V_2` summing to zero are both zero. -/
lemma eq_zero_of_mem_V1f_of_mem_V2f {x y : V}
    (hx : x ∈ V1f (F := F) (V := V)) (hy : y ∈ V2f (F := F) (V := V))
    (hsum : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx2 : x ∈ V2f (F := F) (V := V) := by
    have hxeq : x = -y := eq_neg_of_add_eq_zero_left hsum
    rw [hxeq]
    exact V2f.neg_mem hy
  have hxvanish : x = 0 := by
    have hmem : x ∈ V1f (F := F) (V := V) ⊓ V2f := ⟨hx, hx2⟩
    rw [V1f_inf_V2f, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨hxvanish, ?_⟩
  have hx : y = -x := eq_neg_of_add_eq_zero_right hsum
  rw [hx, hxvanish, neg_zero]

/-- `V_1` is stable under the `T_2(F)`-action. -/
lemma V1f_smul_mem (x : T2 F) {v : V} (hv : v ∈ V1f (F := F) (V := V)) :
    x • v ∈ V1f (F := F) (V := V) := by
  rw [mem_V1f_iff_E2_eq_zero]
  rw [smul_of_E1_eq (mem_V1f.mp hv) x]
  rw [map_smul, mem_V1f_iff_E2_eq_zero.mp hv, smul_zero]

/-- Regard an `F`-subspace stable under the `T_2(F)`-action as a
`T_2(F)`-submodule. -/
noncomputable def toT2Submodule (W : Submodule F V) (h : ∀ (x : T2 F) (v : V), v ∈ W → x • v ∈ W) :
    Submodule (T2 F) V where
  carrier := (W : Set V)
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' := h

/-- `V_1` as a `T_2(F)`-submodule. -/
noncomputable def V1t2 : Submodule (T2 F) V := toT2Submodule V1f V1f_smul_mem

end IdempotentDecomposition

/-! ## The radical `R = A_12 V`, the complements `M`, `K`, `L`, and `W = R ⊔ L` -/

section RadicalDecomposition

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [Module (T2 F) V] [IsScalarTower F (T2 F) V]

/-- The image `R = A_12 V` of the arrow action. -/
noncomputable abbrev Rf : Submodule F V := LinearMap.range (A12 (F := F) (V := V))

/-- Membership in `R` unpacked. -/
lemma mem_Rf {r : V} :
    r ∈ Rf (F := F) (V := V) ↔ ∃ v : V, A12 (F := F) v = r :=
  LinearMap.mem_range

/-- `R` lies in `V_1`. -/
lemma Rf_le_V1f : Rf (F := F) (V := V) ≤ V1f (F := F) (V := V) := by
  intro r hr
  rw [mem_V1f]
  rw [mem_Rf] at hr
  obtain ⟨v, hv⟩ := hr
  rw [← hv]
  exact E1_A12_apply v

/-- `R` is stable under the `T_2(F)`-action. -/
lemma Rf_smul_mem (x : T2 F) {r : V} (hr : r ∈ Rf (F := F) (V := V)) :
    x • r ∈ Rf (F := F) (V := V) := by
  have h1 : r ∈ V1f (F := F) (V := V) := Rf_le_V1f hr
  rw [smul_of_E1_eq (mem_V1f.mp h1) x]
  exact Rf.smul_mem (x.1 0 0) hr

/-- `R` as a `T_2(F)`-submodule. -/
noncomputable def Rf_t2 : Submodule (T2 F) V := toT2Submodule Rf Rf_smul_mem

/-- `R` viewed as a subspace of `V_1`. -/
noncomputable abbrev R1 : Submodule F (V1f (F := F) (V := V)) :=
  Submodule.comap (V1f (F := F) (V := V)).subtype (Rf (F := F) (V := V))

/-- A chosen complement `M_1` of `R` inside `V_1`. -/
noncomputable def M1 : Submodule F (V1f (F := F) (V := V)) :=
  (Submodule.exists_isCompl (R1 (F := F) (V := V))).choose

/-- `M_1` is complementary to `R` in `V_1`. -/
lemma M1_isCompl : IsCompl (R1 (F := F) (V := V)) (M1 (F := F) (V := V)) :=
  (Submodule.exists_isCompl (R1 (F := F) (V := V))).choose_spec

/-- The complement `M` of `R` in `V_1`, pushed into `V`. -/
noncomputable abbrev Mf : Submodule F V :=
  (M1 (F := F) (V := V)).map (V1f (F := F) (V := V)).subtype

/-- `M` lies in `V_1`. -/
lemma Mf_le_V1f : Mf (F := F) (V := V) ≤ V1f (F := F) (V := V) :=
  Submodule.map_subtype_le (V1f (F := F) (V := V)) (M1 (F := F) (V := V))

/-- The image of `R_1` in `V` is `R`. -/
lemma R1_map :
    (R1 (F := F) (V := V)).map (V1f (F := F) (V := V)).subtype = Rf (F := F) (V := V) := by
  rw [R1, Submodule.map_comap_subtype]
  exact inf_eq_right.mpr Rf_le_V1f

/-- `R` and `M` are disjoint. -/
lemma Rf_inf_Mf : Rf (F := F) (V := V) ⊓ Mf (F := F) (V := V) = ⊥ := by
  have hinj : Function.Injective (V1f (F := F) (V := V)).subtype := Subtype.val_injective
  have h := Submodule.map_inf (f := (V1f (F := F) (V := V)).subtype) hinj
    (p := R1 (F := F) (V := V)) (q := M1 (F := F) (V := V))
  rw [M1_isCompl.inf_eq_bot, Submodule.map_bot, R1_map] at h
  exact h.symm

/-- `R` and `M` span `V_1`. -/
lemma Rf_sup_Mf : Rf (F := F) (V := V) ⊔ Mf (F := F) (V := V) = V1f (F := F) (V := V) := by
  have h := Submodule.map_sup (f := (V1f (F := F) (V := V)).subtype)
    (p := R1 (F := F) (V := V)) (p' := M1 (F := F) (V := V))
  rw [M1_isCompl.sup_eq_top, Submodule.map_subtype_top, R1_map] at h
  exact h.symm

/-- `M` is stable under the `T_2(F)`-action. -/
lemma Mf_smul_mem (x : T2 F) {m : V} (hm : m ∈ Mf (F := F) (V := V)) :
    x • m ∈ Mf (F := F) (V := V) := by
  have h1 : m ∈ V1f (F := F) (V := V) := Mf_le_V1f hm
  rw [smul_of_E1_eq (mem_V1f.mp h1) x]
  exact Mf.smul_mem (x.1 0 0) hm

/-- `M` as a `T_2(F)`-submodule. -/
noncomputable def Mf_t2 : Submodule (T2 F) V := toT2Submodule Mf Mf_smul_mem

/-- The subspace `K = ker(A_12) ∩ V_2`. -/
noncomputable abbrev Kf : Submodule F V :=
  V2f (F := F) (V := V) ⊓ LinearMap.ker (A12 (F := F) (V := V))

/-- Membership in `K` unpacked. -/
lemma mem_Kf {v : V} :
    v ∈ Kf (F := F) (V := V) ↔
      E2 (F := F) v = v ∧ A12 (F := F) v = 0 := by
  rw [Kf, Submodule.mem_inf, mem_V2f, LinearMap.mem_ker]

/-- `K` lies in `V_2`. -/
lemma Kf_le_V2f : Kf (F := F) (V := V) ≤ V2f (F := F) (V := V) := inf_le_left

/-- `K` viewed as a subspace of `V_2`. -/
noncomputable abbrev K2 : Submodule F (V2f (F := F) (V := V)) :=
  Submodule.comap (V2f (F := F) (V := V)).subtype (Kf (F := F) (V := V))

/-- A chosen complement `L_2` of `K` inside `V_2`. -/
noncomputable def L2 : Submodule F (V2f (F := F) (V := V)) :=
  (Submodule.exists_isCompl (K2 (F := F) (V := V))).choose

/-- `L_2` is complementary to `K` in `V_2`. -/
lemma L2_isCompl : IsCompl (K2 (F := F) (V := V)) (L2 (F := F) (V := V)) :=
  (Submodule.exists_isCompl (K2 (F := F) (V := V))).choose_spec

/-- The complement `L` of `K` in `V_2`, pushed into `V`. -/
noncomputable abbrev Lf : Submodule F V :=
  (L2 (F := F) (V := V)).map (V2f (F := F) (V := V)).subtype

/-- `L` lies in `V_2`. -/
lemma Lf_le_V2f : Lf (F := F) (V := V) ≤ V2f (F := F) (V := V) :=
  Submodule.map_subtype_le (V2f (F := F) (V := V)) (L2 (F := F) (V := V))

/-- The image of `K_2` in `V` is `K`. -/
lemma K2_map :
    (K2 (F := F) (V := V)).map (V2f (F := F) (V := V)).subtype = Kf (F := F) (V := V) := by
  rw [K2, Submodule.map_comap_subtype]
  exact inf_eq_right.mpr inf_le_left

/-- `K` and `L` are disjoint. -/
lemma Kf_inf_Lf : Kf (F := F) (V := V) ⊓ Lf (F := F) (V := V) = ⊥ := by
  have hinj : Function.Injective (V2f (F := F) (V := V)).subtype := Subtype.val_injective
  have h := Submodule.map_inf (f := (V2f (F := F) (V := V)).subtype) hinj
    (p := K2 (F := F) (V := V)) (q := L2 (F := F) (V := V))
  rw [L2_isCompl.inf_eq_bot, Submodule.map_bot, K2_map] at h
  exact h.symm

/-- `K` and `L` span `V_2`. -/
lemma Kf_sup_Lf : Kf (F := F) (V := V) ⊔ Lf (F := F) (V := V) = V2f (F := F) (V := V) := by
  have h := Submodule.map_sup (f := (V2f (F := F) (V := V)).subtype)
    (p := K2 (F := F) (V := V)) (p' := L2 (F := F) (V := V))
  rw [L2_isCompl.sup_eq_top, Submodule.map_subtype_top, K2_map] at h
  exact h.symm

/-- `K` is stable under the `T_2(F)`-action. -/
lemma Kf_smul_mem (x : T2 F) {v : V} (hv : v ∈ Kf (F := F) (V := V)) :
    x • v ∈ Kf (F := F) (V := V) := by
  rw [mem_Kf] at hv ⊢
  obtain ⟨hv2, hva⟩ := hv
  rw [smul_of_E2_eq hv2 x, hva]
  rw [smul_zero, zero_add]
  constructor
  · rw [map_smul, hv2]
  · rw [map_smul, hva, smul_zero]

/-- `K` as a `T_2(F)`-submodule. -/
noncomputable def Kf_t2 : Submodule (T2 F) V := toT2Submodule Kf Kf_smul_mem

/-- Two vectors in `K` and `L` summing to zero are both zero. -/
lemma eq_zero_of_mem_Kf_of_mem_Lf {x y : V}
    (hx : x ∈ Kf (F := F) (V := V)) (hy : y ∈ Lf (F := F) (V := V))
    (hsum : x + y = 0) : x = 0 ∧ y = 0 := by
  have hxL : x ∈ Lf (F := F) (V := V) := by
    have hxeq : x = -y := eq_neg_of_add_eq_zero_left hsum
    rw [hxeq]
    exact Lf.neg_mem hy
  have hx0 : x = 0 := by
    have hmem : x ∈ Kf (F := F) (V := V) ⊓ Lf := ⟨hx, hxL⟩
    rw [Kf_inf_Lf, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨hx0, ?_⟩
  have hx' : y = -x := eq_neg_of_add_eq_zero_right hsum
  rw [hx', hx0, neg_zero]

/-- Two vectors in `M` and `R` summing to zero are both zero. -/
lemma eq_zero_of_mem_Mf_of_mem_Rf {x y : V}
    (hx : x ∈ Mf (F := F) (V := V)) (hy : y ∈ Rf (F := F) (V := V))
    (hsum : x + y = 0) : x = 0 ∧ y = 0 := by
  have hxR : x ∈ Rf (F := F) (V := V) := by
    have hxeq : x = -y := eq_neg_of_add_eq_zero_left hsum
    rw [hxeq]
    exact Rf.neg_mem hy
  have hx0 : x = 0 := by
    have hmem : x ∈ Rf (F := F) (V := V) ⊓ Mf := ⟨hxR, hx⟩
    rw [Rf_inf_Mf, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨hx0, ?_⟩
  have hx' : y = -x := eq_neg_of_add_eq_zero_right hsum
  rw [hx', hx0, neg_zero]

/-- The summand `W = R ⊔ L`. -/
noncomputable abbrev Wf : Submodule F V := Rf (F := F) (V := V) ⊔ Lf (F := F) (V := V)

/-- `W` is stable under the `T_2(F)`-action. -/
lemma Wf_smul_mem (x : T2 F) {w : V} (hw : w ∈ Wf (F := F) (V := V)) :
    x • w ∈ Wf (F := F) (V := V) := by
  rw [Wf, Submodule.mem_sup] at hw
  obtain ⟨r, hr, l, hl, hrl⟩ := hw
  rw [← hrl, smul_add]
  have hr' : x • r ∈ Wf (F := F) (V := V) :=
    Submodule.mem_sup_left (Rf_smul_mem x hr)
  have hl' : x • l ∈ Wf (F := F) (V := V) := by
    have hl2 : l ∈ V2f (F := F) (V := V) := Lf_le_V2f hl
    have hE2 : E2 (F := F) l = l := mem_V2f.mp hl2
    rw [smul_of_E2_eq hE2 x]
    have hA : A12 (F := F) l ∈ Rf (F := F) (V := V) :=
      (LinearMap.mem_range).mpr ⟨l, rfl⟩
    have h1 : x.1 0 1 • A12 (F := F) l ∈ Wf (F := F) (V := V) :=
      Submodule.mem_sup_left (Rf.smul_mem (x.1 0 1) hA)
    have h2 : x.1 1 1 • l ∈ Wf (F := F) (V := V) :=
      Submodule.mem_sup_right (Lf.smul_mem (x.1 1 1) hl)
    exact Wf.add_mem h1 h2
  exact Wf.add_mem hr' hl'

/-- `W` as a `T_2(F)`-submodule. -/
noncomputable def Wf_t2 : Submodule (T2 F) V := toT2Submodule Wf Wf_smul_mem

/-- The restricted arrow map `A_12 : L → R`. -/
noncomputable def A12LMap :
    Lf (F := F) (V := V) →ₗ[F] Rf (F := F) (V := V) where
  toFun l :=
    ⟨A12 (F := F) (l : V),
      (LinearMap.mem_range (f := A12 (F := F) (V := V))).mpr ⟨(l : V), rfl⟩⟩
  map_add' := by
    intro l1 l2
    apply Subtype.ext
    exact map_add (A12 (F := F) (V := V)) (l1 : V) (l2 : V)
  map_smul' := by
    intro c l
    apply Subtype.ext
    exact map_smul (A12 (F := F) (V := V)) c (l : V)

/-- `A_12` is injective on `L`. -/
lemma A12LMap_injective : Function.Injective (A12LMap (F := F) (V := V)) := by
  intro l1 l2 h
  have hA : A12 (F := F) ((l1 : V) - (l2 : V)) = 0 := by
    have hh : A12 (F := F) (l1 : V) = A12 (F := F) (l2 : V) := congrArg Subtype.val h
    rw [map_sub, hh, sub_self]
  have hmemL : (l1 : V) - (l2 : V) ∈ Lf (F := F) (V := V) :=
    Lf.sub_mem l1.2 l2.2
  have hmemK : (l1 : V) - (l2 : V) ∈ Kf (F := F) (V := V) := by
    rw [mem_Kf]
    constructor
    · have hl1 : E2 (F := F) (l1 : V) = (l1 : V) := mem_V2f.mp (Lf_le_V2f l1.2)
      have hl2 : E2 (F := F) (l2 : V) = (l2 : V) := mem_V2f.mp (Lf_le_V2f l2.2)
      rw [map_sub, hl1, hl2]
    · exact hA
  have hzero : (l1 : V) - (l2 : V) = 0 := by
    have hmem : (l1 : V) - (l2 : V) ∈
        Kf (F := F) (V := V) ⊓ Lf (F := F) (V := V) := ⟨hmemK, hmemL⟩
    rw [Kf_inf_Lf, Submodule.mem_bot] at hmem
    exact hmem
  apply Subtype.ext
  exact sub_eq_zero.mp hzero

/-- `A_12` maps `L` onto `R`. -/
lemma A12LMap_surjective : Function.Surjective (A12LMap (F := F) (V := V)) := by
  intro r
  have hr : ∃ v : V, A12 (F := F) v = (r : V) :=
    (LinearMap.mem_range (f := A12 (F := F) (V := V))).mp r.2
  obtain ⟨v, hv⟩ := hr
  have hE2v : E2 (F := F) v ∈ V2f (F := F) (V := V) := by
    rw [mem_V2f]
    exact E2_idem_apply v
  have hmem : E2 (F := F) v ∈ Kf (F := F) (V := V) ⊔ Lf (F := F) (V := V) := by
    rw [Kf_sup_Lf]
    exact hE2v
  rw [Submodule.mem_sup] at hmem
  obtain ⟨k, hk, l, hl, hkl⟩ := hmem
  refine ⟨⟨l, hl⟩, ?_⟩
  apply Subtype.ext
  change A12 (F := F) l = (r : V)
  have hkA : A12 (F := F) k = 0 := (mem_Kf.mp hk).2
  have h1 : A12 (F := F) k + A12 (F := F) l = A12 (F := F) v := by
    rw [← map_add, hkl, A12_E2_apply]
  rw [hkA, zero_add, hv] at h1
  exact h1

/-- `R` and `L` are disjoint. -/
lemma Rf_inf_Lf : Rf (F := F) (V := V) ⊓ Lf (F := F) (V := V) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hr, hl⟩ := hx
  have hmem : x ∈ V1f (F := F) (V := V) ⊓ V2f (F := F) (V := V) :=
    ⟨Rf_le_V1f hr, Lf_le_V2f hl⟩
  rw [V1f_inf_V2f, Submodule.mem_bot] at hmem
  exact hmem

/-- The linear equivalence `A_12 : L ≃ R`. -/
noncomputable def A12L_equiv :
    Lf (F := F) (V := V) ≃ₗ[F] Rf (F := F) (V := V) :=
  LinearEquiv.ofBijective (A12LMap (F := F) (V := V))
    ⟨A12LMap_injective, A12LMap_surjective⟩

/-- `L` and `R` have the same `F`-dimension. -/
lemma finrank_Lf_eq_Rf :
    Module.finrank F (Lf (F := F) (V := V)) =
      Module.finrank F (Rf (F := F) (V := V)) :=
  (A12L_equiv (F := F) (V := V)).finrank_eq

end RadicalDecomposition

/-! ## Construction of the module isomorphism with `S_1^a × S_2^b × P^r` -/

section Construction

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [Module (T2 F) V] [IsScalarTower F (T2 F) V]

/-- An `F`-submodule of a finite-dimensional space is finite-dimensional. -/
lemma moduleFinite_submodule [Module.Finite F V] (S : Submodule F V) :
    Module.Finite F S :=
  FiniteDimensional.of_injective S.subtype Subtype.val_injective

/-- A basis of `M`. -/
noncomputable def bM [Module.Finite F V] :
    Module.Basis (Fin (Module.finrank F (Mf (F := F) (V := V)))) F
      (Mf (F := F) (V := V)) := by
  haveI : Module.Finite F (Mf (F := F) (V := V)) :=
    moduleFinite_submodule (Mf (F := F) (V := V))
  exact Module.finBasis F (Mf (F := F) (V := V))

/-- A basis of `K`. -/
noncomputable def bK [Module.Finite F V] :
    Module.Basis (Fin (Module.finrank F (Kf (F := F) (V := V)))) F
      (Kf (F := F) (V := V)) := by
  haveI : Module.Finite F (Kf (F := F) (V := V)) :=
    moduleFinite_submodule (Kf (F := F) (V := V))
  exact Module.finBasis F (Kf (F := F) (V := V))

/-- A basis of `L`. -/
noncomputable def bL [Module.Finite F V] :
    Module.Basis (Fin (Module.finrank F (Lf (F := F) (V := V)))) F
      (Lf (F := F) (V := V)) := by
  haveI : Module.Finite F (Lf (F := F) (V := V)) :=
    moduleFinite_submodule (Lf (F := F) (V := V))
  exact Module.finBasis F (Lf (F := F) (V := V))

/-- Coercion of a basis-repr sum from a submodule to the ambient space. -/
lemma basis_sum_repr_coe {ι : Type*} [Fintype ι] {S : Submodule F V}
    (b : Module.Basis ι F S) (x : S) :
    (∑ i, b.repr x i • ((b i : S) : V)) = (x : V) := by
  have h := congrArg (fun y : S => (y : V)) (b.sum_repr x)
  change S.subtype (∑ i, b.repr x i • b i) = S.subtype x at h
  rw [map_sum] at h
  have h2 : ∀ i, S.subtype (b.repr x i • b i) = b.repr x i • ((b i : S) : V) := by
    intro i
    exact Submodule.coe_smul (b.repr x i) (b i)
  rw [Finset.sum_congr rfl (fun i _ => h2 i)] at h
  exact h

/-- The linear map `x ↦ x • m` from the regular module to `V`. -/
def t2SmulMap (m : V) : T2 F →ₗ[T2 F] V where
  toFun x := x • m
  map_add' := by
    intro x y
    exact add_smul x y m
  map_smul' := by
    intro y x
    exact mul_smul y x m

/-- The ideal `J_1` annihilates every vector of `M`. -/
lemma J1_le_ker_t2SmulMap {m : V} (hm : m ∈ Mf (F := F) (V := V)) :
    J1 F ≤ LinearMap.ker (t2SmulMap (F := F) (V := V) m) := by
  intro x hx
  rw [LinearMap.mem_ker]
  change x • m = 0
  have hm1 : m ∈ V1f (F := F) (V := V) := Mf_le_V1f hm
  rw [smul_of_E1_eq (mem_V1f.mp hm1) x]
  have hx0 : x.1 0 0 = 0 := hx
  rw [hx0, zero_smul]

/-- The cyclic `T_2(F)`-map `S_1 → V` sending the generator to `m ∈ M`. -/
noncomputable def φS1 (m : V) (hm : m ∈ Mf (F := F) (V := V)) :
    S1 F →ₗ[T2 F] V :=
  (J1 F).liftQ (t2SmulMap (F := F) (V := V) m) (J1_le_ker_t2SmulMap hm)

/-- Evaluation of `φS1` on a quotient representative. -/
lemma φS1_mk (m : V) (hm : m ∈ Mf (F := F) (V := V)) (x : T2 F) :
    φS1 (F := F) (V := V) m hm (Submodule.Quotient.mk x) = x • m := by
  change (J1 F).liftQ (t2SmulMap (F := F) (V := V) m)
    (J1_le_ker_t2SmulMap hm) (Submodule.Quotient.mk x) = x • m
  rw [Submodule.liftQ_apply]
  rfl

/-- `φS1` sends the generator `s1gen` to `m`. -/
lemma φS1_s1gen (m : V) (hm : m ∈ Mf (F := F) (V := V)) :
    φS1 (F := F) (V := V) m hm (s1gen F) = m := by
  change φS1 (F := F) (V := V) m hm (Submodule.Quotient.mk (1 : T2 F)) = m
  rw [φS1_mk]
  exact one_smul (T2 F) m

/-- `φS1` is `F`-linear along scalar multiples of the generator. -/
lemma φS1_smul_s1gen (m : V) (hm : m ∈ Mf (F := F) (V := V)) (c : F) :
    φS1 (F := F) (V := V) m hm (c • s1gen F) = c • m := by
  rw [map_f_smul (φS1 (F := F) (V := V) m hm) c (s1gen F), φS1_s1gen]

/-- The values of `φS1` lie in `M`. -/
lemma φS1_mem (m : V) (hm : m ∈ Mf (F := F) (V := V)) (q : S1 F) :
    φS1 (F := F) (V := V) m hm q ∈ Mf (F := F) (V := V) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (J1 F) q
  rw [φS1_mk]
  exact Mf_smul_mem x hm

/-- The ideal `J_2` annihilates every vector of `K`. -/
lemma J2_le_ker_t2SmulMap {m : V} (hm : m ∈ Kf (F := F) (V := V)) :
    J2 F ≤ LinearMap.ker (t2SmulMap (F := F) (V := V) m) := by
  intro x hx
  rw [LinearMap.mem_ker]
  change x • m = 0
  have hmK : m ∈ Kf (F := F) (V := V) := hm
  rw [mem_Kf] at hmK
  obtain ⟨hm2, hma⟩ := hmK
  rw [smul_of_E2_eq hm2 x, hma]
  rw [smul_zero, zero_add]
  have hx0 : x.1 1 1 = 0 := hx
  rw [hx0, zero_smul]

/-- The cyclic `T_2(F)`-map `S_2 → V` sending the generator to `m ∈ K`. -/
noncomputable def φS2 (m : V) (hm : m ∈ Kf (F := F) (V := V)) :
    S2 F →ₗ[T2 F] V :=
  (J2 F).liftQ (t2SmulMap (F := F) (V := V) m) (J2_le_ker_t2SmulMap hm)

/-- Evaluation of `φS2` on a quotient representative. -/
lemma φS2_mk (m : V) (hm : m ∈ Kf (F := F) (V := V)) (x : T2 F) :
    φS2 (F := F) (V := V) m hm (Submodule.Quotient.mk x) = x • m := by
  change (J2 F).liftQ (t2SmulMap (F := F) (V := V) m)
    (J2_le_ker_t2SmulMap hm) (Submodule.Quotient.mk x) = x • m
  rw [Submodule.liftQ_apply]
  rfl

/-- `φS2` sends the generator `s2gen` to `m`. -/
lemma φS2_s2gen (m : V) (hm : m ∈ Kf (F := F) (V := V)) :
    φS2 (F := F) (V := V) m hm (s2gen F) = m := by
  change φS2 (F := F) (V := V) m hm (Submodule.Quotient.mk (1 : T2 F)) = m
  rw [φS2_mk]
  exact one_smul (T2 F) m

/-- `φS2` is `F`-linear along scalar multiples of the generator. -/
lemma φS2_smul_s2gen (m : V) (hm : m ∈ Kf (F := F) (V := V)) (c : F) :
    φS2 (F := F) (V := V) m hm (c • s2gen F) = c • m := by
  rw [map_f_smul (φS2 (F := F) (V := V) m hm) c (s2gen F), φS2_s2gen]

/-- The values of `φS2` lie in `K`. -/
lemma φS2_mem (m : V) (hm : m ∈ Kf (F := F) (V := V)) (q : S2 F) :
    φS2 (F := F) (V := V) m hm q ∈ Kf (F := F) (V := V) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (J2 F) q
  rw [φS2_mk]
  exact Kf_smul_mem x hm

/-- The action map `P → V`, `p ↦ p • l`, for `l ∈ V`. -/
noncomputable def actP (l : V) : P F →ₗ[T2 F] V where
  toFun p := (p : T2 F) • l
  map_add' := by
    intro p q
    change ((p : T2 F) + (q : T2 F)) • l =
      (p : T2 F) • l + (q : T2 F) • l
    rw [add_smul]
  map_smul' := by
    intro x p
    change (x * (p : T2 F)) • l = x • ((p : T2 F) • l)
    rw [mul_smul]

/-- `actP l` sends `parr` to `A_12 l`. -/
lemma actP_parr (l : V) : actP (F := F) (V := V) l (parr F) = A12 (F := F) l :=
  (A12_apply (F := F) l).symm

/-- `actP l` sends `pe2` to `l` when `l ∈ V_2`. -/
lemma actP_pe2 {l : V} (hl : l ∈ V2f (F := F) (V := V)) :
    actP (F := F) (V := V) l (pe2 F) = l := by
  change (e2 : T2 F) • l = l
  rw [← E2_apply]
  exact mem_V2f.mp hl

/-- `actP l` on a combination of `parr` and `pe2`. -/
lemma actP_combo (l : V) (hl : l ∈ Lf (F := F) (V := V)) (a b : F) :
    actP (F := F) (V := V) l (a • parr F + b • pe2 F) =
      a • A12 (F := F) l + b • l := by
  rw [map_add, map_f_smul (actP (F := F) (V := V) l) a (parr F),
    map_f_smul (actP (F := F) (V := V) l) b (pe2 F)]
  rw [actP_parr, actP_pe2 (Lf_le_V2f hl)]

/-- The `S_1`-part of the decomposition map. -/
noncomputable def ΨS1 [Module.Finite F V] :
    (Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F) →ₗ[T2 F] V where
  toFun f :=
    ∑ i, φS1 (F := F) (V := V)
      ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
      (bM (F := F) (V := V) i).2 (f i)
  map_add' := by
    intro f g
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro x f
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The `S_2`-part of the decomposition map. -/
noncomputable def ΨS2 [Module.Finite F V] :
    (Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F) →ₗ[T2 F] V where
  toFun g :=
    ∑ i, φS2 (F := F) (V := V)
      ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
      (bK (F := F) (V := V) i).2 (g i)
  map_add' := by
    intro g g'
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro x g
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The `P`-part of the decomposition map. -/
noncomputable def ΨP [Module.Finite F V] :
    (Fin (Module.finrank F (Lf (F := F) (V := V))) → P F) →ₗ[T2 F] V where
  toFun h :=
    ∑ i, actP (F := F) (V := V)
      ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (h i)
  map_add' := by
    intro h h'
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro x h
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The assembled decomposition map into `V`. -/
noncomputable def Ψ [Module.Finite F V] :
    (Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F) ×
      (Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F) ×
      (Fin (Module.finrank F (Lf (F := F) (V := V))) → P F) →ₗ[T2 F] V :=
  LinearMap.coprod (ΨS1 (F := F) (V := V))
    (LinearMap.coprod (ΨS2 (F := F) (V := V)) (ΨP (F := F) (V := V)))

/-- Evaluation of the assembled map on a triple. -/
lemma Ψ_apply [Module.Finite F V]
    (f : Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F)
    (g : Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F)
    (h : Fin (Module.finrank F (Lf (F := F) (V := V))) → P F) :
    Ψ (F := F) (V := V) (f, g, h) =
      ΨS1 (F := F) (V := V) f +
        (ΨS2 (F := F) (V := V) g + ΨP (F := F) (V := V) h) := by
  rw [Ψ, LinearMap.coprod_apply, LinearMap.coprod_apply]

/-- The `S_1`-part of the map lands in `M`. -/
lemma ΨS1_mem [Module.Finite F V]
    (f : Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F) :
    ΨS1 (F := F) (V := V) f ∈ Mf (F := F) (V := V) := by
  change (∑ i, φS1 (F := F) (V := V)
    ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
    (bM (F := F) (V := V) i).2 (f i)) ∈ Mf (F := F) (V := V)
  exact Mf.sum_mem (fun i _ => φS1_mem _ _ (f i))

/-- The `S_2`-part of the map lands in `K`. -/
lemma ΨS2_mem [Module.Finite F V]
    (g : Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F) :
    ΨS2 (F := F) (V := V) g ∈ Kf (F := F) (V := V) := by
  change (∑ i, φS2 (F := F) (V := V)
    ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
    (bK (F := F) (V := V) i).2 (g i)) ∈ Kf (F := F) (V := V)
  exact Kf.sum_mem (fun i _ => φS2_mem _ _ (g i))

/-- The `P`-part of the map lands in `W = R ⊔ L`. -/
lemma ΨP_mem [Module.Finite F V]
    (h : Fin (Module.finrank F (Lf (F := F) (V := V))) → P F) :
    ΨP (F := F) (V := V) h ∈ Wf (F := F) (V := V) := by
  change (∑ i, actP (F := F) (V := V)
    ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (h i)) ∈
      Wf (F := F) (V := V)
  apply Wf.sum_mem
  intro i _
  let l : Lf (F := F) (V := V) := bL (F := F) (V := V) i
  have hp : h i = (h i).1.1 0 1 • parr F + (h i).1.1 1 1 • pe2 F :=
    P_eq_smul (F := F) (h i)
  rw [hp, actP_combo (F := F) (V := V) (l : V) l.2
    ((h i).1.1 0 1) ((h i).1.1 1 1)]
  have hA : A12 (F := F) (l : V) ∈ Rf (F := F) (V := V) :=
    (LinearMap.mem_range (f := A12 (F := F) (V := V))).mpr ⟨(l : V), rfl⟩
  exact Wf.add_mem
    (Submodule.mem_sup_left (Rf.smul_mem _ hA))
    (Submodule.mem_sup_right (Lf.smul_mem _ l.2))

/-- If `ΨS1 f = 0` then `f = 0`. -/
lemma ΨS1_eq_zero [Module.Finite F V]
    {f : Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F}
    (hz : ΨS1 (F := F) (V := V) f = 0) : f = 0 := by
  choose c hc using fun i => S1_eq_smul_gen (F := F) (f i)
  have hterm : ∀ i, φS1 (F := F) (V := V)
      ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
      (bM (F := F) (V := V) i).2 (f i) =
      c i • ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V) := by
    intro i
    rw [hc i, φS1_smul_s1gen]
  have hsum : ΨS1 (F := F) (V := V) f =
      ∑ i, c i • ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V) := by
    change (∑ i, φS1 (F := F) (V := V)
      ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
      (bM (F := F) (V := V) i).2 (f i)) = _
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [hsum] at hz
  have hli : LinearIndependent F
      (fun i => ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)) :=
    (bM (F := F) (V := V)).linearIndependent.map'
      (Mf (F := F) (V := V)).subtype
      (Submodule.ker_subtype (Mf (F := F) (V := V)))
  have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp hli) c hz
  funext i
  rw [hc i, hc0 i]
  exact zero_smul F (s1gen F)

/-- If `ΨS2 g = 0` then `g = 0`. -/
lemma ΨS2_eq_zero [Module.Finite F V]
    {g : Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F}
    (hz : ΨS2 (F := F) (V := V) g = 0) : g = 0 := by
  choose c hc using fun i => S2_eq_smul_gen (F := F) (g i)
  have hterm : ∀ i, φS2 (F := F) (V := V)
      ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
      (bK (F := F) (V := V) i).2 (g i) =
      c i • ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V) := by
    intro i
    rw [hc i, φS2_smul_s2gen]
  have hsum : ΨS2 (F := F) (V := V) g =
      ∑ i, c i • ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V) := by
    change (∑ i, φS2 (F := F) (V := V)
      ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
      (bK (F := F) (V := V) i).2 (g i)) = _
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [hsum] at hz
  have hli : LinearIndependent F
      (fun i => ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)) :=
    (bK (F := F) (V := V)).linearIndependent.map'
      (Kf (F := F) (V := V)).subtype
      (Submodule.ker_subtype (Kf (F := F) (V := V)))
  have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp hli) c hz
  funext i
  rw [hc i, hc0 i]
  exact zero_smul F (s2gen F)

/-- Coercion of a finite sum in a submodule to the ambient space. -/
lemma coe_sum_subtype' {ι : Type*} [Fintype ι] {S : Submodule F V} (g : ι → S) :
    ((∑ i, g i : S) : V) = ∑ i, ((g i : S) : V) := by
  change S.subtype (∑ i, g i) = ∑ i, S.subtype (g i)
  rw [map_sum]

/-- If `ΨP h = 0` then `h = 0`. -/
lemma ΨP_eq_zero [Module.Finite F V]
    {h : Fin (Module.finrank F (Lf (F := F) (V := V))) → P F}
    (hz : ΨP (F := F) (V := V) h = 0) : h = 0 := by
  let a : Fin (Module.finrank F (Lf (F := F) (V := V))) → F :=
    fun i => (h i).1.1 0 1
  let b : Fin (Module.finrank F (Lf (F := F) (V := V))) → F :=
    fun i => (h i).1.1 1 1
  let l' : Lf (F := F) (V := V) := ∑ i, a i • bL (F := F) (V := V) i
  let l : Lf (F := F) (V := V) := ∑ i, b i • bL (F := F) (V := V) i
  have hcoel' : (l' : V) =
      ∑ i, a i • ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) := by
    have h := coe_sum_subtype' (F := F) (V := V) (S := Lf (F := F) (V := V))
      (fun i => a i • bL (F := F) (V := V) i)
    change ((∑ i, a i • bL (F := F) (V := V) i :
      Lf (F := F) (V := V)) : V) = _
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    exact Submodule.coe_smul (a i) (bL (F := F) (V := V) i)
  have hcoel : (l : V) =
      ∑ i, b i • ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) := by
    have h := coe_sum_subtype' (F := F) (V := V) (S := Lf (F := F) (V := V))
      (fun i => b i • bL (F := F) (V := V) i)
    change ((∑ i, b i • bL (F := F) (V := V) i :
      Lf (F := F) (V := V)) : V) = _
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    exact Submodule.coe_smul (b i) (bL (F := F) (V := V) i)
  have hterm : ∀ i, actP (F := F) (V := V)
      ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (h i) =
      a i • A12 (F := F) ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) +
        b i • ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) := by
    intro i
    have hp : h i = a i • parr F + b i • pe2 F := P_eq_smul (F := F) (h i)
    rw [hp]
    exact actP_combo (F := F) (V := V)
      ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V)
      (bL (F := F) (V := V) i).2 (a i) (b i)
  have hsum : ΨP (F := F) (V := V) h = A12 (F := F) (l' : V) + (l : V) := by
    change (∑ i, actP (F := F) (V := V)
      ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (h i)) = _
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    have hA : ∑ i, a i • A12 (F := F)
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) =
        A12 (F := F) (l' : V) := by
      have h1 : ∀ i, a i • A12 (F := F)
          ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) =
          A12 (F := F) (a i • ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V)) := by
        intro i
        rw [map_smul]
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      rw [← map_sum, hcoel']
    have hB : ∑ i, b i •
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) = (l : V) :=
      hcoel.symm
    rw [hA, hB]
  rw [hsum] at hz
  have hA0 : A12 (F := F) (l' : V) = 0 := by
    have hneg : A12 (F := F) (l' : V) = -(l : V) := eq_neg_of_add_eq_zero_left hz
    have hmemL : A12 (F := F) (l' : V) ∈ Lf (F := F) (V := V) := by
      rw [hneg]
      exact Lf.neg_mem l.2
    have hmemR : A12 (F := F) (l' : V) ∈ Rf (F := F) (V := V) :=
      (LinearMap.mem_range (f := A12 (F := F) (V := V))).mpr ⟨(l' : V), rfl⟩
    have hmem : A12 (F := F) (l' : V) ∈
        Rf (F := F) (V := V) ⊓ Lf (F := F) (V := V) := ⟨hmemR, hmemL⟩
    rw [Rf_inf_Lf, Submodule.mem_bot] at hmem
    exact hmem
  have hl0 : (l : V) = 0 := by
    rw [hA0, zero_add] at hz
    exact hz
  have hl'0 : l' = 0 := by
    have hmemK : (l' : V) ∈ Kf (F := F) (V := V) := by
      rw [mem_Kf]
      constructor
      · exact mem_V2f.mp (Lf_le_V2f l'.2)
      · exact hA0
    have hmem : (l' : V) ∈ Kf (F := F) (V := V) ⊓ Lf (F := F) (V := V) :=
      ⟨hmemK, l'.2⟩
    rw [Kf_inf_Lf, Submodule.mem_bot] at hmem
    apply Subtype.ext
    exact hmem
  have hliL : LinearIndependent F
      (fun i => ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V)) :=
    (bL (F := F) (V := V)).linearIndependent.map'
      (Lf (F := F) (V := V)).subtype
      (Submodule.ker_subtype (Lf (F := F) (V := V)))
  have ha0 : ∀ i, a i = 0 := by
    apply (Fintype.linearIndependent_iff.mp hliL) a
    rw [← hcoel', hl'0]
    exact Submodule.coe_zero
  have hb0 : ∀ i, b i = 0 := by
    apply (Fintype.linearIndependent_iff.mp hliL) b
    rw [← hcoel]
    exact hl0
  funext i
  have hp : h i = a i • parr F + b i • pe2 F := P_eq_smul (F := F) (h i)
  rw [hp, ha0 i, hb0 i]
  simp only [zero_smul, add_zero]
  rfl

/-- The assembled map is zero only on zero data. -/
lemma Ψ_eq_zero [Module.Finite F V]
    {f : Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F}
    {g : Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F}
    {h : Fin (Module.finrank F (Lf (F := F) (V := V))) → P F}
    (hx : Ψ (F := F) (V := V) (f, g, h) = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 := by
  rw [Ψ_apply] at hx
  have hm : ΨS1 (F := F) (V := V) f ∈ Mf (F := F) (V := V) := ΨS1_mem f
  have hk : ΨS2 (F := F) (V := V) g ∈ Kf (F := F) (V := V) := ΨS2_mem g
  have hw : ΨP (F := F) (V := V) h ∈ Wf (F := F) (V := V) := ΨP_mem h
  rw [Wf, Submodule.mem_sup] at hw
  obtain ⟨r, hr, l, hl, hrl⟩ := hw
  have hsum : (ΨS1 (F := F) (V := V) f + r) +
      (ΨS2 (F := F) (V := V) g + l) = 0 := by
    have hx' : ΨS1 (F := F) (V := V) f +
        (ΨS2 (F := F) (V := V) g + (r + l)) = 0 := by
      rw [hrl]
      exact hx
    calc (ΨS1 (F := F) (V := V) f + r) +
          (ΨS2 (F := F) (V := V) g + l)
        = ΨS1 (F := F) (V := V) f +
            (ΨS2 (F := F) (V := V) g + (r + l)) := by abel
      _ = 0 := hx'
  have h1mem : ΨS1 (F := F) (V := V) f + r ∈ V1f (F := F) (V := V) :=
    V1f.add_mem (Mf_le_V1f hm) (Rf_le_V1f hr)
  have h2mem : ΨS2 (F := F) (V := V) g + l ∈ V2f (F := F) (V := V) :=
    V2f.add_mem (Kf_le_V2f hk) (Lf_le_V2f hl)
  have hboth := eq_zero_of_mem_V1f_of_mem_V2f h1mem h2mem hsum
  have h10 : ΨS1 (F := F) (V := V) f + r = 0 := hboth.1
  have h20 : ΨS2 (F := F) (V := V) g + l = 0 := hboth.2
  have hΨS1R : ΨS1 (F := F) (V := V) f ∈ Rf (F := F) (V := V) := by
    have hneg : ΨS1 (F := F) (V := V) f = -r := eq_neg_of_add_eq_zero_left h10
    rw [hneg]
    exact Rf.neg_mem hr
  have hΨS1_0 : ΨS1 (F := F) (V := V) f = 0 := by
    have hmem : ΨS1 (F := F) (V := V) f ∈
        Rf (F := F) (V := V) ⊓ Mf (F := F) (V := V) := ⟨hΨS1R, hm⟩
    rw [Rf_inf_Mf, Submodule.mem_bot] at hmem
    exact hmem
  have hr0 : r = 0 := by
    rw [hΨS1_0, zero_add] at h10
    exact h10
  have hΨS2L : ΨS2 (F := F) (V := V) g ∈ Lf (F := F) (V := V) := by
    have hneg : ΨS2 (F := F) (V := V) g = -l := eq_neg_of_add_eq_zero_left h20
    rw [hneg]
    exact Lf.neg_mem hl
  have hΨS2_0 : ΨS2 (F := F) (V := V) g = 0 := by
    have hmem : ΨS2 (F := F) (V := V) g ∈
        Kf (F := F) (V := V) ⊓ Lf (F := F) (V := V) := ⟨hk, hΨS2L⟩
    rw [Kf_inf_Lf, Submodule.mem_bot] at hmem
    exact hmem
  have hl0 : l = 0 := by
    rw [hΨS2_0, zero_add] at h20
    exact h20
  have hΨP_0 : ΨP (F := F) (V := V) h = 0 := by
    rw [← hrl, hr0, hl0, add_zero]
  exact ⟨ΨS1_eq_zero hΨS1_0, ΨS2_eq_zero hΨS2_0, ΨP_eq_zero hΨP_0⟩

/-- The assembled map is injective. -/
lemma Ψ_injective [Module.Finite F V] : Function.Injective (Ψ (F := F) (V := V)) := by
  intro x y hxy
  obtain ⟨f, g, h⟩ := x
  obtain ⟨f', g', h'⟩ := y
  have hz : Ψ (F := F) (V := V) (f - f', g - g', h - h') = 0 := by
    have hsub : (f - f', g - g', h - h') =
        (f, g, h) - (f', g', h') := rfl
    have hlin : Ψ (F := F) (V := V) ((f, g, h) - (f', g', h')) =
        Ψ (F := F) (V := V) (f, g, h) -
          Ψ (F := F) (V := V) (f', g', h') :=
      (Ψ (F := F) (V := V)).map_sub (f, g, h) (f', g', h')
    rw [hsub, hlin, hxy, sub_self]
  obtain ⟨hf, hg, hh⟩ := Ψ_eq_zero hz
  have hfe : f = f' := sub_eq_zero.mp hf
  have hge : g = g' := sub_eq_zero.mp hg
  have hhe : h = h' := sub_eq_zero.mp hh
  rw [hfe, hge, hhe]

/-- The assembled map is surjective. -/
lemma Ψ_surjective [Module.Finite F V] : Function.Surjective (Ψ (F := F) (V := V)) := by
  intro v
  have hv1 : E1 (F := F) v ∈ V1f (F := F) (V := V) := by
    rw [mem_V1f]
    exact E1_idem_apply v
  have hv2 : E2 (F := F) v ∈ V2f (F := F) (V := V) := by
    rw [mem_V2f]
    exact E2_idem_apply v
  have h1 : E1 (F := F) v ∈ Rf (F := F) (V := V) ⊔ Mf (F := F) (V := V) := by
    rw [Rf_sup_Mf]
    exact hv1
  rw [Submodule.mem_sup] at h1
  obtain ⟨r, hr, m, hm, hrm⟩ := h1
  have h2 : E2 (F := F) v ∈ Kf (F := F) (V := V) ⊔ Lf (F := F) (V := V) := by
    rw [Kf_sup_Lf]
    exact hv2
  rw [Submodule.mem_sup] at h2
  obtain ⟨k, hk, l, hl, hkl⟩ := h2
  obtain ⟨l', hl'⟩ := A12LMap_surjective (F := F) (V := V) ⟨r, hr⟩
  have hAl' : A12 (F := F) (l' : V) = r := congrArg Subtype.val hl'
  let mS : Mf (F := F) (V := V) := ⟨m, hm⟩
  let kS : Kf (F := F) (V := V) := ⟨k, hk⟩
  let lS : Lf (F := F) (V := V) := ⟨l, hl⟩
  let f : Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F :=
    fun i => (bM (F := F) (V := V)).repr mS i • s1gen F
  let g : Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F :=
    fun i => (bK (F := F) (V := V)).repr kS i • s2gen F
  let hP : Fin (Module.finrank F (Lf (F := F) (V := V))) → P F :=
    fun i => (bL (F := F) (V := V)).repr l' i • parr F +
      (bL (F := F) (V := V)).repr lS i • pe2 F
  have hΨS1 : ΨS1 (F := F) (V := V) f = m := by
    change (∑ i, φS1 (F := F) (V := V)
      ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
      (bM (F := F) (V := V) i).2 (f i)) = m
    have hterm : ∀ i, φS1 (F := F) (V := V)
        ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
        (bM (F := F) (V := V) i).2 (f i) =
        (bM (F := F) (V := V)).repr mS i •
          ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V) := by
      intro i
      change φS1 (F := F) (V := V)
        ((bM (F := F) (V := V) i : Mf (F := F) (V := V)) : V)
        (bM (F := F) (V := V) i).2
        ((bM (F := F) (V := V)).repr mS i • s1gen F) = _
      exact φS1_smul_s1gen _ _ _
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact basis_sum_repr_coe (F := F) (V := V) (S := Mf (F := F) (V := V))
      (bM (F := F) (V := V)) mS
  have hΨS2 : ΨS2 (F := F) (V := V) g = k := by
    change (∑ i, φS2 (F := F) (V := V)
      ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
      (bK (F := F) (V := V) i).2 (g i)) = k
    have hterm : ∀ i, φS2 (F := F) (V := V)
        ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
        (bK (F := F) (V := V) i).2 (g i) =
        (bK (F := F) (V := V)).repr kS i •
          ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V) := by
      intro i
      change φS2 (F := F) (V := V)
        ((bK (F := F) (V := V) i : Kf (F := F) (V := V)) : V)
        (bK (F := F) (V := V) i).2
        ((bK (F := F) (V := V)).repr kS i • s2gen F) = _
      exact φS2_smul_s2gen _ _ _
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact basis_sum_repr_coe (F := F) (V := V) (S := Kf (F := F) (V := V))
      (bK (F := F) (V := V)) kS
  have hcoel' : (l' : V) =
      ∑ i, (bL (F := F) (V := V)).repr l' i •
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) :=
    (basis_sum_repr_coe (F := F) (V := V) (S := Lf (F := F) (V := V))
      (bL (F := F) (V := V)) l').symm
  have hcoelS : (lS : V) =
      ∑ i, (bL (F := F) (V := V)).repr lS i •
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) :=
    (basis_sum_repr_coe (F := F) (V := V) (S := Lf (F := F) (V := V))
      (bL (F := F) (V := V)) lS).symm
  have hΨP : ΨP (F := F) (V := V) hP = r + l := by
    change (∑ i, actP (F := F) (V := V)
      ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (hP i)) = r + l
    have hterm : ∀ i, actP (F := F) (V := V)
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) (hP i) =
        (bL (F := F) (V := V)).repr l' i •
          A12 (F := F) ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) +
        (bL (F := F) (V := V)).repr lS i •
          ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) := by
      intro i
      change actP (F := F) (V := V)
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V)
        ((bL (F := F) (V := V)).repr l' i • parr F +
          (bL (F := F) (V := V)).repr lS i • pe2 F) = _
      exact actP_combo _ (bL (F := F) (V := V) i).2 _ _
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    have hA : ∑ i, (bL (F := F) (V := V)).repr l' i •
        A12 (F := F) ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) = r := by
      have h1 : ∀ i, (bL (F := F) (V := V)).repr l' i •
          A12 (F := F) ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) =
          A12 (F := F) ((bL (F := F) (V := V)).repr l' i •
            ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V)) := by
        intro i
        rw [map_smul]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← map_sum, ← hcoel', hAl']
    have hB : ∑ i, (bL (F := F) (V := V)).repr lS i •
        ((bL (F := F) (V := V) i : Lf (F := F) (V := V)) : V) = l :=
      hcoelS.symm
    rw [hA, hB]
  refine ⟨(f, g, hP), ?_⟩
  rw [Ψ_apply, hΨS1, hΨS2, hΨP]
  have hv_eq : v = (r + m) + (k + l) := by
    rw [hrm, hkl]
    exact (E1_add_E2 (F := F) v).symm
  rw [hv_eq]
  abel

/-- The decomposition of a finite-dimensional `T_2(F)`-module. -/
theorem exists_t2_equiv_prod [Module.Finite F V] :
    Nonempty (V ≃ₗ[T2 F]
      ((Fin (Module.finrank F (Mf (F := F) (V := V))) → S1 F) ×
       (Fin (Module.finrank F (Kf (F := F) (V := V))) → S2 F) ×
       (Fin (Module.finrank F (Lf (F := F) (V := V))) → P F))) :=
  ⟨(LinearEquiv.ofBijective (Ψ (F := F) (V := V))
    ⟨Ψ_injective, Ψ_surjective⟩).symm⟩

end Construction

/-! ## Coordinates of the matrix units -/

section UnitCoordinates

variable {F : Type*} [Field F]

/-- The `(0,0)`-coordinate of `e1 = E_11` is `1`. -/
lemma e1_coord00 : ((e1 (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
  change (Matrix.single (0 : Fin 2) 0 (1 : F)) 0 0 = 1
  rw [Matrix.single_apply]
  simp only [and_self, ite_true]

/-- The `(1,1)`-coordinate of `e1 = E_11` is `0`. -/
lemma e1_coord11 : ((e1 (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
  change (Matrix.single (0 : Fin 2) 0 (1 : F)) 1 1 = 0
  rw [Matrix.single_apply, ite_eq_right]
  intro h
  exact Fin.zero_ne_one h.1

/-- The `(0,0)`-coordinate of `e2 = E_22` is `0`. -/
lemma e2_coord00 : ((e2 (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
  change (Matrix.single (1 : Fin 2) 1 (1 : F)) 0 0 = 0
  rw [Matrix.single_apply, ite_eq_right]
  intro h
  exact Fin.zero_ne_one h.1.symm

/-- The `(1,1)`-coordinate of `e2 = E_22` is `1`. -/
lemma e2_coord11 : ((e2 (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
  change (Matrix.single (1 : Fin 2) 1 (1 : F)) 1 1 = 1
  rw [Matrix.single_apply]
  simp only [and_self, ite_true]

/-- The `(0,0)`-coordinate of `arr = E_12` is `0`. -/
lemma arr_coord00 : ((arr (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
  change (Matrix.single (0 : Fin 2) 1 (1 : F)) 0 0 = 0
  rw [Matrix.single_apply, ite_eq_right]
  intro h
  exact Fin.zero_ne_one h.2.symm

/-- The `(1,1)`-coordinate of `arr = E_12` is `0`. -/
lemma arr_coord11 : ((arr (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
  change (Matrix.single (0 : Fin 2) 1 (1 : F)) 1 1 = 0
  rw [Matrix.single_apply, ite_eq_right]
  intro h
  exact Fin.zero_ne_one h.1

end UnitCoordinates

/-! ## Nontriviality of the three models -/

section ModelNontrivial

variable {F : Type*} [Field F]

/-- The generator `s1gen` of `S_1` is nonzero. -/
lemma s1gen_ne_zero : s1gen F ≠ 0 := by
  intro h
  have h' : Submodule.Quotient.mk (1 : T2 F) = 0 := h
  have hmem : (1 : T2 F) ∈ J1 F := (Submodule.Quotient.mk_eq_zero (J1 F)).mp h'
  change ((1 : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 at hmem
  rw [one_T2_00] at hmem
  exact one_ne_zero hmem

/-- The generator `s2gen` of `S_2` is nonzero. -/
lemma s2gen_ne_zero : s2gen F ≠ 0 := by
  intro h
  have h' : Submodule.Quotient.mk (1 : T2 F) = 0 := h
  have hmem : (1 : T2 F) ∈ J2 F := (Submodule.Quotient.mk_eq_zero (J2 F)).mp h'
  change ((1 : T2 F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 at hmem
  rw [one_T2_11] at hmem
  exact one_ne_zero hmem

/-- The vector `parr` of `P` is nonzero. -/
lemma parr_ne_zero : parr F ≠ 0 := by
  intro h
  have h' : (parr F).1 = (0 : T2 F) := congrArg Subtype.val h
  have hcoord : ((parr F).1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    rw [h']
    exact Matrix.zero_apply 0 1
  rw [parr_coord01] at hcoord
  exact one_ne_zero hcoord

/-- `S_1` is a nontrivial `T_2(F)`-module. -/
instance nontrivial_S1 : Nontrivial (S1 F) :=
  ⟨s1gen F, 0, s1gen_ne_zero⟩

/-- `S_2` is a nontrivial `T_2(F)`-module. -/
instance nontrivial_S2 : Nontrivial (S2 F) :=
  ⟨s2gen F, 0, s2gen_ne_zero⟩

/-- `P` is a nontrivial `T_2(F)`-module. -/
instance nontrivial_P : Nontrivial (P F) :=
  ⟨parr F, 0, parr_ne_zero⟩

end ModelNontrivial

/-! ## Dimensions of the three models -/

section ModelDimensions

variable {F : Type*} [Field F]

/-- `S_1` is one-dimensional over `F`. -/
lemma finrank_S1 : Module.finrank F (S1 F) = 1 := by
  rw [← (F_equiv_S1 F).finrank_eq]
  exact Module.finrank_self F

/-- `S_2` is one-dimensional over `F`. -/
lemma finrank_S2 : Module.finrank F (S2 F) = 1 := by
  rw [← (F_equiv_S2 F).finrank_eq]
  exact Module.finrank_self F

/-- The `E_12`-coordinate map on `P`. -/
def pCoord01 (F : Type*) [Field F] : P F →ₗ[F] F where
  toFun p := (p.1 : T2 F).1 0 1
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro c x
    rfl

/-- The `E_22`-coordinate map on `P`. -/
def pCoord11 (F : Type*) [Field F] : P F →ₗ[F] F where
  toFun p := (p.1 : T2 F).1 1 1
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro c x
    rfl

/-- The value of the `E_12`-coordinate map at `parr` is `1`. -/
lemma pCoord01_parr : pCoord01 F (parr F) = 1 := by
  unfold pCoord01
  exact parr_coord01

/-- The value of the `E_12`-coordinate map at `pe2` is `0`. -/
lemma pCoord01_pe2 : pCoord01 F (pe2 F) = 0 := by
  unfold pCoord01
  exact pe2_coord01

/-- The value of the `E_22`-coordinate map at `parr` is `0`. -/
lemma pCoord11_parr : pCoord11 F (parr F) = 0 := by
  unfold pCoord11
  exact parr_coord11

/-- The value of the `E_22`-coordinate map at `pe2` is `1`. -/
lemma pCoord11_pe2 : pCoord11 F (pe2 F) = 1 := by
  unfold pCoord11
  exact pe2_coord11

/-- `pCoord01` of a combination of `parr` and `pe2` reads off the first coefficient. -/
lemma pCoord01_combo (a b : F) : pCoord01 F (a • parr F + b • pe2 F) = a := by
  rw [map_add, map_smul, map_smul, pCoord01_parr, pCoord01_pe2, smul_zero,
    smul_eq_mul, mul_one, add_zero]

/-- `pCoord11` of a combination of `parr` and `pe2` reads off the second coefficient. -/
lemma pCoord11_combo (a b : F) : pCoord11 F (a • parr F + b • pe2 F) = b := by
  rw [map_add, map_smul, map_smul, pCoord11_parr, pCoord11_pe2, smul_zero,
    smul_eq_mul, mul_one, zero_add]

/-- The linear equivalence `P ≃ F × F` given by the two matrix coordinates. -/
noncomputable def pEquivProd (F : Type*) [Field F] : P F ≃ₗ[F] F × F where
  toFun := fun p => (pCoord01 F p, pCoord11 F p)
  invFun := fun ab => ab.1 • parr F + ab.2 • pe2 F
  map_add' := by
    intro x y
    exact Prod.ext (map_add (pCoord01 F) x y) (map_add (pCoord11 F) x y)
  map_smul' := by
    intro c x
    exact Prod.ext (map_smul (pCoord01 F) c x) (map_smul (pCoord11 F) c x)
  left_inv := by
    intro p
    have h := P_eq_smul (F := F) p
    exact h.symm
  right_inv := by
    intro ab
    obtain ⟨a, b⟩ := ab
    exact Prod.ext (pCoord01_combo a b) (pCoord11_combo a b)

/-- `P` is two-dimensional over `F`. -/
lemma finrank_P : Module.finrank F (P F) = 2 := by
  rw [(pEquivProd F).finrank_eq, Module.finrank_prod, Module.finrank_self F]

end ModelDimensions



section Indecomposable

variable {F : Type*} [Field F]

/-- The `E_12`-coordinate of `s1gen`, `s2gen` etc. are definitional. -/
lemma pCoord01_apply (p : P F) :
    pCoord01 F p = ((p.1 : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 1 := rfl

/-- The `E_22`-coordinate of an element of `P` is definitional. -/
lemma pCoord11_apply (p : P F) :
    pCoord11 F p = ((p.1 : T2 F) : Matrix (Fin 2) (Fin 2) F) 1 1 := rfl

/-- The `(0,1)`-coordinate of `e2 = E_22` is `0`. -/
lemma e2_coord01 : ((e2 (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
  change (Matrix.single (1 : Fin 2) 1 (1 : F)) 0 1 = 0
  rw [Matrix.single_apply, ite_eq_right]
  intro h
  exact Fin.zero_ne_one h.1.symm

/-- The `(0,1)`-coordinate of `arr = E_12` is `1`. -/
lemma arr_coord01 : ((arr (F := F) : T2 F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 1 :=
  parr_coord01

/-- A `T_2(F)`-module `M` is indecomposable if it is nonzero and every direct
product decomposition `M ≃ M₁ × M₂` has a trivial factor. -/
def IsIndecompT2 (F : Type*) [Field F] (M : Type*) [AddCommGroup M] [Module (T2 F) M] : Prop :=
  Nontrivial M ∧
    ∀ (M₁ M₂ : Type*) [AddCommGroup M₁] [Module (T2 F) M₁]
      [AddCommGroup M₂] [Module (T2 F) M₂],
      Nonempty (M ≃ₗ[T2 F] M₁ × M₂) → Subsingleton M₁ ∨ Subsingleton M₂

/-- A `T_2(F)`-submodule of a module with compatible `F`-structure is closed
under multiplication by scalars from `F`. -/
lemma submodule_f_smul_mem {M : Type*} [AddCommGroup M] [Module F M] [Module (T2 F) M]
    [IsScalarTower F (T2 F) M] (U : Submodule (T2 F) M) (c : F) {x : M} (hx : x ∈ U) :
    c • x ∈ U := by
  have h : c • x = (algebraMap F (T2 F) c) • x := (algebraMap_smul_eq (F := F) c x).symm
  rw [h]
  exact U.smul_mem (algebraMap F (T2 F) c) hx

/-- If every nonzero `T_2(F)`-submodule of `M` contains a fixed nonzero vector `z`,
then `M` is indecomposable: a product decomposition would exhibit two nonzero
submodules both containing `z`. -/
lemma isIndecompT2_of_submodule_mem {M : Type*} [AddCommGroup M] [Module (T2 F) M]
    (hnt : Nontrivial M) (z : M) (hz : z ≠ 0)
    (hsub : ∀ U : Submodule (T2 F) M, U ≠ ⊥ → z ∈ U) :
    IsIndecompT2 F M := by
  refine ⟨hnt, ?_⟩
  intro M₁ M₂ _ _ _ _ hE
  obtain ⟨e⟩ := hE
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  let U₁ : Submodule (T2 F) M :=
    { carrier := {p | (e p).2 = 0}
      add_mem' := by
        intro x y hx hy
        change (e (x + y)).2 = 0
        rw [map_add]
        change (e x).2 + (e y).2 = 0
        rw [hx, hy, add_zero]
      zero_mem' := by
        change (e 0).2 = 0
        rw [map_zero]
        rfl
      smul_mem' := by
        intro a x hx
        change (e (a • x)).2 = 0
        rw [map_smul]
        change a • (e x).2 = 0
        rw [hx, smul_zero] }
  let U₂ : Submodule (T2 F) M :=
    { carrier := {p | (e p).1 = 0}
      add_mem' := by
        intro x y hx hy
        change (e (x + y)).1 = 0
        rw [map_add]
        change (e x).1 + (e y).1 = 0
        rw [hx, hy, add_zero]
      zero_mem' := by
        change (e 0).1 = 0
        rw [map_zero]
        rfl
      smul_mem' := by
        intro a x hx
        change (e (a • x)).1 = 0
        rw [map_smul]
        change a • (e x).1 = 0
        rw [hx, smul_zero] }
  have hU₁ : U₁ ≠ ⊥ := by
    intro hbot
    apply h1
    have hzero : ∀ x : M₁, x = 0 := by
      intro x
      have hmem : e.symm (x, 0) ∈ U₁ := by
        change (e (e.symm (x, 0))).2 = 0
        rw [e.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      have h1' : e (e.symm (x, 0)) = e 0 := congrArg e hmem
      rw [e.apply_symm_apply, map_zero] at h1'
      exact congrArg Prod.fst h1'
    exact ⟨fun a b => by rw [hzero a, hzero b]⟩
  have hU₂ : U₂ ≠ ⊥ := by
    intro hbot
    apply h2
    have hzero : ∀ y : M₂, y = 0 := by
      intro y
      have hmem : e.symm (0, y) ∈ U₂ := by
        change (e (e.symm (0, y))).1 = 0
        rw [e.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      have h2' : e (e.symm (0, y)) = e 0 := congrArg e hmem
      rw [e.apply_symm_apply, map_zero] at h2'
      exact congrArg Prod.snd h2'
    exact ⟨fun a b => by rw [hzero a, hzero b]⟩
  have hz1 : (e z).2 = 0 := hsub U₁ hU₁
  have hz2 : (e z).1 = 0 := hsub U₂ hU₂
  have hz0 : e z = 0 := Prod.ext hz2 hz1
  have hz00 : e z = e 0 := by rw [hz0, map_zero]
  exact hz (e.injective hz00)

/-- Every nonzero `T_2(F)`-submodule of `S_1` contains the generator `s1gen`. -/
lemma S1_submodule_mem_s1gen (U : Submodule (T2 F) (S1 F)) (hU : U ≠ ⊥) : s1gen F ∈ U := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU
  obtain ⟨c, rfl⟩ := S1_eq_smul_gen (F := F) u
  have hc : c ≠ 0 := by
    intro hc0
    exact hu0 (by rw [hc0, zero_smul])
  have hmem : (algebraMap F (T2 F) c⁻¹) • (c • s1gen F) ∈ U :=
    U.smul_mem (algebraMap F (T2 F) c⁻¹) hu
  rw [algebraMap_smul_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  exact hmem

/-- Every nonzero `T_2(F)`-submodule of `S_2` contains the generator `s2gen`. -/
lemma S2_submodule_mem_s2gen (U : Submodule (T2 F) (S2 F)) (hU : U ≠ ⊥) : s2gen F ∈ U := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU
  obtain ⟨c, rfl⟩ := S2_eq_smul_gen (F := F) u
  have hc : c ≠ 0 := by
    intro hc0
    exact hu0 (by rw [hc0, zero_smul])
  have hmem : (algebraMap F (T2 F) c⁻¹) • (c • s2gen F) ∈ U :=
    U.smul_mem (algebraMap F (T2 F) c⁻¹) hu
  rw [algebraMap_smul_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  exact hmem

/-- Every nonzero `T_2(F)`-submodule of `P` contains `parr`. -/
lemma P_submodule_mem_parr (U : Submodule (T2 F) (P F)) (hU : U ≠ ⊥) : parr F ∈ U := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU
  set a := pCoord01 F u with ha_def
  set b := pCoord11 F u with hb_def
  have hrep : u = a • parr F + b • pe2 F := P_eq_smul (F := F) u
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha0
      apply hu0
      rw [hrep, ha0, hb, zero_smul, zero_smul, add_zero]
    have hparr : parr F = a⁻¹ • u := by
      rw [hrep, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, hb, mul_zero,
        zero_smul, one_smul, add_zero]
    rw [hparr]
    exact submodule_f_smul_mem (F := F) (M := P F) U a⁻¹ hu
  · have hcoord01 : pCoord01 F ((e2 (F := F)) • u) = 0 := by
      rw [pCoord01_apply, P_smul_01 (F := F) (e2 (F := F)) u, e2_coord00, e2_coord01]
      simp only [zero_mul, add_zero]
    have hcoord11 : pCoord11 F ((e2 (F := F)) • u) = b := by
      rw [pCoord11_apply, P_smul_11 (F := F) (e2 (F := F)) u, e2_coord11, one_mul]
      rw [hb_def]
      exact (pCoord11_apply u).symm
    have hE2mem : (e2 (F := F)) • u ∈ U := U.smul_mem (e2 (F := F)) hu
    have hE2eq : (e2 (F := F)) • u = b • pe2 F := by
      have h := P_eq_smul (F := F) ((e2 (F := F)) • u)
      rw [← pCoord01_apply ((e2 (F := F)) • u), ← pCoord11_apply ((e2 (F := F)) • u),
        hcoord01, hcoord11] at h
      rw [h, zero_smul, zero_add]
    have hpe2 : pe2 F ∈ U := by
      have hmem : b⁻¹ • ((e2 (F := F)) • u) ∈ U :=
        submodule_f_smul_mem (F := F) (M := P F) U b⁻¹ hE2mem
      rw [hE2eq, smul_smul, inv_mul_cancel₀ hb, one_smul] at hmem
      exact hmem
    have harr_eq : (arr (F := F)) • pe2 F = parr F := by
      have h01 : pCoord01 F ((arr (F := F)) • pe2 F) = 1 := by
        rw [pCoord01_apply, P_smul_01 (F := F) (arr (F := F)) (pe2 F), arr_coord00,
          arr_coord01, pe2_coord01, pe2_coord11]
        simp only [zero_mul, one_mul, zero_add]
      have h11 : pCoord11 F ((arr (F := F)) • pe2 F) = 0 := by
        rw [pCoord11_apply, P_smul_11 (F := F) (arr (F := F)) (pe2 F), arr_coord11,
          pe2_coord11]
        simp only [zero_mul]
      have h := P_eq_smul (F := F) ((arr (F := F)) • pe2 F)
      rw [← pCoord01_apply ((arr (F := F)) • pe2 F),
        ← pCoord11_apply ((arr (F := F)) • pe2 F), h01, h11] at h
      rw [h, one_smul, zero_smul, add_zero]
    have hmem : (arr (F := F)) • pe2 F ∈ U := U.smul_mem (arr (F := F)) hpe2
    rwa [harr_eq] at hmem

/-- `S_1` is an indecomposable `T_2(F)`-module. -/
theorem indecomp_S1 : IsIndecompT2 F (S1 F) :=
  isIndecompT2_of_submodule_mem nontrivial_S1 (s1gen F) s1gen_ne_zero
    (fun U hU => S1_submodule_mem_s1gen U hU)

/-- `S_2` is an indecomposable `T_2(F)`-module. -/
theorem indecomp_S2 : IsIndecompT2 F (S2 F) :=
  isIndecompT2_of_submodule_mem nontrivial_S2 (s2gen F) s2gen_ne_zero
    (fun U hU => S2_submodule_mem_s2gen U hU)

/-- `P` is an indecomposable `T_2(F)`-module. -/
theorem indecomp_P : IsIndecompT2 F (P F) :=
  isIndecompT2_of_submodule_mem nontrivial_P (parr F) parr_ne_zero
    (fun U hU => P_submodule_mem_parr U hU)

/-- `1 ≠ 2` in `ℕ`. -/
lemma one_ne_two_nat : (1 : ℕ) ≠ 2 := by
  intro h
  exact Nat.zero_ne_one (Nat.succ.inj h)

/-- `S_1` and `P` are not isomorphic because they have different dimensions. -/
theorem not_iso_S1_P : ¬ Nonempty (S1 F ≃ₗ[T2 F] P F) := by
  rintro ⟨e⟩
  let eF : S1 F ≃ₗ[F] P F :=
    { toFun := fun x => e x
      invFun := fun y => e.symm y
      left_inv := fun x => e.left_inv x
      right_inv := fun y => e.right_inv y
      map_add' := fun x y => map_add e x y
      map_smul' := fun c x => by
        rw [← algebraMap_smul_eq (F := F) c x]
        show e ((algebraMap F (T2 F) c) • x) = c • e x
        rw [← algebraMap_smul_eq (F := F) c (e x)]
        exact map_smul e (algebraMap F (T2 F) c) x }
  have h := eF.finrank_eq
  rw [finrank_S1, finrank_P] at h
  exact one_ne_two_nat h

/-- `S_2` and `P` are not isomorphic because they have different dimensions. -/
theorem not_iso_S2_P : ¬ Nonempty (S2 F ≃ₗ[T2 F] P F) := by
  rintro ⟨e⟩
  let eF : S2 F ≃ₗ[F] P F :=
    { toFun := fun x => e x
      invFun := fun y => e.symm y
      left_inv := fun x => e.left_inv x
      right_inv := fun y => e.right_inv y
      map_add' := fun x y => map_add e x y
      map_smul' := fun c x => by
        rw [← algebraMap_smul_eq (F := F) c x]
        show e ((algebraMap F (T2 F) c) • x) = c • e x
        rw [← algebraMap_smul_eq (F := F) c (e x)]
        exact map_smul e (algebraMap F (T2 F) c) x }
  have h := eF.finrank_eq
  rw [finrank_S2, finrank_P] at h
  exact one_ne_two_nat h

/-- `S_1` and `S_2` are not isomorphic: `e1` acts as the identity on `S_1` and
as zero on `S_2`. -/
theorem not_iso_S1_S2 : ¬ Nonempty (S1 F ≃ₗ[T2 F] S2 F) := by
  rintro ⟨e⟩
  have h1 : (e1 (F := F)) • s1gen F = s1gen F := by
    rw [S1_smul_gen (F := F) (e1 (F := F)), e1_coord00, one_smul]
  have h2 : (e1 (F := F)) • (e (s1gen F)) = 0 := by
    rw [S2_smul (F := F) (e1 (F := F)), e1_coord11, zero_smul]
  have h3 : e (s1gen F) = 0 := by
    have h := e.map_smul (e1 (F := F)) (s1gen F)
    rw [h1, h2] at h
    exact h
  have h4 : e (s1gen F) = e 0 := by rw [h3, map_zero]
  exact s1gen_ne_zero (e.injective h4)

end Indecomposable


/-! ## Classification of the finite-dimensional indecomposable modules -/

section ThreeIndecomposables

variable {F : Type*} [Field F]

/-- Reindex a family of module vectors along an equivalence of index types. -/
private noncomputable def arrowCongrEquiv {ι ι' : Type*} (e : ι ≃ ι')
    (M : Type*) [AddCommGroup M] [Module (T2 F) M] :
    (ι → M) ≃ₗ[T2 F] (ι' → M) where
  toFun f i := f (e.symm i)
  invFun g i := g (e i)
  map_add' f g := by
    funext i
    rfl
  map_smul' a f := by
    funext i
    rfl
  left_inv f := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv g := by
    funext i
    simp only [Equiv.apply_symm_apply]

/-- `Fin (m+1) → M` is linearly equivalent to `M × (Fin m → M)`. -/
private noncomputable def finArrowSuccEquiv (M : Type*) [AddCommGroup M]
    [Module (T2 F) M] (m : ℕ) :
    (Fin (m + 1) → M) ≃ₗ[T2 F] M × (Fin m → M) := by
  let eFin : Fin (m + 1) ≃ Fin 1 ⊕ Fin m :=
    (finCongr (Nat.add_comm m 1)).trans finSumFinEquiv.symm
  exact (arrowCongrEquiv eFin M).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin m) (T2 F) M).trans
      (LinearEquiv.prodCongr (LinearEquiv.funUnique (Fin 1) (T2 F) M)
        (LinearEquiv.refl (T2 F) (Fin m → M))))

/-- `Fin 1 → M` is linearly equivalent to `M`. -/
private noncomputable def finArrowOneEquiv (M : Type*) [AddCommGroup M]
    [Module (T2 F) M] : (Fin 1 → M) ≃ₗ[T2 F] M :=
  LinearEquiv.funUnique (Fin 1) (T2 F) M

/-- `Fin 0 → M` is a subsingleton. -/
private lemma finArrowZeroSubsingleton (M : Type*) : Subsingleton (Fin 0 → M) := by
  constructor
  intro f g
  funext i
  exact Fin.elim0 i

/-- If `M` is nontrivial and `0 < n`, then `Fin n → M` is nontrivial. -/
private lemma finArrowNontrivial (M : Type*) [AddCommGroup M] [Nontrivial M]
    {n : ℕ} (hn : 0 < n) : Nontrivial (Fin n → M) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨z, hz⟩ := exists_ne (0 : M)
  refine ⟨(0 : Fin (n' + 1) → M), (fun _ => z), ?_⟩
  intro h
  have h0 : (0 : M) = z := congrFun h ⟨0, Nat.succ_pos n'⟩
  exact hz h0.symm

/-- A product with a subsingleton right factor is equivalent to the left factor. -/
private noncomputable def prodSubsingletonRightEquiv (M N : Type*)
    [AddCommGroup M] [Module (T2 F) M] [AddCommGroup N] [Module (T2 F) N]
    [Subsingleton N] : (M × N) ≃ₗ[T2 F] M where
  toFun x := x.1
  invFun m := (m, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
  left_inv x := by
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
  right_inv m := rfl

/-- A product with a subsingleton left factor is equivalent to the right factor. -/
private noncomputable def prodSubsingletonLeftEquiv (M N : Type*)
    [AddCommGroup M] [Module (T2 F) M] [AddCommGroup N] [Module (T2 F) N]
    [Subsingleton M] : (M × N) ≃ₗ[T2 F] N where
  toFun x := x.2
  invFun n := (0, n)
  map_add' x y := rfl
  map_smul' a x := rfl
  left_inv x := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv n := rfl

/-- A product of two subsingletons is a subsingleton. -/
private lemma subsingleton_prod_of_subsingleton {M N : Type*}
    [Subsingleton M] [Subsingleton N] : Subsingleton (M × N) := by
  constructor
  intro x y
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- A product with a nontrivial left factor is nontrivial. -/
private lemma nontrivial_prod_left {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Nontrivial M] : Nontrivial (M × N) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact ⟨(x, 0), (y, 0), fun h => hxy (congrArg Prod.fst h)⟩

/-- A product with a nontrivial right factor is nontrivial. -/
private lemma nontrivial_prod_right {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Nontrivial N] : Nontrivial (M × N) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne N
  exact ⟨(0, x), (0, y), fun h => hxy (congrArg Prod.snd h)⟩

/-- A nontrivial type cannot be a subsingleton. -/
private lemma false_of_subsingleton_nontrivial {M : Type*} [Nontrivial M]
    (h : Subsingleton M) : False := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  haveI := h
  exact hxy (Subsingleton.elim x y)

/-- Classification for a fixed explicit decomposition: if `V` is
indecomposable and `V ≃ S_1^a × S_2^b × P^c`, then `V` is isomorphic to one of
`S_1`, `S_2`, `P`. -/
private theorem indecomp_classification_of_decomp.{u, v} {F : Type u}
    [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    [Module (T2 F) V] [IsScalarTower F (T2 F) V]
    (hV : IsIndecompT2.{u, v, u, u} F V) {a b c : ℕ}
    (e : V ≃ₗ[T2 F]
      (Fin a → S1 F) × (Fin b → S2 F) × (Fin c → P F)) :
    Nonempty (V ≃ₗ[T2 F] S1 F) ∨ Nonempty (V ≃ₗ[T2 F] S2 F) ∨
      Nonempty (V ≃ₗ[T2 F] P F) := by
  classical
  by_cases hc0 : c = 0
  · -- `Z = Fin c → P` is a subsingleton and can be dropped.
    haveI hZsub : Subsingleton (Fin c → P F) := by
      rw [hc0]
      exact finArrowZeroSubsingleton (P F)
    let eXY : V ≃ₗ[T2 F]
        (Fin a → S1 F) × (Fin b → S2 F) :=
      e.trans ((LinearEquiv.refl (T2 F) (Fin a → S1 F)).prodCongr
        (prodSubsingletonRightEquiv (Fin b → S2 F) (Fin c → P F)))
    by_cases ha0 : a = 0
    · -- `X` is a subsingleton; only `Y` remains.
      haveI hXsub : Subsingleton (Fin a → S1 F) := by
        rw [ha0]
        exact finArrowZeroSubsingleton (S1 F)
      by_cases hb0 : b = 0
      · -- All factors are subsingletons, contradicting nontriviality of `V`.
        exfalso
        haveI hYsub : Subsingleton (Fin b → S2 F) := by
          rw [hb0]
          exact finArrowZeroSubsingleton (S2 F)
        haveI hXYsub : Subsingleton
            ((Fin a → S1 F) × (Fin b → S2 F)) :=
          subsingleton_prod_of_subsingleton
        haveI hVnt : Nontrivial V := hV.1
        obtain ⟨v0, v1, hv⟩ := exists_pair_ne V
        have heq : eXY v0 = eXY v1 := Subsingleton.elim _ _
        exact hv (eXY.injective heq)
      · -- `Y` is nontrivial.
        have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        haveI hYnt : Nontrivial (Fin b → S2 F) :=
          finArrowNontrivial (S2 F) hbpos
        let eY : V ≃ₗ[T2 F] (Fin b → S2 F) :=
          eXY.trans (prodSubsingletonLeftEquiv
            (Fin a → S1 F) (Fin b → S2 F))
        by_cases hb1 : b = 1
        · right
          left
          have hYone : (Fin b → S2 F) ≃ₗ[T2 F] S2 F :=
            (arrowCongrEquiv (finCongr hb1) (S2 F)).trans
              (finArrowOneEquiv (S2 F))
          exact ⟨eY.trans hYone⟩
        · exfalso
          have hb2 : 2 ≤ b := by
            have hle : 1 ≤ b := Nat.succ_le_of_lt hbpos
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm hb1))
          obtain ⟨b', hbeq⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hb2))
          have hb'pos : 0 < b' := by
            by_contra hb'0
            have hb'zero : b' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hb'0)
            apply hb1
            rw [hbeq, hb'zero]
          let Ysplit : (Fin b → S2 F) ≃ₗ[T2 F]
              S2 F × (Fin b' → S2 F) :=
            (arrowCongrEquiv (finCongr hbeq) (S2 F)).trans
              (finArrowSuccEquiv (S2 F) b')
          haveI hMnt : Nontrivial (S2 F) := nontrivial_S2
          haveI hTail : Nontrivial (Fin b' → S2 F) :=
            finArrowNontrivial (S2 F) hb'pos
          rcases hV.2 (S2 F) (Fin b' → S2 F)
              ⟨eY.trans Ysplit⟩ with h | h
          · exact false_of_subsingleton_nontrivial h
          · exact false_of_subsingleton_nontrivial h
    · -- `X` is nontrivial.
      have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      haveI hXnt : Nontrivial (Fin a → S1 F) :=
        finArrowNontrivial (S1 F) hapos
      by_cases hb0 : b = 0
      · -- Only `X` remains.
        haveI hYsub : Subsingleton (Fin b → S2 F) := by
          rw [hb0]
          exact finArrowZeroSubsingleton (S2 F)
        let eX : V ≃ₗ[T2 F] (Fin a → S1 F) :=
          eXY.trans (prodSubsingletonRightEquiv
            (Fin a → S1 F) (Fin b → S2 F))
        by_cases ha1 : a = 1
        · left
          have hXone : (Fin a → S1 F) ≃ₗ[T2 F] S1 F :=
            (arrowCongrEquiv (finCongr ha1) (S1 F)).trans
              (finArrowOneEquiv (S1 F))
          exact ⟨eX.trans hXone⟩
        · exfalso
          have ha2 : 2 ≤ a := by
            have hle : 1 ≤ a := Nat.succ_le_of_lt hapos
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm ha1))
          obtain ⟨a', haeq⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two ha2))
          have ha'pos : 0 < a' := by
            by_contra ha'0
            have ha'zero : a' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp ha'0)
            apply ha1
            rw [haeq, ha'zero]
          let Xsplit : (Fin a → S1 F) ≃ₗ[T2 F]
              S1 F × (Fin a' → S1 F) :=
            (arrowCongrEquiv (finCongr haeq) (S1 F)).trans
              (finArrowSuccEquiv (S1 F) a')
          haveI hMnt : Nontrivial (S1 F) := nontrivial_S1
          haveI hTail : Nontrivial (Fin a' → S1 F) :=
            finArrowNontrivial (S1 F) ha'pos
          rcases hV.2 (S1 F) (Fin a' → S1 F)
              ⟨eX.trans Xsplit⟩ with h | h
          · exact false_of_subsingleton_nontrivial h
          · exact false_of_subsingleton_nontrivial h
      · -- Both `X` and `Y` are nontrivial.
        exfalso
        have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        haveI hYnt : Nontrivial (Fin b → S2 F) :=
          finArrowNontrivial (S2 F) hbpos
        rcases hV.2 (Fin a → S1 F) (Fin b → S2 F)
            ⟨eXY⟩ with h | h
        · exact false_of_subsingleton_nontrivial h
        · exact false_of_subsingleton_nontrivial h
  · -- `Z = Fin c → P` is nontrivial.
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    haveI hZnt : Nontrivial (Fin c → P F) :=
      finArrowNontrivial (P F) hcpos
    by_cases hab : a = 0 ∧ b = 0
    · -- Both `X` and `Y` are subsingletons; only `Z` remains.
      haveI hXsub : Subsingleton (Fin a → S1 F) := by
        rw [hab.1]
        exact finArrowZeroSubsingleton (S1 F)
      haveI hYsub : Subsingleton (Fin b → S2 F) := by
        rw [hab.2]
        exact finArrowZeroSubsingleton (S2 F)
      haveI hXYsub : Subsingleton
          ((Fin a → S1 F) × (Fin b → S2 F)) :=
        subsingleton_prod_of_subsingleton
      let eZ : V ≃ₗ[T2 F] (Fin c → P F) :=
        e.trans ((prodSubsingletonLeftEquiv (Fin a → S1 F)
            ((Fin b → S2 F) × (Fin c → P F))).trans
          (prodSubsingletonLeftEquiv (Fin b → S2 F) (Fin c → P F)))
      by_cases hc1 : c = 1
      · right
        right
        have hZone : (Fin c → P F) ≃ₗ[T2 F] P F :=
          (arrowCongrEquiv (finCongr hc1) (P F)).trans
            (finArrowOneEquiv (P F))
        exact ⟨eZ.trans hZone⟩
      · exfalso
        have hc2 : 2 ≤ c := by
          have hle : 1 ≤ c := Nat.succ_le_of_lt hcpos
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm hc1))
        obtain ⟨c', hceq⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hc2))
        have hc'pos : 0 < c' := by
          by_contra hc'0
          have hc'zero : c' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hc'0)
          apply hc1
          rw [hceq, hc'zero]
        let Zsplit : (Fin c → P F) ≃ₗ[T2 F]
            P F × (Fin c' → P F) :=
          (arrowCongrEquiv (finCongr hceq) (P F)).trans
            (finArrowSuccEquiv (P F) c')
        haveI hMnt : Nontrivial (P F) := nontrivial_P
        haveI hTail : Nontrivial (Fin c' → P F) :=
          finArrowNontrivial (P F) hc'pos
        rcases hV.2 (P F) (Fin c' → P F)
            ⟨eZ.trans Zsplit⟩ with h | h
        · exact false_of_subsingleton_nontrivial h
        · exact false_of_subsingleton_nontrivial h
    · -- At least one of `a`, `b` is positive.
      exfalso
      by_cases ha0 : a = 0
      · -- Then `b > 0`; drop the subsingleton `X` and split `Y × Z`.
        have hb0 : b ≠ 0 := fun hb => hab ⟨ha0, hb⟩
        have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        haveI hXsub : Subsingleton (Fin a → S1 F) := by
          rw [ha0]
          exact finArrowZeroSubsingleton (S1 F)
        let eBC : V ≃ₗ[T2 F]
            (Fin b → S2 F) × (Fin c → P F) :=
          e.trans (prodSubsingletonLeftEquiv (Fin a → S1 F)
            ((Fin b → S2 F) × (Fin c → P F)))
        haveI hYnt : Nontrivial (Fin b → S2 F) :=
          finArrowNontrivial (S2 F) hbpos
        rcases hV.2 (Fin b → S2 F) (Fin c → P F) ⟨eBC⟩ with h | h
        · exact false_of_subsingleton_nontrivial h
        · exact false_of_subsingleton_nontrivial h
      · -- `a > 0`, so `A` is nontrivial, and so is `B × C` (via `Z`).
        have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        haveI hXnt : Nontrivial (Fin a → S1 F) :=
          finArrowNontrivial (S1 F) hapos
        haveI hYZnt : Nontrivial
            ((Fin b → S2 F) × (Fin c → P F)) :=
          nontrivial_prod_right (M := Fin b → S2 F) (N := Fin c → P F)
        rcases hV.2 (Fin a → S1 F)
            ((Fin b → S2 F) × (Fin c → P F)) ⟨e⟩ with h | h
        · exact false_of_subsingleton_nontrivial h
        · exact false_of_subsingleton_nontrivial h

/-- Every finite-dimensional indecomposable `T_2(F)`-module is isomorphic to
`S_1`, `S_2` or `P`. -/
theorem indecomp_classification.{u, v} {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module (T2 F) V]
    [IsScalarTower F (T2 F) V] [FiniteDimensional F V]
    (hV : IsIndecompT2.{u, v, u, u} F V) :
    Nonempty (V ≃ₗ[T2 F] S1 F) ∨ Nonempty (V ≃ₗ[T2 F] S2 F) ∨
      Nonempty (V ≃ₗ[T2 F] P F) := by
  obtain ⟨e⟩ := exists_t2_equiv_prod (F := F) (V := V)
  exact indecomp_classification_of_decomp hV e

end ThreeIndecomposables

end ZadT2
end Zpd

/-! ## Paper-facing wrappers for `cor:matrix-cycle-modules` (i) -/

namespace Zpd
namespace PaperZadModules

/-- Corollary `cor:matrix-cycle-modules` (i), indecomposable classification:
`S_1`, `S_2` and `P` are indecomposable and pairwise non-isomorphic, and every
finite-dimensional indecomposable `T_2(F)`-module is isomorphic to one of them. -/
theorem paper_cor_matrix_cycle_t2_indecomposables.{u, v} {F : Type u} [Field F]
    {V : Type v} [AddCommGroup V] [Module F V] [Module (ZadT2.T2 F) V]
    [IsScalarTower F (ZadT2.T2 F) V] [FiniteDimensional F V] :
    ZadT2.IsIndecompT2.{u, u, u, u} F (ZadT2.S1 F) ∧
      ZadT2.IsIndecompT2.{u, u, u, u} F (ZadT2.S2 F) ∧
      ZadT2.IsIndecompT2.{u, u, u, u} F (ZadT2.P F) ∧
      (¬ Nonempty (ZadT2.S1 F ≃ₗ[ZadT2.T2 F] ZadT2.S2 F)) ∧
      (¬ Nonempty (ZadT2.S1 F ≃ₗ[ZadT2.T2 F] ZadT2.P F)) ∧
      (¬ Nonempty (ZadT2.S2 F ≃ₗ[ZadT2.T2 F] ZadT2.P F)) ∧
      (ZadT2.IsIndecompT2.{u, v, u, u} F V →
        Nonempty (V ≃ₗ[ZadT2.T2 F] ZadT2.S1 F) ∨
          Nonempty (V ≃ₗ[ZadT2.T2 F] ZadT2.S2 F) ∨
          Nonempty (V ≃ₗ[ZadT2.T2 F] ZadT2.P F)) :=
  ⟨ZadT2.indecomp_S1, ZadT2.indecomp_S2, ZadT2.indecomp_P,
    ZadT2.not_iso_S1_S2, ZadT2.not_iso_S1_P, ZadT2.not_iso_S2_P,
    fun hV => ZadT2.indecomp_classification hV⟩

/-- Corollary `cor:matrix-cycle-modules` (i), decomposition form: every
finite-dimensional `T_2(F)`-module is isomorphic to a product of copies of
`S_1`, `S_2` and `P`. -/
theorem paper_cor_matrix_cycle_t2_decomposition.{u, v} {F : Type u} [Field F]
    {V : Type v} [AddCommGroup V] [Module F V] [Module (ZadT2.T2 F) V]
    [IsScalarTower F (ZadT2.T2 F) V] [FiniteDimensional F V] :
    ∃ (a b c : ℕ), Nonempty (V ≃ₗ[ZadT2.T2 F]
      (Fin a → ZadT2.S1 F) × (Fin b → ZadT2.S2 F) × (Fin c → ZadT2.P F)) := by
  obtain ⟨e⟩ := ZadT2.exists_t2_equiv_prod (F := F) (V := V)
  exact ⟨Module.finrank F (ZadT2.Mf (F := F) (V := V)),
    Module.finrank F (ZadT2.Kf (F := F) (V := V)),
    Module.finrank F (ZadT2.Lf (F := F) (V := V)), ⟨e⟩⟩

end PaperZadModules
end Zpd