import Mathlib
import Research.Zpd.AffineRankFoundation

/-!
# Affine rank avoidance for the monomial algebra `K[t]/(t^5) ⊕ N_2`

This module sets up the concrete matrix model for the paper
`papers/zpd-affine-rank-monomial.tex`.

The algebra `A` has the ordered basis `1, t, ..., t^4, e_1, e_2`, where
`t^i t^j = t^{i+j}` for `i + j ≤ 4` and all products with `e_1, e_2` vanish.
In the ordered bases `(X, L)` and `(Y, R)` of the paper, the multiplication
kernel consists of `7 × 7` matrices whose top-left `5 × 5` block belongs to
the space `K_S` described by equations (2.2), with all border entries free.

No `sorry`, `admit`, new axioms, `unsafe` or `native_decide` are used.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-! ## Ambient matrix spaces and index maps -/

abbrev Mat5 (K : Type*) := Matrix (Fin 5) (Fin 5) K
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K
abbrev Mat52 (K : Type*) := Matrix (Fin 5) (Fin 2) K
abbrev Mat25 (K : Type*) := Matrix (Fin 2) (Fin 5) K
abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- The inclusion of the five `S`-coordinates into the seven basis vectors. -/
def fin5to7 (i : Fin 5) : Fin 7 :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by norm_num : 5 ≤ 7)⟩

/-- The inclusion of the two `N_2`-coordinates into the seven basis vectors. -/
def fin2to7 (i : Fin 2) : Fin 7 :=
  ⟨i.val + 5, by
    have h : i.val + 5 < 2 + 5 := Nat.add_lt_add_right i.isLt 5
    exact h⟩

@[simp] lemma fin5to7_val (i : Fin 5) : (fin5to7 i).val = i.val := rfl
@[simp] lemma fin2to7_val (i : Fin 2) : (fin2to7 i).val = i.val + 5 := rfl

/-- Column index `j+1` in `Fin 5`, used to recover a free coordinate `j : Fin 4`. -/
def colOf4 (j : Fin 4) : Fin 5 :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

@[simp] lemma colOf4_val (j : Fin 4) : (colOf4 j).val = j.val + 1 := rfl
lemma colOf4_ne_zero (j : Fin 4) : colOf4 j ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [colOf4_val, Fin.val_zero] at hv
  exact Nat.succ_ne_zero j.val hv

lemma colOf4_zero : colOf4 (0 : Fin 4) = (1 : Fin 5) := by
  apply Fin.ext
  simp only [colOf4_val, Fin.val_zero, Fin.val_one]
lemma colOf4_one : colOf4 (1 : Fin 4) = (2 : Fin 5) := by
  apply Fin.ext
  simp only [colOf4_val, Fin.val_one, Fin.val_two]
lemma colOf4_two : colOf4 (2 : Fin 4) = (3 : Fin 5) := by
  apply Fin.ext
  simp only [colOf4_val, Fin.val_two]
  norm_num
lemma colOf4_three : colOf4 (3 : Fin 4) = (4 : Fin 5) := by
  apply Fin.ext
  simp only [colOf4_val]
  norm_num

/-- The top-left `5 × 5` block of a `7 × 7` matrix. -/
def topLeftLin (K : Type*) [Field K] : Mat7 K →ₗ[K] Mat5 K where
  toFun M := fun i j => M (fin5to7 i) (fin5to7 j)
  map_add' M N := by
    ext i j
    rfl
  map_smul' a M := by
    ext i j
    rfl

/-- Embedding a `5 × 5` matrix into the top-left block of a `7 × 7` matrix. -/
def emb5 (K : Type*) [Field K] (C : Mat5 K) : Mat7 K :=
  fun i j =>
    if h : i.val < 5 ∧ j.val < 5 then
      C ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else 0

/-- `emb5` as a linear map. -/
def emb5Linear (K : Type*) [Field K] : Mat5 K →ₗ[K] Mat7 K where
  toFun := emb5 K
  map_add' A B := by
    ext i j
    by_cases h : i.val < 5 ∧ j.val < 5
    · simp only [emb5, Matrix.add_apply, dif_pos h]
    · simp only [emb5, Matrix.add_apply, dif_neg h, add_zero]
  map_smul' a A := by
    ext i j
    by_cases h : i.val < 5 ∧ j.val < 5
    · simp only [emb5, Matrix.smul_apply, smul_eq_mul, dif_pos h]
      rfl
    · simp only [emb5, Matrix.smul_apply, smul_eq_mul, dif_neg h, mul_zero]

@[simp] lemma emb5Linear_apply (C : Mat5 K) : emb5Linear K C = emb5 K C := rfl

/-- The top-left block of an embedded matrix is the original matrix. -/
@[simp] lemma topLeft_emb5 (C : Mat5 K) : topLeftLin K (emb5 K C) = C := by
  ext i j
  change emb5 K C (fin5to7 i) (fin5to7 j) = C i j
  have h : (fin5to7 i).val < 5 ∧ (fin5to7 j).val < 5 := by
    simp only [fin5to7_val, i.isLt, j.isLt, and_self]
  simp only [emb5, dif_pos h]
  rfl

lemma emb5_zero (K : Type*) [Field K] : emb5 K 0 = 0 := by
  ext i j
  change emb5 K 0 i j = 0
  by_cases h : i.val < 5 ∧ j.val < 5
  · simp only [emb5, dif_pos h, Matrix.zero_apply]
  · simp only [emb5, dif_neg h, Matrix.zero_apply]

/-- The border subspace `U`: matrices whose top-left `5 × 5` block vanishes. -/
def borderU (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  LinearMap.ker (topLeftLin K)

lemma mem_borderU (M : Mat7 K) :
    M ∈ borderU K ↔ ∀ i j : Fin 5, M (fin5to7 i) (fin5to7 j) = 0 := by
  constructor
  · intro h i j
    have h' : topLeftLin K M = 0 := h
    have := congrFun (congrFun h' i) j
    change M (fin5to7 i) (fin5to7 j) = 0 at this
    exact this
  · intro h
    change topLeftLin K M = 0
    ext i j
    change M (fin5to7 i) (fin5to7 j) = 0
    exact h i j

@[simp] lemma borderU_zero_topLeft {M : Mat7 K} (hM : M ∈ borderU K) :
    topLeftLin K M = 0 := hM

lemma topLeftLin_surjective (K : Type*) [Field K] :
    Function.Surjective (topLeftLin K) := by
  intro C
  exact ⟨emb5 K C, topLeft_emb5 C⟩

/-! ## Dimensions of the basic matrix spaces -/

lemma finrank_Mat5 : Module.finrank K (Mat5 K) = 25 := by
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_Mat7 : Module.finrank K (Mat7 K) = 49 := by
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_fin5_fun : Module.finrank K (Fin 5 → K) = 5 := by
  rw [Module.finrank_fin_fun]

/-- Rank-nullity in the form needed below. -/
lemma finrank_ker_of_surjective {M Y : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (f : M →ₗ[K] Y) (hf : Function.Surjective f) :
    Module.finrank K (LinearMap.ker f) =
      Module.finrank K M - Module.finrank K Y := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr hf
  rw [hr, finrank_top] at h
  have h' : Module.finrank K M = Module.finrank K (LinearMap.ker f) + Module.finrank K Y := by
    rw [← h, add_comm]
  have := Nat.sub_eq_of_eq_add h'
  exact this.symm

lemma finrank_borderU : Module.finrank K (borderU K) = 24 := by
  have h := finrank_ker_of_surjective (K := K) (topLeftLin K) (topLeftLin_surjective K)
  rw [finrank_Mat7, finrank_Mat5] at h
  exact h

/-! ## The kernel block `K_S` and its dimension -/

/-- Convolution map `M ↦ (∑_{i+j=k} M_{ij})_{k=0}^4`. -/
def convL (K : Type*) [Field K] : Mat5 K →ₗ[K] (Fin 5 → K) where
  toFun C k :=
    ∑ i : Fin 5, ∑ j : Fin 5,
      if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0
  map_add' C D := by
    ext k
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j + D i j else 0)
      = (∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0)
      + (∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then D i j else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [add_zero, zero_add]
  map_smul' a C := by
    ext k
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then a * C i j else 0)
      = a * (∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [mul_zero]

/-- The `20`-dimensional space `K_S` of Lemma `lem:kernel-model`. -/
def KSpace (K : Type*) [Field K] : Submodule K (Mat5 K) :=
  LinearMap.ker (convL K)

lemma mem_KSpace (C : Mat5 K) :
    C ∈ KSpace K ↔
      ∀ k : Fin 5,
        (∑ i : Fin 5, ∑ j : Fin 5,
          if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0) = 0 := by
  constructor
  · intro h k
    have h' : convL K C = 0 := h
    have hk := congrFun h' k
    change (∑ i : Fin 5, ∑ j : Fin 5,
      if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0) = 0 at hk
    exact hk
  · intro h
    change convL K C = 0
    ext k
    change (∑ i : Fin 5, ∑ j : Fin 5,
      if (i : ℕ) + (j : ℕ) = (k : ℕ) then C i j else 0) = 0
    exact h k

/-- Pivot matrix: row `0` carries the vector `y`. -/
def pivot5 (K : Type*) [Field K] (y : Fin 5 → K) : Mat5 K :=
  fun i j => if i.val = 0 then y j else 0

lemma convL_pivot5 (y : Fin 5 → K) (k : Fin 5) :
    convL K (pivot5 K y) k = y k := by
  fin_cases k <;>
    simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, pivot5,
      Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num

lemma convL_surjective (K : Type*) [Field K] : Function.Surjective (convL K) := by
  intro y
  exact ⟨pivot5 K y, by ext k; exact convL_pivot5 y k⟩

lemma finrank_KSpace : Module.finrank K (KSpace K) = 20 := by
  have h := finrank_ker_of_surjective (K := K) (convL K) (convL_surjective K)
  rw [finrank_Mat5, finrank_fin5_fun] at h
  exact h

/-! ## The full multiplication kernel `V_K` -/

/-- Structure constants of `K[t]/(t^5) ⊕ N_2` in the basis `1,t,...,t^4,e_1,e_2`. -/
def monomialStruct (K : Type*) [Field K] : StructAlgebra K 7 :=
  ⟨fun i j k =>
    if i.val < 5 ∧ j.val < 5 ∧ k.val < 5 ∧ i.val + j.val = k.val
      then (1 : K) else 0⟩

/-- The multiplication kernel `ker μ_A` in the ordered bases `(X,L)` and `(Y,R)`. -/
def Vmon (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  (monomialStruct K).kerMuMat

lemma sum_struct5 (M : Mat7 K) (k : Fin 5) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * (monomialStruct K).c i j (fin5to7 k))
      = ∑ i : Fin 5, ∑ j : Fin 5,
          if (i : ℕ) + (j : ℕ) = (k : ℕ) then M (fin5to7 i) (fin5to7 j) else 0 := by
  fin_cases k <;>
    simp only [Fin.sum_univ_seven, Fin.sum_univ_five, monomialStruct, fin5to7] <;>
    norm_num

lemma sum_struct_high (M : Mat7 K) (k : Fin 7) (hk : 5 ≤ k.val) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * (monomialStruct K).c i j k) = 0 := by
  simp only [monomialStruct]
  have hc : ∀ i j : Fin 7,
      (if i.val < 5 ∧ j.val < 5 ∧ k.val < 5 ∧ i.val + j.val = k.val
        then (1 : K) else 0) = 0 := by
    intro i j
    have hneg : ¬ (i.val < 5 ∧ j.val < 5 ∧ k.val < 5 ∧ i.val + j.val = k.val) := by
      intro h
      have hk5 : k.val < 5 := h.2.2.1
      exact Nat.not_lt_of_le hk hk5
    simp only [hneg, if_false]
  simp only [hc, mul_zero, Finset.sum_const_zero]

/-- The kernel `Vmon` is exactly the space of matrices whose top-left block lies in `K_S`. -/
lemma mem_Vmon_iff (M : Mat7 K) :
    M ∈ Vmon K ↔ topLeftLin K M ∈ KSpace K := by
  rw [mem_KSpace]
  constructor
  · intro h k
    have hh := (StructAlgebra.mem_kerMuMat (A := monomialStruct K) M).mp h
    have hk := hh (fin5to7 k)
    rw [sum_struct5] at hk
    change (∑ i : Fin 5, ∑ j : Fin 5,
      if (i : ℕ) + (j : ℕ) = (k : ℕ) then M (fin5to7 i) (fin5to7 j) else 0) = 0
    exact hk
  · intro h
    apply (StructAlgebra.mem_kerMuMat (A := monomialStruct K) M).mpr
    intro k
    by_cases hk : k.val < 5
    · let k5 : Fin 5 := ⟨k.val, hk⟩
      have hk_eq : fin5to7 k5 = k := Fin.ext rfl
      rw [← hk_eq, sum_struct5]
      exact h k5
    · have h5 : 5 ≤ k.val := Nat.le_of_not_gt hk
      rw [sum_struct_high M k h5]

lemma emb5_mem_Vmon_iff (C : Mat5 K) : emb5 K C ∈ Vmon K ↔ C ∈ KSpace K := by
  rw [mem_Vmon_iff, topLeft_emb5]

lemma borderU_le_Vmon : borderU K ≤ Vmon K := by
  intro M hM
  rw [mem_Vmon_iff]
  have h0 : topLeftLin K M = 0 := hM
  rw [h0]
  exact (KSpace K).zero_mem

/-- The embedded copy of `K_S` inside `Mat7 K`. -/
def embKSpace (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  (KSpace K).map (emb5Linear K)

lemma emb5Linear_injective : Function.Injective (emb5Linear K) := by
  intro A B hAB
  rw [emb5Linear_apply, emb5Linear_apply] at hAB
  rw [← topLeft_emb5 A, ← topLeft_emb5 B, hAB]

lemma finrank_embKSpace : Module.finrank K (embKSpace K) = 20 := by
  let f : KSpace K →ₗ[K] Mat7 K := (emb5Linear K).comp (KSpace K).subtype
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact emb5Linear_injective hxy
  have hrange : LinearMap.range f = embKSpace K := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨⟨C, hC⟩, rfl⟩
  let e := LinearEquiv.ofInjective f hf_inj
  have hdim := LinearEquiv.finrank_eq e
  rw [hrange] at hdim
  rw [← hdim, finrank_KSpace]

lemma Vmon_eq_sup : Vmon K = embKSpace K ⊔ borderU K := by
  ext M
  constructor
  · intro hM
    have hC : topLeftLin K M ∈ KSpace K := (mem_Vmon_iff M).mp hM
    have hmem : emb5 K (topLeftLin K M) ∈ embKSpace K := by
      refine ⟨topLeftLin K M, hC, ?_⟩
      rw [emb5Linear_apply]
    have hdiff : M - emb5 K (topLeftLin K M) ∈ borderU K := by
      change topLeftLin K (M - emb5 K (topLeftLin K M)) = 0
      rw [map_sub, topLeft_emb5, sub_self]
    have hsum : emb5 K (topLeftLin K M) + (M - emb5 K (topLeftLin K M)) = M := by
      abel
    rw [← hsum]
    exact Submodule.add_mem_sup hmem hdiff
  · intro hM
    have hle : embKSpace K ⊔ borderU K ≤ Vmon K := by
      refine sup_le ?_ borderU_le_Vmon
      rintro _ ⟨C, hC, rfl⟩
      rw [emb5Linear_apply, emb5_mem_Vmon_iff]
      exact hC
    exact hle hM

lemma embKSpace_inf_borderU : embKSpace K ⊓ borderU K = ⊥ := by
  apply le_antisymm
  · intro M hM
    rcases hM.1 with ⟨C, hC, rfl⟩
    have hb : emb5 K C ∈ borderU K := hM.2
    have h0 : topLeftLin K (emb5 K C) = 0 := hb
    rw [topLeft_emb5] at h0
    rw [h0, emb5Linear_apply, emb5_zero]
    exact (⊥ : Submodule K (Mat7 K)).zero_mem
  · exact bot_le

lemma finrank_Vmon : Module.finrank K (Vmon K) = 44 := by
  rw [Vmon_eq_sup]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (embKSpace K) (borderU K)
  rw [embKSpace_inf_borderU, finrank_bot, add_zero, finrank_embKSpace, finrank_borderU] at hsup
  exact hsup

/-! ## Free coordinates of `K_S` in characteristic two -/

/-- A single basis matrix of the free-coordinate model: a unit at `(i, colOf4 j)`
together with the compensating first-column unit at `(i+j+1, 0)` when that row
exists. -/
def freeBasis (K : Type*) [Field K] (i : Fin 5) (j : Fin 4) : Mat5 K :=
  Matrix.single i (colOf4 j) (1 : K) +
    if h : i.val + j.val + 1 < 5 then
      Matrix.single ⟨i.val + j.val + 1, h⟩ 0 (1 : K)
    else 0

/-- Entry formula for `freeBasis`. -/
lemma freeBasis_apply (i : Fin 5) (j : Fin 4) (r c : Fin 5) :
    freeBasis K i j r c =
      (if i = r ∧ colOf4 j = c then (1 : K) else 0) +
        if h : i.val + j.val + 1 < 5 then
          (if (⟨i.val + j.val + 1, h⟩ : Fin 5) = r ∧ (0 : Fin 5) = c
            then (1 : K) else 0)
        else 0 := by
  rw [freeBasis]
  by_cases h : i.val + j.val + 1 < 5
  · rw [dif_pos h]
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    rw [dif_pos h]
    try rfl
  · rw [dif_neg h]
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply, add_zero]
    rw [dif_neg h]
    rw [add_zero]
    try rfl

/-- Entry formula for `freeBasis` in a free column. -/
lemma freeBasis_apply_free (i : Fin 5) (j : Fin 4) (r : Fin 5) (j0 : Fin 4) :
    freeBasis K i j r (colOf4 j0) = if i = r ∧ j = j0 then (1 : K) else 0 := by
  rw [freeBasis_apply]
  have hcol : (0 : Fin 5) ≠ colOf4 j0 := (colOf4_ne_zero j0).symm
  have hsecond : (if h : i.val + j.val + 1 < 5 then
        (if (⟨i.val + j.val + 1, h⟩ : Fin 5) = r ∧ (0 : Fin 5) = colOf4 j0
          then (1 : K) else 0)
      else 0) = 0 := by
    by_cases h : i.val + j.val + 1 < 5
    · rw [dif_pos h]
      rw [if_neg]
      intro hc
      exact hcol hc.2
    · rw [dif_neg h]
  rw [hsecond, add_zero]
  have hcoliff : (colOf4 j = colOf4 j0) ↔ (j = j0) := by
    constructor
    · intro h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only [colOf4_val] at hv
      exact Nat.succ.inj hv
    · intro h
      rw [h]
  have hiff : (i = r ∧ colOf4 j = colOf4 j0) ↔ (i = r ∧ j = j0) := by
    constructor
    · intro h; exact ⟨h.1, hcoliff.mp h.2⟩
    · intro h; exact ⟨h.1, hcoliff.mpr h.2⟩
  by_cases hh : i = r ∧ j = j0
  · have hh' : i = r ∧ colOf4 j = colOf4 j0 := hiff.mpr hh
    rw [if_pos hh, if_pos hh']
  · have hh' : ¬ (i = r ∧ colOf4 j = colOf4 j0) := fun h => hh (hiff.mp h)
    rw [if_neg hh, if_neg hh']

/-- Entry formula for `freeBasis` in the first column. -/
lemma freeBasis_apply_first (i : Fin 5) (j : Fin 4) (r : Fin 5) :
    freeBasis K i j r 0 =
      if h : i.val + j.val + 1 < 5 then
        (if (⟨i.val + j.val + 1, h⟩ : Fin 5) = r then (1 : K) else 0)
      else 0 := by
  rw [freeBasis_apply]
  have hcol : colOf4 j ≠ (0 : Fin 5) := colOf4_ne_zero j
  have hfirst : (if i = r ∧ colOf4 j = (0 : Fin 5) then (1 : K) else 0) = 0 := by
    simp only [hcol, and_false, if_false]
  rw [hfirst, zero_add]
  by_cases h : i.val + j.val + 1 < 5
  · rw [dif_pos h, dif_pos h]
    simp only [eq_self_iff_true, and_true]
  · rw [dif_neg h, dif_neg h]

/-- The matrix represented by the twenty free entries `c_{ij}` (`0 ≤ i ≤ 4`,
`1 ≤ j ≤ 4`) using the first-column formulas (2.3). -/
def freeMat (K : Type*) [Field K] (f : Fin 5 → Fin 4 → K) : Mat5 K :=
  ∑ i : Fin 5, ∑ j : Fin 4, f i j • freeBasis K i j

/-- Evaluation of `convL` on a coordinate matrix. -/
lemma convL_single (a b : Fin 5) (c : K) (k : Fin 5) :
    convL K (Matrix.single a b c) k =
      if (a : ℕ) + (b : ℕ) = (k : ℕ) then c else 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hk : (a : ℕ) + (b : ℕ) = (k : ℕ)
      · simp only [hk, ite_true, eq_self_iff_true, and_self]
      · simp only [hk, ite_false]
    · intro j _ hjb
      have hbj : b ≠ j := fun h => hjb h.symm
      by_cases h2 : (a : ℕ) + (j : ℕ) = (k : ℕ)
      · simp only [h2, ite_true, eq_self_iff_true, true_and, hbj, ite_false]
      · simp only [h2, ite_false]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    have hai : a ≠ i := fun h => hia h.symm
    apply Finset.sum_eq_zero
    intro j _
    have hcond : ¬ (a = i ∧ b = j) := fun h => hai h.1
    by_cases h3 : (i : ℕ) + (j : ℕ) = (k : ℕ)
    · simp only [h3, ite_true, hcond, ite_false]
    · simp only [h3, ite_false]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Each basis matrix lies in `K_S` in characteristic two. -/
lemma freeBasis_mem_KSpace [CharP K 2] (i : Fin 5) (j : Fin 4) :
    freeBasis K i j ∈ KSpace K := by
  have htwelve : (1 : K) + (1 : K) = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have htwo : (1 : K) + (1 : K) = (2 : K) := by norm_num
    rw [htwo, h2]
  rw [KSpace, LinearMap.mem_ker]
  ext k
  unfold freeBasis
  rw [map_add]
  change convL K (Matrix.single i (colOf4 j) (1 : K)) k +
      convL K (if h : i.val + j.val + 1 < 5 then
        Matrix.single ⟨i.val + j.val + 1, h⟩ 0 (1 : K) else 0) k = 0
  rw [convL_single]
  have hdiag : (i : ℕ) + (colOf4 j : ℕ) = i.val + j.val + 1 := by
    simp only [colOf4_val]
    rfl
  by_cases h : i.val + j.val + 1 < 5
  · rw [dif_pos h, convL_single]
    have hk1 : ((i : ℕ) + (colOf4 j : ℕ) = (k : ℕ)) ↔
        (i.val + j.val + 1 = (k : ℕ)) := by rw [hdiag]
    have hk2 : (((⟨i.val + j.val + 1, h⟩ : Fin 5) : ℕ) + ((0 : Fin 5) : ℕ) = (k : ℕ)) ↔
        (i.val + j.val + 1 = (k : ℕ)) := by
      simp only [Fin.val_mk, Fin.val_zero, Nat.add_zero]
    by_cases hk : i.val + j.val + 1 = (k : ℕ)
    · rw [if_pos (hk1.mpr hk), if_pos (hk2.mpr hk), htwelve]
    · rw [if_neg (fun hc => hk (hk1.mp hc)),
        if_neg (fun hc => hk (hk2.mp hc)), add_zero]
  · rw [dif_neg h, map_zero, Pi.zero_apply, add_zero]
    apply if_neg
    intro hc
    apply h
    have hc' : i.val + j.val + 1 = (k : ℕ) := hdiag ▸ hc
    rw [hc']
    exact k.isLt

/-- Evaluation of `freeMat` at a free coordinate. -/
lemma freeMat_free_entry (f : Fin 5 → Fin 4 → K) (i : Fin 5) (j : Fin 4) :
    freeMat K f i (colOf4 j) = f i j := by
  simp only [freeMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    freeBasis_apply_free]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [eq_self_iff_true, and_self, ite_true, mul_one]
    · intro b _ hbj
      simp only [eq_self_iff_true, true_and]
      rw [if_neg hbj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    have hne : ¬ (a = i ∧ b = j) := fun h => hai h.1
    rw [if_neg hne, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma freeMat_apply_first (f : Fin 5 → Fin 4 → K) (r : Fin 5) :
    freeMat K f r 0 =
      ∑ a : Fin 5, ∑ b : Fin 4, f a b *
        (if h : a.val + b.val + 1 < 5 then
          (if (⟨a.val + b.val + 1, h⟩ : Fin 5) = r then (1 : K) else 0)
        else 0) := by
  simp only [freeMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    freeBasis_apply_first]

/-- The first column of `freeMat` has the five formulas of (2.3). -/
lemma freeMat_first_col_zero (f : Fin 5 → Fin 4 → K) : freeMat K f 0 0 = 0 := by
  rw [freeMat_apply_first]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

lemma freeMat_first_col_one (f : Fin 5 → Fin 4 → K) : freeMat K f 1 0 = f 0 0 := by
  rw [freeMat_apply_first]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

lemma freeMat_first_col_two (f : Fin 5 → Fin 4 → K) :
    freeMat K f 2 0 = f 0 1 + f 1 0 := by
  rw [freeMat_apply_first]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

lemma freeMat_first_col_three (f : Fin 5 → Fin 4 → K) :
    freeMat K f 3 0 = f 0 2 + f 1 1 + f 2 0 := by
  rw [freeMat_apply_first]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

lemma freeMat_first_col_four (f : Fin 5 → Fin 4 → K) :
    freeMat K f 4 0 = f 0 3 + f 1 2 + f 2 1 + f 3 0 := by
  rw [freeMat_apply_first]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

/-- `freeMat` lands in `K_S` in characteristic two. -/
lemma freeMat_mem_KSpace [CharP K 2] (f : Fin 5 → Fin 4 → K) :
    freeMat K f ∈ KSpace K := by
  unfold freeMat
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (freeBasis_mem_KSpace i j)

/-! ## Explicit characteristic-two coordinates -/

lemma add_self_eq_zero_char2 [CharP K 2] (x : K) : x + x = 0 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h : x + x = (2 : K) * x := by ring
  rw [h, htwo, zero_mul]

lemma eq_of_add_eq_zero_char2 [CharP K 2] {a b : K} (h : a + b = 0) : a = b := by
  have hb := add_self_eq_zero_char2 (K := K) b
  calc a = a + (b + b) := by rw [hb, add_zero]
    _ = (a + b) + b := by abel
    _ = b := by rw [h, zero_add]

lemma convL_apply_zero (C : Mat5 K) : convL K C 0 = C 0 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
  norm_num

lemma convL_apply_one (C : Mat5 K) : convL K C 1 = C 0 1 + C 1 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
  norm_num

lemma convL_apply_two (C : Mat5 K) :
    convL K C 2 = C 0 2 + C 1 1 + C 2 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
  norm_num

lemma convL_apply_three (C : Mat5 K) :
    convL K C 3 = C 0 3 + C 1 2 + C 2 1 + C 3 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
  norm_num

lemma convL_apply_four (C : Mat5 K) :
    convL K C 4 = C 0 4 + C 1 3 + C 2 2 + C 3 1 + C 4 0 := by
  simp only [convL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
  norm_num

/-- In characteristic two the five equations of `K_S` are equivalent to the
first-column formulas (2.3). -/
lemma mem_KS_iff_char_two [CharP K 2] (C : Mat5 K) :
    C ∈ KSpace K ↔
      C 0 0 = 0 ∧
      C 1 0 = C 0 1 ∧
      C 2 0 = C 0 2 + C 1 1 ∧
      C 3 0 = C 0 3 + C 1 2 + C 2 1 ∧
      C 4 0 = C 0 4 + C 1 3 + C 2 2 + C 3 1 := by
  rw [mem_KSpace]
  constructor
  · intro h
    have h0 : C 0 0 = 0 := by
      have hc := h 0
      change convL K C 0 = 0 at hc
      rwa [convL_apply_zero] at hc
    have h1 : C 0 1 + C 1 0 = 0 := by
      have hc := h 1
      change convL K C 1 = 0 at hc
      rwa [convL_apply_one] at hc
    have h2 : C 0 2 + C 1 1 + C 2 0 = 0 := by
      have hc := h 2
      change convL K C 2 = 0 at hc
      rwa [convL_apply_two] at hc
    have h3 : C 0 3 + C 1 2 + C 2 1 + C 3 0 = 0 := by
      have hc := h 3
      change convL K C 3 = 0 at hc
      rwa [convL_apply_three] at hc
    have h4 : C 0 4 + C 1 3 + C 2 2 + C 3 1 + C 4 0 = 0 := by
      have hc := h 4
      change convL K C 4 = 0 at hc
      rwa [convL_apply_four] at hc
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · exact (eq_of_add_eq_zero_char2 h1).symm
    · have := eq_of_add_eq_zero_char2 h2
      exact this.symm
    · have := eq_of_add_eq_zero_char2 h3
      exact this.symm
    · have := eq_of_add_eq_zero_char2 h4
      exact this.symm
  · rintro ⟨h0, h10, h20, h30, h40⟩ k
    fin_cases k
    · change convL K C 0 = 0
      rw [convL_apply_zero, h0]
    · change convL K C 1 = 0
      rw [convL_apply_one, h10]
      exact add_self_eq_zero_char2 (C 0 1)
    · change convL K C 2 = 0
      rw [convL_apply_two, h20]
      exact add_self_eq_zero_char2 (C 0 2 + C 1 1)
    · change convL K C 3 = 0
      rw [convL_apply_three, h30]
      exact add_self_eq_zero_char2 (C 0 3 + C 1 2 + C 2 1)
    · change convL K C 4 = 0
      rw [convL_apply_four, h40]
      exact add_self_eq_zero_char2 (C 0 4 + C 1 3 + C 2 2 + C 3 1)

/-- The twenty free entries of a matrix in `K_S`. -/
def freeEntries (C : Mat5 K) : Fin 5 → Fin 4 → K :=
  fun i j => C i (colOf4 j)

/-- Every matrix of `K_S` is recovered from its twenty free entries. -/
lemma freeMat_freeEntries [CharP K 2] {C : Mat5 K} (hC : C ∈ KSpace K) :
    freeMat K (freeEntries C) = C := by
  have hchar := (mem_KS_iff_char_two C).mp hC
  rcases hchar with ⟨h00, h10, h20, h30, h40⟩
  ext i j
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext (by simpa only [Fin.val_zero] using hj)
    rw [hj0]
    fin_cases i
    · change freeMat K (freeEntries C) (0 : Fin 5) 0 = C (0 : Fin 5) 0
      rw [freeMat_first_col_zero]
      exact h00.symm
    · change freeMat K (freeEntries C) (1 : Fin 5) 0 = C (1 : Fin 5) 0
      rw [freeMat_first_col_one]
      change C 0 (colOf4 0) = C 1 0
      rw [colOf4_zero]
      exact h10.symm
    · change freeMat K (freeEntries C) (2 : Fin 5) 0 = C (2 : Fin 5) 0
      rw [freeMat_first_col_two]
      change C 0 (colOf4 1) + C 1 (colOf4 0) = C 2 0
      rw [colOf4_one, colOf4_zero]
      exact h20.symm
    · change freeMat K (freeEntries C) (3 : Fin 5) 0 = C (3 : Fin 5) 0
      rw [freeMat_first_col_three]
      change C 0 (colOf4 2) + C 1 (colOf4 1) + C 2 (colOf4 0) = C 3 0
      rw [colOf4_two, colOf4_one, colOf4_zero]
      exact h30.symm
    · change freeMat K (freeEntries C) (4 : Fin 5) 0 = C (4 : Fin 5) 0
      rw [freeMat_first_col_four]
      change C 0 (colOf4 3) + C 1 (colOf4 2) + C 2 (colOf4 1) + C 3 (colOf4 0) = C 4 0
      rw [colOf4_three, colOf4_two, colOf4_one, colOf4_zero]
      exact h40.symm
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    let j4 : Fin 4 := ⟨j.val - 1, by
      have hjlt := j.isLt
      have h := Nat.sub_add_cancel hjpos
      rw [← h] at hjlt
      exact Nat.lt_of_succ_lt_succ hjlt⟩
    have hj_eq : j = colOf4 j4 := by
      apply Fin.ext
      simp only [colOf4_val, j4]
      exact (Nat.sub_add_cancel hjpos).symm
    rw [hj_eq, freeMat_free_entry]
    rfl

/-! ## Affine fibres and the universal `mValue` reductions -/

/-- The affine fibre `{x ∈ V : φ x = φ p}` realized as an affine subspace of
`Mat7 K`. -/
noncomputable def affineFibre {r : ℕ} (V : Submodule K (Mat7 K))
    (φ : V →ₗ[K] (Fin r → K)) (p : V) : AffineSubspace K (Mat7 K) :=
  AffineSubspace.mk' p.1 ((LinearMap.ker φ).map (Submodule.subtype V))

lemma mem_affineFibre_iff {r : ℕ} {V : Submodule K (Mat7 K)}
    {φ : V →ₗ[K] (Fin r → K)} {p : V} {x : Mat7 K} :
    x ∈ affineFibre V φ p ↔ ∃ hx : x ∈ V, φ ⟨x, hx⟩ = φ p := by
  constructor
  · intro h
    change x -ᵥ p.1 ∈ (LinearMap.ker φ).map (Submodule.subtype V) at h
    rw [Submodule.mem_map] at h
    rcases h with ⟨d, hd, hdx⟩
    change d.1 = x - p.1 at hdx
    have hxeq : x = p.1 + d.1 := by
      rw [hdx]
      abel
    have hx : x ∈ V := by
      rw [hxeq]
      exact V.add_mem p.2 d.2
    refine ⟨hx, ?_⟩
    have hpd : (⟨x, hx⟩ : V) = p + d := Subtype.ext hxeq
    have hd0 : φ d = 0 := hd
    rw [hpd, map_add, hd0, add_zero]
  · rintro ⟨hx, hφ⟩
    change x -ᵥ p.1 ∈ (LinearMap.ker φ).map (Submodule.subtype V)
    let d : V := ⟨x - p.1, V.sub_mem hx p.2⟩
    have hd : d ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      have hsub : φ d = φ ⟨x, hx⟩ - φ p := by
        rw [← map_sub]
        rfl
      rw [hsub, hφ, sub_self]
    refine Submodule.mem_map.mpr ⟨d, hd, ?_⟩
    change d.1 = x -ᵥ p.1
    rfl

lemma finrank_affineFibre_direction {r : ℕ} (V : Submodule K (Mat7 K))
    (φ : V →ₗ[K] (Fin r → K)) (p : V) :
    Module.finrank K (affineFibre V φ p).direction =
      Module.finrank K (LinearMap.ker φ) := by
  unfold affineFibre
  rw [AffineSubspace.direction_mk']
  let g : LinearMap.ker φ →ₗ[K] Mat7 K :=
    (Submodule.subtype V).comp (LinearMap.ker φ).subtype
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hab
  have hrange : LinearMap.range g =
      (LinearMap.ker φ).map (Submodule.subtype V) := by
    ext x
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d.1, d.2, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨⟨d, hd⟩, rfl⟩
  let e := LinearEquiv.ofInjective g hginj
  have hdim := LinearEquiv.finrank_eq e
  rw [hrange] at hdim
  exact hdim.symm

lemma finrank_affineFibre_direction_of_surjective {r : ℕ}
    (V : Submodule K (Mat7 K)) (φ : V →ₗ[K] (Fin r → K)) (p : V)
    (hφ : Function.Surjective φ) :
    Module.finrank K (affineFibre V φ p).direction =
      Module.finrank K V - r := by
  rw [finrank_affineFibre_direction]
  have h := finrank_ker_of_surjective (K := K) φ hφ
  simpa only [Module.finrank_fin_fun] using h

/-- `mValue` is bounded above by the ambient matrix dimension. -/
lemma mValue_bddAbove_mat7 (V : Submodule K (Mat7 K)) :
    ∃ n : ℕ, ∀ a ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat7 K),
      (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
      (↑S : Set (Mat7 K)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank K S.direction = d}, a ≤ n := by
  refine ⟨49, ?_⟩
  intro a ha
  rcases ha with ⟨S, _hSV, _hne, _hav, hdim⟩
  rw [← hdim]
  calc Module.finrank K S.direction
      ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le _
    _ = 49 := finrank_Mat7

/-- An avoiding affine flat of dimension `d` inside `V` gives `d ≤ mValue V`. -/
lemma le_mValue_of_avoiding (V : Submodule K (Mat7 K))
    (S : AffineSubspace K (Mat7 K))
    (hSV : (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)))
    (hne : (↑S : Set (Mat7 K)).Nonempty)
    (hav : AvoidsRankLe2 S) :
    Module.finrank K S.direction ≤ ZpdAffineRank.mValue V := by
  classical
  unfold ZpdAffineRank.mValue
  have hbdd := mValue_bddAbove_mat7 (K := K) V
  rw [Nat.sSup_def hbdd]
  apply Nat.find_spec hbdd
  exact ⟨S, hSV, hne, hav, rfl⟩

/-- Existence of a submodule of any prescribed smaller dimension. -/
lemma exists_submodule_finrank_eq_of_le {M : Type*} [AddCommGroup M]
    [Module K M] [Module.Finite K M] (D : Submodule K M) {r : ℕ}
    (hr : r ≤ Module.finrank K D) :
    ∃ D' : Submodule K M, D' ≤ D ∧ Module.finrank K D' = r := by
  classical
  let b : Module.Basis (Fin (Module.finrank K D)) K D := Module.finBasis K D
  let f : Fin r → Fin (Module.finrank K D) := fun i => ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  let v : Fin r → D := fun i => b (f i)
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hv : (f i).val = (f j).val := congrArg Fin.val hij
    simpa only [f] using hv
  have hliD : LinearIndependent K v := b.linearIndependent.comp f hfinj
  let D' : Submodule K M :=
    Submodule.span K (Set.range (fun i : Fin r => ((v i : D) : M)))
  have hrange : (Set.range (fun i : Fin r => ((v i : D) : M))) =
      Set.range (fun i : Fin r => (v i : M)) := rfl
  have hliM : LinearIndependent K (fun i : Fin r => ((v i : D) : M)) := by
    have h := hliD.map' (Submodule.subtype D) (by
      rw [LinearMap.ker_eq_bot]
      exact Subtype.val_injective)
    exact h
  refine ⟨D', ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  · rw [finrank_span_eq_card hliM]
    simp only [Fintype.card_fin]

/-- Every affine subspace of dimension at least `42` in a `44`-dimensional
matrix space contains an affine flat of dimension `42`. -/
lemma exists_affine_dim42_of_dim_ge (V : Submodule K (Mat7 K))
    (hV : Module.finrank K V = 44)
    (S : AffineSubspace K (Mat7 K))
    (hSV : (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)))
    (hne : (↑S : Set (Mat7 K)).Nonempty)
    (hav : AvoidsRankLe2 S)
    (hdim : 42 ≤ Module.finrank K S.direction) :
    ∃ S' : AffineSubspace K (Mat7 K),
      (↑S' : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
        Module.finrank K S'.direction = 42 ∧ AvoidsRankLe2 S' := by
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨D', hD'le, hD'dim⟩ :=
    exists_submodule_finrank_eq_of_le (K := K) S.direction (r := 42) hdim
  let S' : AffineSubspace K (Mat7 K) := AffineSubspace.mk' p D'
  refine ⟨S', ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ AffineSubspace.mk' p D' := hx
    rw [AffineSubspace.mem_mk'] at hx'
    have hxD' : x -ᵥ p ∈ D' := hx'
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hSV hxS
  · rw [AffineSubspace.direction_mk']
    exact hD'dim
  · intro x hx
    have hx' : x ∈ AffineSubspace.mk' p D' := hx
    rw [AffineSubspace.mem_mk'] at hx'
    have hxD' : x -ᵥ p ∈ D' := hx'
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hav x hxS

/-- A `44`-dimensional space with no avoiding affine flat of dimension `42`
has `mValue ≤ 41`. -/
lemma mValue_le_of_no_dim42 (V : Submodule K (Mat7 K))
    (hV : Module.finrank K V = 44)
    (hno : ∀ S : AffineSubspace K (Mat7 K),
      (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) →
      Module.finrank K S.direction = 42 → ¬ AvoidsRankLe2 S) :
    ZpdAffineRank.mValue V ≤ 41 := by
  classical
  unfold ZpdAffineRank.mValue
  have hbound : ∀ d ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat7 K),
      (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
      (↑S : Set (Mat7 K)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank K S.direction = d}, d ≤ 41 := by
    intro d hd
    by_contra hle
    have h42 : 42 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
    rcases hd with ⟨S, hSV, hne, hav, hdim⟩
    have hdim42 : 42 ≤ Module.finrank K S.direction := by
      rw [hdim]
      exact h42
    obtain ⟨S', hS'V, hS'dim, hav'⟩ :=
      exists_affine_dim42_of_dim_ge V hV S hSV hne hav hdim42
    exact hno S' hS'V hS'dim hav'
  have hbdd : ∃ n : ℕ, ∀ a ∈ {d : ℕ | ∃ S : AffineSubspace K (Mat7 K),
      (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
      (↑S : Set (Mat7 K)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank K S.direction = d}, a ≤ n := ⟨41, hbound⟩
  rw [Nat.sSup_def hbdd]
  exact Nat.find_le hbound
