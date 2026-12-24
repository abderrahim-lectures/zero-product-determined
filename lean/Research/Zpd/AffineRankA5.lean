import Mathlib

open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ZpdAffine.A5

universe u

variable (K : Type u) [Field K]

abbrev Vec7 (K : Type*) := Fin 7 → K
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K
abbrev Mat72 (K : Type*) := Matrix (Fin 7) (Fin 2) K
abbrev Mat75 (K : Type*) := Matrix (Fin 7) (Fin 5) K

/-! ## The model algebra A5 from its structure constants -/

def a5TableNat (i j k : Fin 7) : ℕ :=
  if (j = 0 ∧ i.val ≤ 4 ∧ k = i) ∨
      (i = 5 ∧ j = 1 ∧ k = 2) ∨
      (i = 6 ∧ j = 1 ∧ k = 3) then 1 else 0

def a5Table (K : Type*) [Field K] (i j k : Fin 7) : K :=
  (a5TableNat i j k : K)

noncomputable def a5Mul (x y : Vec7 K) : Vec7 K :=
  fun k => ∑ i : Fin 7, ∑ j : Fin 7, x i * y j * a5Table K i j k

def basisVec (K : Type*) [Field K] (i : Fin 7) : Vec7 K :=
  Pi.single i 1

lemma a5Mul_add_left (x x' y : Vec7 K) :
    a5Mul K (x + x') y = a5Mul K x y + a5Mul K x' y := by
  funext k
  simp [a5Mul, add_mul, Finset.sum_add_distrib]

lemma a5Mul_smul_left (c : K) (x y : Vec7 K) :
    a5Mul K (c • x) y = c • a5Mul K x y := by
  funext k
  simp only [a5Mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring

lemma a5Mul_add_right (x y y' : Vec7 K) :
    a5Mul K x (y + y') = a5Mul K x y + a5Mul K x y' := by
  funext k
  simp [a5Mul, mul_add, add_mul, Finset.sum_add_distrib]

lemma a5Mul_smul_right (c : K) (x y : Vec7 K) :
    a5Mul K x (c • y) = c • a5Mul K x y := by
  funext k
  simp only [a5Mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring

noncomputable def a5MulLeft (x : Vec7 K) : Vec7 K →ₗ[K] Vec7 K where
  toFun := a5Mul K x
  map_add' := a5Mul_add_right K x
  map_smul' c y := a5Mul_smul_right K c x y

noncomputable def a5MulLin : Vec7 K →ₗ[K] Vec7 K →ₗ[K] Vec7 K where
  toFun := a5MulLeft K
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    exact a5Mul_add_left K x x' y
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    exact a5Mul_smul_left K c x y

@[simp] lemma a5MulLin_apply (x y : Vec7 K) : a5MulLin K x y = a5Mul K x y := rfl

def Tvec (K : Type*) [Field K] (i j : Fin 7) : Vec7 K :=
  fun k => a5Table K i j k

lemma a5Mul_single (i j : Fin 7) :
    a5Mul K (basisVec K i) (basisVec K j) = Tvec K i j := by
  funext k
  simp only [a5Mul, Tvec, basisVec, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' hj' hne
      simp [hne]
    · intro h
      simp at h
  · intro i' hi' hne
    simp [hne]
  · intro h
    simp at h

lemma eq_sum_basis (x : Vec7 K) : x = ∑ i : Fin 7, x i • basisVec K i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    have hji : j ≠ i := fun h => hne h.symm
    simp [hji]
  · intro hj
    simp at hj

lemma a5Mul_eq_sum_left (x y : Vec7 K) :
    a5Mul K x y = ∑ i : Fin 7, x i • a5Mul K (basisVec K i) y := by
  conv_lhs => rw [eq_sum_basis K x]
  change a5MulLin K (∑ i : Fin 7, x i • basisVec K i) y = _
  rw [map_sum]
  simp [Finset.sum_apply, map_smul]

lemma a5Mul_eq_sum_right (x y : Vec7 K) :
    a5Mul K x y = ∑ j : Fin 7, y j • a5Mul K x (basisVec K j) := by
  conv_lhs => rw [eq_sum_basis K y]
  change a5MulLin K x (∑ j : Fin 7, y j • basisVec K j) = _
  rw [map_sum]
  simp [map_smul]

lemma a5Mul_expand (x y : Vec7 K) :
    a5Mul K x y = ∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) • Tvec K i j := by
  rw [a5Mul_eq_sum_left]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [a5Mul_eq_sum_right]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [a5Mul_single]
  rw [smul_smul]

/-! ## Matrix-unit representation and associativity -/

def matUnit (K : Type*) [Field K] (i : Fin 7) : Matrix (Fin 5) (Fin 5) K :=
  match i.val with
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 0 1
  | 2 => Matrix.single 2 0 1
  | 3 => Matrix.single 3 0 1
  | 4 => Matrix.single 4 0 1
  | 5 => Matrix.single 2 1 1
  | _ => Matrix.single 3 1 1

noncomputable def reprMatLin : Vec7 K →ₗ[K] Matrix (Fin 5) (Fin 5) K where
  toFun x := ∑ i : Fin 7, x i • matUnit K i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.smul_sum, smul_smul]

def matCoord (K : Type*) [Field K] (i : Fin 7) (M : Matrix (Fin 5) (Fin 5) K) : K :=
  match i.val with
  | 0 => M 0 0
  | 1 => M 1 0
  | 2 => M 2 0
  | 3 => M 3 0
  | 4 => M 4 0
  | 5 => M 2 1
  | _ => M 3 1

lemma matCoord_reprMatLin (i : Fin 7) (x : Vec7 K) :
    matCoord K i (reprMatLin K x) = x i := by
  fin_cases i <;>
    simp [matCoord, reprMatLin, matUnit, Matrix.single, Fin.sum_univ_seven]

lemma reprMatLin_injective : Function.Injective (reprMatLin K) := by
  intro x y hxy
  funext i
  have h := congrArg (matCoord K i) hxy
  simpa [matCoord_reprMatLin] using h

lemma reprMatLin_Tvec (i j : Fin 7) :
    reprMatLin K (Tvec K i j) = matUnit K i * matUnit K j := by
  fin_cases i <;> fin_cases j <;>
    simp [reprMatLin, Tvec, a5Table, a5TableNat, matUnit, Fin.sum_univ_seven]

lemma reprMatLin_a5Mul (x y : Vec7 K) :
    reprMatLin K (a5Mul K x y) = reprMatLin K x * reprMatLin K y := by
  rw [a5Mul_expand]
  simp only [map_sum, map_smul]
  rw [show (∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) • reprMatLin K (Tvec K i j)) =
      (∑ i : Fin 7, x i • matUnit K i) * (∑ j : Fin 7, y j • matUnit K j) from ?_]
  · rfl
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [reprMatLin_Tvec]
  rw [smul_mul_smul]

lemma a5Mul_assoc (x y z : Vec7 K) :
    a5Mul K (a5Mul K x y) z = a5Mul K x (a5Mul K y z) := by
  apply reprMatLin_injective K
  simp only [reprMatLin_a5Mul]
  exact Matrix.mul_assoc (reprMatLin K x) (reprMatLin K y) (reprMatLin K z)

/-! ## The kernel block K5 -/

def K5Param (p : Fin 9 → K) : Mat72 K :=
  Matrix.of fun i j =>
    if j.val = 0 then
      match i.val with
      | 2 => p 0
      | 3 => p 1
      | 5 => p 2
      | 6 => p 3
      | _ => 0
    else
      match i.val with
      | 0 => p 4
      | 1 => p 5
      | 2 => p 6
      | 3 => p 7
      | 4 => p 8
      | 5 => -p 0
      | _ => -p 1

noncomputable def K5ParamLin : (Fin 9 → K) →ₗ[K] Mat72 K where
  toFun := K5Param K
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K5Param] <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K5Param]

@[simp] lemma K5ParamLin_apply (p : Fin 9 → K) :
    K5ParamLin K p = K5Param K p := rfl

noncomputable def K5 : Submodule K (Mat72 K) := LinearMap.range (K5ParamLin K)

def K5Inv (M : Mat72 K) : Fin 9 → K :=
  fun r =>
    match r.val with
    | 0 => M 2 0
    | 1 => M 3 0
    | 2 => M 5 0
    | 3 => M 6 0
    | 4 => M 0 1
    | 5 => M 1 1
    | 6 => M 2 1
    | 7 => M 3 1
    | _ => M 4 1

lemma K5Inv_K5Param (p : Fin 9 → K) : K5Inv K (K5Param K p) = p := by
  funext r
  fin_cases r <;> simp [K5Inv, K5Param]

lemma K5ParamLin_injective : Function.Injective (K5ParamLin K) := by
  intro p q hpq
  change K5Param K p = K5Param K q at hpq
  have h := congrArg (K5Inv K) hpq
  simpa [K5Inv_K5Param] using h

lemma finrank_K5 : Module.finrank K (K5 K) = 9 := by
  have h := LinearMap.finrank_range_of_inj (K5ParamLin_injective K)
  change Module.finrank K (K5 K) = 9
  rw [show K5 K = LinearMap.range (K5ParamLin K) from rfl]
  simpa [Module.finrank_fin_fun] using h

lemma mem_K5_iff_entries (M : Mat72 K) :
    M ∈ K5 K ↔ M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 0 = 0 ∧
      M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 6 1 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    simp [K5Param]
  · intro h
    refine ⟨K5Inv K M, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K5Param, K5Inv]
    all_goals
      first
      | exact h.1.symm
      | exact h.2.1.symm
      | exact h.2.2.1.symm
      | linear_combination -h.2.2.2.1
      | linear_combination -h.2.2.2.2

/-! ## The multiplication map on matrices -/

noncomputable def a5TensorMulLin : Mat7 K →ₗ[K] Vec7 K where
  toFun M := fun k => ∑ i : Fin 7, ∑ j : Fin 7, M i j * a5Table K i j k
  map_add' M N := by
    funext k
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    funext k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring

def topLeftLin : Mat7 K →ₗ[K] Mat72 K where
  toFun M := Matrix.of fun i j => M i ⟨j.val, by omega⟩
  map_add' M N := by ext i j; rfl
  map_smul' c M := by ext i j; rfl

noncomputable def VK5 : Submodule K (Mat7 K) := (K5 K).comap (topLeftLin K)

lemma a5TensorMulLin_zero_coeff (M : Mat7 K) :
    a5TensorMulLin K M 0 = M 0 0 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_one_coeff (M : Mat7 K) :
    a5TensorMulLin K M 1 = M 1 0 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_two_coeff (M : Mat7 K) :
    a5TensorMulLin K M 2 = M 2 0 + M 5 1 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_three_coeff (M : Mat7 K) :
    a5TensorMulLin K M 3 = M 3 0 + M 6 1 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_four_coeff (M : Mat7 K) :
    a5TensorMulLin K M 4 = M 4 0 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_five_coeff (M : Mat7 K) :
    a5TensorMulLin K M 5 = 0 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_six_coeff (M : Mat7 K) :
    a5TensorMulLin K M 6 = 0 := by
  simp [a5TensorMulLin, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5TensorMulLin_apply_eq_zero_iff (M : Mat7 K) :
    a5TensorMulLin K M = 0 ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 0 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 6 1 = 0 := by
  constructor
  · intro hM
    have h0 := congr_fun hM 0
    have h1 := congr_fun hM 1
    have h2 := congr_fun hM 2
    have h3 := congr_fun hM 3
    have h4 := congr_fun hM 4
    rw [a5TensorMulLin_zero_coeff] at h0
    rw [a5TensorMulLin_one_coeff] at h1
    rw [a5TensorMulLin_two_coeff] at h2
    rw [a5TensorMulLin_three_coeff] at h3
    rw [a5TensorMulLin_four_coeff] at h4
    simp at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h4, h2, h3⟩
  · intro h
    funext k
    fin_cases k
    · simpa [a5TensorMulLin_zero_coeff] using h.1
    · simpa [a5TensorMulLin_one_coeff] using h.2.1
    · simpa [a5TensorMulLin_two_coeff] using h.2.2.2.1
    · simpa [a5TensorMulLin_three_coeff] using h.2.2.2.2
    · simpa [a5TensorMulLin_four_coeff] using h.2.2.1
    · simp [a5TensorMulLin_five_coeff]
    · simp [a5TensorMulLin_six_coeff]

lemma mem_VK5_iff (M : Mat7 K) :
    M ∈ VK5 K ↔ M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 0 = 0 ∧
      M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 6 1 = 0 := by
  rw [VK5, Submodule.mem_comap, mem_K5_iff_entries]
  simp [topLeftLin]

lemma ker_a5TensorMulLin_eq_VK5 :
    LinearMap.ker (a5TensorMulLin K) = VK5 K := by
  ext M
  rw [LinearMap.mem_ker, mem_VK5_iff, a5TensorMulLin_apply_eq_zero_iff]


/-! ## Border space U, dim V_K5 = 44 -/

def embed75 : Mat75 K →ₗ[K] Mat7 K where
  toFun C := Matrix.of fun i j =>
    if j.val ≤ 1 then 0 else C i ⟨j.val - 2, by omega⟩
  map_add' C D := by
    ext i j
    by_cases h : j.val ≤ 1 <;> simp [h]
  map_smul' c C := by
    ext i j
    by_cases h : j.val ≤ 1 <;> simp [h]

def borderLin : Mat7 K →ₗ[K] Mat75 K where
  toFun M := Matrix.of fun i j => M i ⟨j.val + 2, by omega⟩
  map_add' M N := by ext i j; rfl
  map_smul' c M := by ext i j; rfl

@[simp] lemma borderLin_apply (M : Mat7 K) (i : Fin 7) (j : Fin 5) :
    borderLin K M i j = M i ⟨j.val + 2, by omega⟩ := rfl

@[simp] lemma embed75_apply (C : Mat75 K) (i : Fin 7) (j : Fin 7) :
    embed75 K C i j = if j.val ≤ 1 then 0 else C i ⟨j.val - 2, by omega⟩ := rfl

@[simp] lemma topLeftLin_apply (M : Mat7 K) (i : Fin 7) (j : Fin 2) :
    topLeftLin K M i j = M i ⟨j.val, by omega⟩ := rfl

lemma topLeftLin_embed75 (C : Mat75 K) :
    topLeftLin K (embed75 K C) = 0 := by
  ext i j
  fin_cases j <;> simp [topLeftLin, embed75]

lemma borderLin_embed75 (C : Mat75 K) :
    borderLin K (embed75 K C) = C := by
  ext i j
  rw [borderLin_apply, embed75_apply]
  have hnot : ¬ j.val + 2 ≤ 1 := by omega
  rw [if_neg hnot]
  have hidx : (⟨(j.val + 2) - 2, by omega⟩ : Fin 5) = j := by
    apply Fin.ext
    simp
  rw [hidx]

lemma embed75_borderLin (M : Mat7 K) (hM : topLeftLin K M = 0) :
    embed75 K (borderLin K M) = M := by
  ext i j
  rw [embed75_apply, borderLin_apply]
  by_cases hj : j.val ≤ 1
  · rw [if_pos hj]
    have hcol := congr_fun (congr_fun hM i) (⟨j.val, by omega⟩ : Fin 2)
    simp only [topLeftLin_apply, Matrix.zero_apply] at hcol
    have hidx : (⟨j.val, by omega⟩ : Fin 7) = j := by
      apply Fin.ext
      rfl
    simpa [hidx] using hcol.symm
  · rw [if_neg hj]
    have hidx : (⟨(j.val - 2) + 2, by omega⟩ : Fin 7) = j := by
      apply Fin.ext
      simp
      omega
    rw [hidx]

noncomputable def U : Submodule K (Mat7 K) := LinearMap.ker (topLeftLin K)

noncomputable def borderEquiv : U K ≃ₗ[K] Mat75 K where
  toFun A := borderLin K A.1
  map_add' A B := by
    simpa using (borderLin K).map_add A.1 B.1
  map_smul' c A := by
    simpa using (borderLin K).map_smul c A.1
  invFun C := ⟨embed75 K C, by
    rw [U, LinearMap.mem_ker]
    exact topLeftLin_embed75 K C⟩
  left_inv A := by
    apply Subtype.ext
    exact embed75_borderLin K A.1 A.2
  right_inv C := borderLin_embed75 K C

lemma finrank_U : Module.finrank K (U K) = 35 := by
  have h := LinearEquiv.finrank_eq (borderEquiv K)
  rw [show Module.finrank K (U K) = Module.finrank K (Mat75 K) from h]
  simp [Module.finrank_matrix]

def lift72 (B : Mat72 K) : Mat7 K :=
  Matrix.of fun i j => if h : j.val < 2 then B i ⟨j.val, h⟩ else 0

lemma topLeftLin_lift72 (B : Mat72 K) :
    topLeftLin K (lift72 K B) = B := by
  ext i j
  fin_cases j <;> simp [topLeftLin, lift72]

lemma lift72_mem_VK5 (B : Mat72 K) (hB : B ∈ K5 K) :
    lift72 K B ∈ VK5 K := by
  rw [VK5, Submodule.mem_comap, topLeftLin_lift72]
  exact hB

noncomputable def topLeftOnV : VK5 K →ₗ[K] K5 K where
  toFun M := ⟨topLeftLin K M.1, M.2⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    rfl
  map_smul' c M := by
    apply Subtype.ext
    ext i j
    rfl

lemma topLeftOnV_surjective : Function.Surjective (topLeftOnV K) := by
  intro B
  refine ⟨⟨lift72 K B.1, lift72_mem_VK5 K B.1 B.2⟩, ?_⟩
  apply Subtype.ext
  exact topLeftLin_lift72 K B.1

noncomputable def kerTopLeftEquivU :
    LinearMap.ker (topLeftOnV K) ≃ₗ[K] U K where
  toFun M := ⟨M.1.1, by
    rw [U, LinearMap.mem_ker]
    exact congrArg Subtype.val M.2⟩
  map_add' M N := by
    apply Subtype.ext
    rfl
  map_smul' c M := by
    apply Subtype.ext
    rfl
  invFun A := ⟨⟨A.1, by
    rw [VK5, Submodule.mem_comap]
    have hA : topLeftLin K A.1 = 0 := A.2
    rw [hA]
    exact (K5 K).zero_mem⟩, by
      apply Subtype.ext
      exact A.2⟩
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl

lemma finrank_ker_topLeftOnV :
    Module.finrank K (LinearMap.ker (topLeftOnV K)) = 35 := by
  rw [LinearEquiv.finrank_eq (kerTopLeftEquivU K), finrank_U]

lemma finrank_VK5 : Module.finrank K (VK5 K) = 44 := by
  have h := LinearMap.finrank_range_add_finrank_ker (topLeftOnV K)
  have hrange : Module.finrank K (LinearMap.range (topLeftOnV K)) = 9 := by
    rw [LinearMap.range_eq_top.mpr (topLeftOnV_surjective K), finrank_top]
    exact finrank_K5 K
  rw [hrange, finrank_ker_topLeftOnV] at h
  omega

/-! ## Affine subspaces and the invariant m -/

structure AffSub (K : Type u) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  pt : V
  dir : Submodule K V

namespace AffSub

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

def carrier (S : AffSub K V) : Set V := {x | x - S.pt ∈ S.dir}

noncomputable def dim (S : AffSub K V) : ℕ := Module.finrank K S.dir

lemma mem_carrier_iff {S : AffSub K V} {x : V} :
    x ∈ S.carrier ↔ x - S.pt ∈ S.dir := Iff.rfl

lemma pt_mem (S : AffSub K V) : S.pt ∈ S.carrier := by
  simp [carrier]

lemma mem_iff_eq_add {S : AffSub K V} {x : V} :
    x ∈ S.carrier ↔ ∃ w ∈ S.dir, x = S.pt + w := by
  constructor
  · intro hx
    exact ⟨x - S.pt, hx, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [carrier] using hw

end AffSub

def AvoidsRankLe (r : ℕ) (V : Submodule K (Mat7 K)) (S : AffSub K (Mat7 K)) : Prop :=
  (∀ M ∈ S.carrier, M ∈ V) ∧ (∀ M ∈ S.carrier, r < Matrix.rank M)

noncomputable def mAffine (V : Submodule K (Mat7 K)) (r : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ S : AffSub K (Mat7 K),
    (∀ M ∈ S.carrier, M ∈ V) ∧ (∀ M ∈ S.carrier, r < Matrix.rank M) ∧ S.dim = d}

noncomputable def mA5 : ℕ := mAffine K (VK5 K) 2

lemma nat_le_sSup_of_mem {s : Set ℕ} {a : ℕ} (ha : a ∈ s) (hbdd : BddAbove s) :
    a ≤ sSup s :=
  le_csSup hbdd ha

lemma nat_sSup_le {s : Set ℕ} {n : ℕ} (hn : ∀ a ∈ s, a ≤ n) : sSup s ≤ n := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne hn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ## The explicit lower-bound affine subspace -/

noncomputable def lowerCondLin : Mat7 K →ₗ[K] (Fin 9 → K) where
  toFun M := fun c =>
    match c.val with
    | 0 => M 0 0
    | 1 => M 1 0
    | 2 => M 4 0
    | 3 => M 2 0
    | 4 => M 5 1
    | 5 => M 3 0 + M 6 1
    | 6 => M 0 1
    | 7 => M 1 1
    | _ => M 0 2
  map_add' M N := by
    funext c
    fin_cases c <;> simp [Matrix.add_apply] <;> ring
  map_smul' a M := by
    funext c
    fin_cases c <;> simp [Matrix.smul_apply] <;> ring

def lowerFill (c : Fin 9 → K) : Mat7 K :=
  Matrix.of fun i j =>
    if j.val = 0 then
      match i.val with
      | 0 => c 0
      | 1 => c 1
      | 2 => c 3
      | 3 => c 5
      | 4 => c 2
      | _ => 0
    else if j.val = 1 then
      match i.val with
      | 0 => c 6
      | 1 => c 7
      | 5 => c 4
      | _ => 0
    else if j.val = 2 then
      if i.val = 0 then c 8 else 0
    else 0

lemma lowerCondLin_lowerFill (c : Fin 9 → K) :
    lowerCondLin K (lowerFill K c) = c := by
  funext r
  fin_cases r <;> simp [lowerCondLin, lowerFill]

lemma lowerCondLin_surjective : Function.Surjective (lowerCondLin K) := by
  intro c
  exact ⟨lowerFill K c, lowerCondLin_lowerFill K c⟩

noncomputable def lowerDir : Submodule K (Mat7 K) := LinearMap.ker (lowerCondLin K)

lemma finrank_lowerDir : Module.finrank K (lowerDir K) = 40 := by
  have h := LinearMap.finrank_range_add_finrank_ker (lowerCondLin K)
  have hrange : Module.finrank K (LinearMap.range (lowerCondLin K)) = 9 := by
    rw [LinearMap.range_eq_top.mpr (lowerCondLin_surjective K), finrank_top]
    simp [Module.finrank_fin_fun]
  have hdom : Module.finrank K (Mat7 K) = 49 := by
    simp [Module.finrank_matrix]
  rw [hrange, hdom] at h
  show Module.finrank K (LinearMap.ker (lowerCondLin K)) = 40
  omega

lemma lowerDir_conditions (V : Mat7 K) (hV : V ∈ lowerDir K) :
    V 0 0 = 0 ∧ V 1 0 = 0 ∧ V 4 0 = 0 ∧ V 2 0 = 0 ∧ V 5 1 = 0 ∧
      (V 3 0 + V 6 1) = 0 ∧ V 0 1 = 0 ∧ V 1 1 = 0 ∧ V 0 2 = 0 := by
  rw [lowerDir, LinearMap.mem_ker] at hV
  have e0 := congr_fun hV 0
  have e1 := congr_fun hV 1
  have e2 := congr_fun hV 2
  have e3 := congr_fun hV 3
  have e4 := congr_fun hV 4
  have e5 := congr_fun hV 5
  have e6 := congr_fun hV 6
  have e7 := congr_fun hV 7
  have e8 := congr_fun hV 8
  simp [lowerCondLin] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩

def lowerBase : Mat7 K :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 2 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else if i.val = 2 ∧ j.val = 0 then -1
    else if i.val = 5 ∧ j.val = 1 then 1
    else 0

lemma lowerBase_00 : lowerBase K 0 0 = 0 := by simp [lowerBase]
lemma lowerBase_10 : lowerBase K 1 0 = 0 := by simp [lowerBase]
lemma lowerBase_40 : lowerBase K 4 0 = 0 := by simp [lowerBase]
lemma lowerBase_20 : lowerBase K 2 0 = -1 := by simp [lowerBase]
lemma lowerBase_51 : lowerBase K 5 1 = 1 := by simp [lowerBase]
lemma lowerBase_30 : lowerBase K 3 0 = 0 := by simp [lowerBase]
lemma lowerBase_61 : lowerBase K 6 1 = 0 := by simp [lowerBase]

def sub3 (M : Mat7 K) : Matrix (Fin 3) (Fin 3) K :=
  M.submatrix (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 7))
    (fun j : Fin 3 => (⟨j.val, by omega⟩ : Fin 7))

lemma det_sub3_lowerBase_add (V : Mat7 K) (hV : V ∈ lowerDir K) :
    (sub3 K (lowerBase K + V)).det = 1 := by
  obtain ⟨h00, h10, h40, h20, h51, h30, h01, h11, h02⟩ :=
    lowerDir_conditions K V hV
  rw [Matrix.det_fin_three]
  simp [sub3, lowerBase, Matrix.add_apply, h00, h10, h40, h20, h51, h01, h11, h02]

lemma rank_ge_three_of_det (M : Mat7 K) (hdet : (sub3 K M).det ≠ 0) :
    3 ≤ Matrix.rank M := by
  have hr : (sub3 K M).rank = 3 := by
    have h := Matrix.rank_of_det_ne_zero hdet
    simpa using h
  have hle := Matrix.rank_submatrix_le_of_finite_width M
    (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 7))
    (fun j : Fin 3 => (⟨j.val, by omega⟩ : Fin 7))
  change (sub3 K M).rank ≤ M.rank at hle
  omega

noncomputable def lowerAff : AffSub K (Mat7 K) where
  pt := lowerBase K
  dir := lowerDir K

lemma lowerAff_mem_VK5 (M : Mat7 K) (hM : M ∈ (lowerAff K).carrier) :
    M ∈ VK5 K := by
  have hV : M - lowerBase K ∈ lowerDir K := hM
  obtain ⟨h00, h10, h40, h20, h51, h30, h01, h11, h02⟩ :=
    lowerDir_conditions K (M - lowerBase K) hV
  have hM_eq : M = lowerBase K + (M - lowerBase K) := by abel
  have hM_entry : ∀ i j, M i j = lowerBase K i j + (M - lowerBase K) i j := by
    intro i j
    have := congr_fun (congr_fun hM_eq i) j
    simpa [Matrix.add_apply] using this
  rw [mem_VK5_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hM_entry 0 0, lowerBase_00, h00, zero_add]
  · rw [hM_entry 1 0, lowerBase_10, h10, zero_add]
  · rw [hM_entry 4 0, lowerBase_40, h40, zero_add]
  · rw [hM_entry 2 0, hM_entry 5 1, lowerBase_20, lowerBase_51, h20, h51]
    ring
  · rw [hM_entry 3 0, hM_entry 6 1, lowerBase_30, lowerBase_61]
    simpa only [zero_add] using h30

lemma lowerAff_rank_ge_three (M : Mat7 K) (hM : M ∈ (lowerAff K).carrier) :
    3 ≤ Matrix.rank M := by
  have hV : M - lowerBase K ∈ lowerDir K := hM
  have hdetV := det_sub3_lowerBase_add K (M - lowerBase K) hV
  have hM_eq : M = lowerBase K + (M - lowerBase K) := by abel
  have hdet : (sub3 K M).det ≠ 0 := by
    rw [hM_eq]
    rw [hdetV]
    exact one_ne_zero
  exact rank_ge_three_of_det K M hdet

theorem thm_lower :
    (lowerAff K).dim = 40 ∧
      (∀ M ∈ (lowerAff K).carrier, M ∈ VK5 K) ∧
      (∀ M ∈ (lowerAff K).carrier, 3 ≤ Matrix.rank M) := by
  refine ⟨?_, lowerAff_mem_VK5 K, lowerAff_rank_ge_three K⟩
  show Module.finrank K (lowerDir K) = 40
  exact finrank_lowerDir K

lemma mA5_ge_40 : 40 ≤ mA5 K := by
  let S := lowerAff K
  have h40 : 40 ∈ {d : ℕ | ∃ S : AffSub K (Mat7 K),
      (∀ M ∈ S.carrier, M ∈ VK5 K) ∧
        (∀ M ∈ S.carrier, 2 < Matrix.rank M) ∧ S.dim = d} := by
    refine ⟨S, ?_, ?_, ?_⟩
    · exact thm_lower K |>.2.1
    · intro M hM
      have := thm_lower K |>.2.2 M hM
      omega
    · exact thm_lower K |>.1
  have hbdd : BddAbove {d : ℕ | ∃ S : AffSub K (Mat7 K),
      (∀ M ∈ S.carrier, M ∈ VK5 K) ∧
        (∀ M ∈ S.carrier, 2 < Matrix.rank M) ∧ S.dim = d} := by
    rw [bddAbove_def]
    refine ⟨Module.finrank K (Mat7 K), ?_⟩
    rintro d ⟨S, -, -, rfl⟩
    exact Submodule.finrank_le _
  exact nat_le_sSup_of_mem h40 hbdd

lemma exists_submodule_le_finrank_eq (W : Submodule K (Mat7 K)) {n : ℕ}
    (hn : n ≤ Module.finrank K W) :
    ∃ W' : Submodule K (Mat7 K), W' ≤ W ∧ Module.finrank K W' = n := by
  classical
  let b := Module.finBasis K W
  let emb : Fin n → Fin (Module.finrank K W) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hemb : Function.Injective emb := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun x : Fin (Module.finrank K W) => x.val) hij
    simpa [emb] using h
  have hli : LinearIndependent K (fun i : Fin n => b (emb i)) :=
    b.linearIndependent.comp emb hemb
  let Wsub : Submodule K W := Submodule.span K (Set.range fun i : Fin n => b (emb i))
  have hfin_sub : Module.finrank K Wsub = n := by
    have h := finrank_span_eq_card hli
    simpa using h
  refine ⟨Wsub.map W.subtype, ?_, ?_⟩
  · exact Submodule.map_subtype_le W Wsub
  · rw [Submodule.finrank_map_subtype_eq, hfin_sub]

theorem lem_codim_reduction :
    mA5 K ≤ 40 ↔
      ∀ S : AffSub K (Mat7 K), (∀ M ∈ S.carrier, M ∈ VK5 K) →
        Module.finrank K (VK5 K) - S.dim = 3 →
        ∃ M ∈ S.carrier, Matrix.rank M ≤ 2 := by
  constructor
  · intro hm S hSV hcodim
    by_contra hno
    push_neg at hno
    have hdim : S.dim = 41 := by
      have h44 : Module.finrank K (VK5 K) = 44 := finrank_VK5 K
      omega
    have hSavoid : (∀ M ∈ S.carrier, M ∈ VK5 K) ∧
        (∀ M ∈ S.carrier, 2 < Matrix.rank M) := by
      refine ⟨hSV, ?_⟩
      intro M hM
      have := hno M hM
      omega
    have hmem : 41 ∈ {d : ℕ | ∃ S : AffSub K (Mat7 K),
        (∀ M ∈ S.carrier, M ∈ VK5 K) ∧
          (∀ M ∈ S.carrier, 2 < Matrix.rank M) ∧ S.dim = d} :=
      ⟨S, hSavoid.1, hSavoid.2, hdim⟩
    have hbdd : BddAbove {d : ℕ | ∃ S : AffSub K (Mat7 K),
        (∀ M ∈ S.carrier, M ∈ VK5 K) ∧
          (∀ M ∈ S.carrier, 2 < Matrix.rank M) ∧ S.dim = d} := by
      rw [bddAbove_def]
      refine ⟨Module.finrank K (Mat7 K), ?_⟩
      rintro d ⟨T, -, -, rfl⟩
      exact Submodule.finrank_le _
    have h41 : 41 ≤ mA5 K := nat_le_sSup_of_mem hmem hbdd
    omega
  · intro h
    apply nat_sSup_le
    rintro d ⟨S, hSV, hSrank, rfl⟩
    by_contra hgt
    have hd41 : 41 ≤ S.dim := by omega
    have hd_fin : 41 ≤ Module.finrank K S.dir := hd41
    obtain ⟨W', hW'le, hW'fin⟩ := exists_submodule_le_finrank_eq K S.dir hd_fin
    let S' : AffSub K (Mat7 K) := ⟨S.pt, W'⟩
    have hS'sub : ∀ M ∈ S'.carrier, M ∈ S.carrier := by
      intro M hM
      have hw : M - S.pt ∈ W' := hM
      exact hW'le hw
    have hS'V : ∀ M ∈ S'.carrier, M ∈ VK5 K := fun M hM => hSV M (hS'sub M hM)
    have hS'rank : ∀ M ∈ S'.carrier, 2 < Matrix.rank M :=
      fun M hM => hSrank M (hS'sub M hM)
    have hcodim : Module.finrank K (VK5 K) - S'.dim = 3 := by
      have h44 : Module.finrank K (VK5 K) = 44 := finrank_VK5 K
      change Module.finrank K (VK5 K) - Module.finrank K W' = 3
      rw [h44, hW'fin]
    obtain ⟨M, hM, hle⟩ := h S' hS'V hcodim
    have := hS'rank M hM
    omega


/-! ## Structure of A5: associativity, A5^2 and annihilators -/

noncomputable def embed5Lin : (Fin 5 → K) →ₗ[K] Vec7 K where
  toFun c := ∑ j : Fin 5, c j • basisVec K ⟨j.val, by omega⟩
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

lemma embed5Lin_single (j : Fin 5) :
    embed5Lin K (Pi.single j 1) = basisVec K ⟨j.val, by omega⟩ := by
  simp only [embed5Lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' hj' hne
    simp [Pi.single_apply, hne]
  · intro h; simp at h

lemma embed5Lin_apply_e5 (c : Fin 5 → K) (j : Fin 5) :
    embed5Lin K c ⟨j.val, by omega⟩ = c j := by
  have hc : c = ∑ j' : Fin 5, c j' • Pi.single j' 1 := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro i hi hne
      have hri : r ≠ i := fun h => hne h.symm
      simp [hri]
    · intro h; simp at h
  conv_lhs => rw [hc]
  rw [map_sum]
  simp only [map_smul, embed5Lin_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [basisVec]
  · intro j' hj' hne
    have hidx : (⟨j.val, by omega⟩ : Fin 7) ≠ ⟨j'.val, by omega⟩ := by
      intro h
      have hval := congrArg Fin.val h
      simp only at hval
      apply hne
      apply Fin.ext
      exact hval.symm
    simp [basisVec, Pi.single_apply, Ne.symm hidx]
  · intro h; simp at h

lemma embed5Lin_injective : Function.Injective (embed5Lin K) := by
  intro c d hcd
  funext j
  have h := congr_fun hcd (⟨j.val, by omega⟩ : Fin 7)
  simpa [embed5Lin_apply_e5] using h

lemma basisVec_mem_W5 (i : Fin 7) (hi : i.val ≤ 4) :
    basisVec K i ∈ LinearMap.range (embed5Lin K) := by
  let j : Fin 5 := ⟨i.val, by omega⟩
  refine ⟨Pi.single j 1, ?_⟩
  have h := embed5Lin_single K j
  have hidx : (⟨j.val, by omega⟩ : Fin 7) = i := by
    apply Fin.ext
    rfl
  simpa [hidx] using h

lemma embed5Lin_eq_extend (c : Fin 5 → K) :
    embed5Lin K c = fun k : Fin 7 =>
      if h : k.val < 5 then c ⟨k.val, h⟩ else 0 := by
  funext k
  simp only [embed5Lin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
  by_cases hk : k.val < 5
  · let j0 : Fin 5 := ⟨k.val, hk⟩
    rw [Finset.sum_eq_single j0]
    · have he' : (⟨j0.val, by omega⟩ : Fin 7) = k := by
        apply Fin.ext
        dsimp [j0]
      simp [he', hk, j0]
    · intro j hj hne
      have hne' : k ≠ (⟨j.val, by omega⟩ : Fin 7) := by
        intro h
        apply hne
        apply Fin.ext
        have hval := congrArg Fin.val h
        dsimp [j0] at hval ⊢
        omega
      simp [hne']
    · intro h; simp at h
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j hj
      have hne' : k ≠ (⟨j.val, by omega⟩ : Fin 7) := by
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      simp [hne']

lemma mem_W5_iff (x : Vec7 K) :
    x ∈ LinearMap.range (embed5Lin K) ↔ x 5 = 0 ∧ x 6 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [embed5Lin_eq_extend]
    simp
  · intro hx
    refine ⟨fun j : Fin 5 => x ⟨j.val, by omega⟩, ?_⟩
    rw [embed5Lin_eq_extend]
    funext k
    by_cases hk : k.val < 5
    · simp [hk]
    · have hk56 : k = 5 ∨ k = 6 := by
        fin_cases k <;> simp at hk ⊢
      rcases hk56 with rfl | rfl <;> simp [hk, hx.1, hx.2]

noncomputable def A5square : Submodule K (Vec7 K) :=
  Submodule.span K (Set.range fun p : Vec7 K × Vec7 K => a5Mul K p.1 p.2)

lemma a5Mul_coord5 (x y : Vec7 K) : a5Mul K x y 5 = 0 := by
  simp [a5Mul, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5Mul_coord6 (x y : Vec7 K) : a5Mul K x y 6 = 0 := by
  simp [a5Mul, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5Mul_basis_zero_of_le4 (i : Fin 7) (hi : i.val ≤ 4) :
    a5Mul K (basisVec K i) (basisVec K 0) = basisVec K i := by
  rw [a5Mul_single]
  funext k
  fin_cases i <;> fin_cases k <;> simp [Tvec, basisVec, a5Table, a5TableNat] at hi ⊢

lemma basisVec_mem_A5square (j : Fin 5) :
    basisVec K ⟨j.val, by omega⟩ ∈ A5square K := by
  apply Submodule.subset_span
  refine ⟨(basisVec K ⟨j.val, by omega⟩, basisVec K 0), ?_⟩
  exact a5Mul_basis_zero_of_le4 K ⟨j.val, by omega⟩ (by dsimp; omega)

lemma A5square_eq_W5 :
    A5square K = LinearMap.range (embed5Lin K) := by
  apply le_antisymm
  · rw [A5square, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact (mem_W5_iff K _).mpr ⟨a5Mul_coord5 K p.1 p.2, a5Mul_coord6 K p.1 p.2⟩
  · intro z hz
    rw [LinearMap.mem_range] at hz
    obtain ⟨c, rfl⟩ := hz
    change embed5Lin K c ∈ A5square K
    have h : embed5Lin K c = ∑ j : Fin 5, c j • basisVec K ⟨j.val, by omega⟩ := rfl
    rw [h]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (basisVec_mem_A5square K j)

lemma finrank_A5square : Module.finrank K (A5square K) = 5 := by
  rw [A5square_eq_W5]
  have h := LinearMap.finrank_range_of_inj (embed5Lin_injective K)
  rw [h]
  simp [Module.finrank_fin_fun]

noncomputable def AnnL : Submodule K (Vec7 K) where
  carrier := {x | ∀ y : Vec7 K, a5Mul K x y = 0}
  zero_mem' := by
    intro y
    funext k
    simp [a5Mul]
  add_mem' := by
    intro x x' hx hx' y
    rw [a5Mul_add_left, hx y, hx' y, add_zero]
  smul_mem' := by
    intro c x hx y
    rw [a5Mul_smul_left, hx y, smul_zero]

noncomputable def AnnR : Submodule K (Vec7 K) where
  carrier := {x | ∀ y : Vec7 K, a5Mul K y x = 0}
  zero_mem' := by
    intro y
    funext k
    simp [a5Mul]
  add_mem' := by
    intro x x' hx hx' y
    rw [a5Mul_add_right, hx y, hx' y, add_zero]
  smul_mem' := by
    intro c x hx y
    rw [a5Mul_smul_right, hx y, smul_zero]

noncomputable def Rcond : Submodule K (Vec7 K) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp [hx.1, hx.2, hy.1, hy.2]
  smul_mem' := by
    intro c x hx
    simp [hx.1, hx.2]

lemma a5Mul_basis0_left_zero (x : Vec7 K) :
    a5Mul K (basisVec K 0) x 0 = x 0 := by
  simp [a5Mul, basisVec, Pi.single_apply, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5Mul_basis5_left_two (x : Vec7 K) :
    a5Mul K (basisVec K 5) x 2 = x 1 := by
  simp [a5Mul, basisVec, Pi.single_apply, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma Tvec_eq_zero_of_two_le (i j : Fin 7) (hj : 2 ≤ j.val) :
    Tvec K i j = 0 := by
  funext k
  have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
  have hj1 : j ≠ 1 := by intro h; subst j; simp at hj
  simp [Tvec, a5Table, a5TableNat, hj0, hj1]

lemma a5Mul_basis_zero_of_ge2 (y : Vec7 K) (k : Fin 7) (hk : 2 ≤ k.val) :
    a5Mul K y (basisVec K k) = 0 := by
  rw [a5Mul_expand]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [Finset.sum_eq_single k]
  · have hb : basisVec K k k = 1 := by simp [basisVec]
    have hT : Tvec K i k = 0 := Tvec_eq_zero_of_two_le K i k hk
    simp [hb, hT]
  · intro j hj hne
    have hjk : j ≠ k := hne
    simp [basisVec, hjk]
  · intro h; simp at h

lemma a5Mul_eq_zero_of_coords_zero (y x : Vec7 K) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    a5Mul K y x = 0 := by
  rw [a5Mul_expand]
  refine Finset.sum_eq_zero ?_
  intro i hi
  refine Finset.sum_eq_zero ?_
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    simp [hx0]
  · by_cases hj1 : j = 1
    · subst j
      simp [hx1]
    · have hj2 : 2 ≤ j.val := by
        have hj7 := j.isLt
        omega
      have hT : Tvec K i j = 0 := Tvec_eq_zero_of_two_le K i j hj2
      simp [hT]

lemma a5Mul_basis0_coeff (x : Vec7 K) (k : Fin 7) :
    a5Mul K x (basisVec K 0) k = if k.val ≤ 4 then x k else 0 := by
  fin_cases k <;>
    simp [a5Mul, basisVec, Pi.single_apply, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma a5Mul_basis1_coeff (x : Vec7 K) (k : Fin 7) :
    a5Mul K x (basisVec K 1) k =
      if k.val = 2 then x 5 else if k.val = 3 then x 6 else 0 := by
  fin_cases k <;>
    simp [a5Mul, basisVec, Pi.single_apply, a5Table, a5TableNat, Fin.sum_univ_seven]

lemma AnnL_eq_bot : AnnL K = ⊥ := by
  ext x
  constructor
  · intro hx
    have h0 : a5Mul K x (basisVec K 0) = 0 := hx (basisVec K 0)
    have h1 : a5Mul K x (basisVec K 1) = 0 := hx (basisVec K 1)
    funext k
    fin_cases k
    · have h := congr_fun h0 (0 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_coeff] at h
      simpa using h
    · have h := congr_fun h0 (1 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_coeff] at h
      simpa using h
    · have h := congr_fun h0 (2 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_coeff] at h
      simpa using h
    · have h := congr_fun h0 (3 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_coeff] at h
      simpa using h
    · have h := congr_fun h0 (4 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_coeff] at h
      simpa using h
    · have h := congr_fun h1 (2 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis1_coeff] at h
      simpa using h
    · have h := congr_fun h1 (3 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis1_coeff] at h
      simpa using h
  · intro hx
    rw [Submodule.mem_bot] at hx
    subst x
    intro y
    funext k
    simp [a5Mul]

lemma AnnR_eq_Rcond : AnnR K = Rcond K := by
  apply le_antisymm
  · intro x hx
    have h0 : a5Mul K (basisVec K 0) x = 0 := hx (basisVec K 0)
    have h5 : a5Mul K (basisVec K 5) x = 0 := hx (basisVec K 5)
    constructor
    · have h := congr_fun h0 (0 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis0_left_zero] at h
      exact h
    · have h := congr_fun h5 (2 : Fin 7)
      simp only [Pi.zero_apply] at h
      rw [a5Mul_basis5_left_two] at h
      exact h
  · intro x hx
    have hx0 : x 0 = 0 := hx.1
    have hx1 : x 1 = 0 := hx.2
    intro y
    exact a5Mul_eq_zero_of_coords_zero K y x hx0 hx1

lemma Rcond_eq_span :
    Rcond K = Submodule.span K
      (Set.range fun j : Fin 5 => basisVec K ⟨j.val + 2, by omega⟩) := by
  apply le_antisymm
  · intro x hx
    have hx0 : x 0 = 0 := hx.1
    have hx1 : x 1 = 0 := hx.2
    have hxsum : x = ∑ i : Fin 7, x i • basisVec K i := eq_sum_basis K x
    rw [hxsum]
    have hsplit : (∑ i : Fin 7, x i • basisVec K i) =
        ∑ j : Fin 5, x (⟨j.val + 2, by omega⟩ : Fin 7) •
          basisVec K (⟨j.val + 2, by omega⟩ : Fin 7) := by
      calc
        (∑ i : Fin 7, x i • basisVec K i)
            = x 0 • basisVec K 0 + ∑ i : Fin 6, x i.succ • basisVec K i.succ := by
                rw [Fin.sum_univ_succ]
        _ = ∑ i : Fin 6, x i.succ • basisVec K i.succ := by
                simp [hx0]
        _ = x ((0 : Fin 6).succ : Fin 7) • basisVec K ((0 : Fin 6).succ : Fin 7) +
              ∑ j : Fin 5, x j.succ.succ • basisVec K j.succ.succ := by
                rw [Fin.sum_univ_succ]
        _ = ∑ j : Fin 5, x j.succ.succ • basisVec K j.succ.succ := by
                have h1 : ((0 : Fin 6).succ : Fin 7) = 1 := by
                  apply Fin.ext
                  rfl
                simp [h1, hx1]
        _ = ∑ j : Fin 5, x (⟨j.val + 2, by omega⟩ : Fin 7) •
              basisVec K (⟨j.val + 2, by omega⟩ : Fin 7) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                have hidx : (j.succ.succ : Fin 7) = ⟨j.val + 2, by omega⟩ := by
                  apply Fin.ext
                  simp
                rw [hidx]
    rw [hsplit]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h0 : (⟨j.val + 2, by omega⟩ : Fin 7) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1 : (⟨j.val + 2, by omega⟩ : Fin 7) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    constructor
    · simp [basisVec, Pi.single_apply, Ne.symm h0]
    · simp [basisVec, Pi.single_apply, Ne.symm h1]

lemma AnnR_eq_span :
    AnnR K = Submodule.span K
      (Set.range fun j : Fin 5 => basisVec K ⟨j.val + 2, by omega⟩) := by
  rw [AnnR_eq_Rcond, Rcond_eq_span]

theorem lem_a5_structure :
    (∀ x y z : Vec7 K, a5Mul K (a5Mul K x y) z = a5Mul K x (a5Mul K y z)) ∧
      Module.finrank K (A5square K) = 5 ∧
      AnnL K = ⊥ ∧
      AnnR K = Submodule.span K
        (Set.range fun j : Fin 5 => basisVec K ⟨j.val + 2, by omega⟩) :=
  ⟨a5Mul_assoc K, finrank_A5square K, AnnL_eq_bot K, AnnR_eq_span K⟩


/-! ## Bundled kernel statement and exact reduced main theorem -/

theorem lem_a5_kernel :
    (∀ M : Mat72 K, M ∈ K5 K ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 0 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 6 1 = 0) ∧
      Module.finrank K (K5 K) = 9 ∧
      LinearMap.ker (a5TensorMulLin K) = VK5 K ∧
      Module.finrank K (VK5 K) = 44 :=
  ⟨mem_K5_iff_entries K, finrank_K5 K, ker_a5TensorMulLin_eq_VK5 K, finrank_VK5 K⟩

theorem mA5_eq_40_of_codim_hit
    (h : ∀ S : AffSub K (Mat7 K), (∀ M ∈ S.carrier, M ∈ VK5 K) →
      Module.finrank K (VK5 K) - S.dim = 3 →
      ∃ M ∈ S.carrier, Matrix.rank M ≤ 2) :
    mA5 K = 40 := by
  apply le_antisymm
  · exact (lem_codim_reduction K).mpr h
  · exact mA5_ge_40 K

def thm_a5_main_statement : Prop := ∀ (K : Type u) [Field K], mA5 K = 40

/-! ## Statement interfaces for the remaining A5 results -/

def IsRankOne (K : Type u) [Field K] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ u : Fin m → K, ∃ v : Fin n → K, B = Matrix.of (fun i j => u i * v j)

def lem_rank_one_fibre_statement : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (l1 l2 : Matrix (Fin 7) (Fin m) K →ₗ[K] K),
      (∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0) →
        ∀ c : K × K, ∃ B : Matrix (Fin 7) (Fin m) K,
          IsRankOne K B ∧ l1 B = c.1 ∧ l2 B = c.2

noncomputable def Etau (tau : Submodule K (Vec7 K)) : Submodule K (Mat72 K) where
  carrier := {M | M ∈ K5 K ∧ ∀ t ∈ tau,
    (∑ i : Fin 7, t i * M i 0) = 0 ∧ (∑ i : Fin 7, t i * M i 1) = 0}
  zero_mem' := by
    refine ⟨(K5 K).zero_mem, ?_⟩
    intro t ht
    constructor <;> simp
  add_mem' := by
    rintro M N ⟨hM, hMc⟩ ⟨hN, hNc⟩
    refine ⟨(K5 K).add_mem hM hN, ?_⟩
    intro t ht
    have hMt := hMc t ht
    have hNt := hNc t ht
    constructor
    · have hsum : (∑ i : Fin 7, t i * (M + N) i 0) =
          (∑ i : Fin 7, t i * M i 0) + ∑ i : Fin 7, t i * N i 0 := by
        simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hsum, hMt.1, hNt.1, add_zero]
    · have hsum : (∑ i : Fin 7, t i * (M + N) i 1) =
          (∑ i : Fin 7, t i * M i 1) + ∑ i : Fin 7, t i * N i 1 := by
        simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hsum, hMt.2, hNt.2, add_zero]
  smul_mem' := by
    rintro c M ⟨hM, hMc⟩
    refine ⟨(K5 K).smul_mem c hM, ?_⟩
    intro t ht
    have hMt := hMc t ht
    constructor
    · have hsum : (∑ i : Fin 7, t i * (c • M) i 0) =
          c * ∑ i : Fin 7, t i * M i 0 := by
        simp [Matrix.smul_apply, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      rw [hsum, hMt.1, mul_zero]
    · have hsum : (∑ i : Fin 7, t i * (c • M) i 1) =
          c * ∑ i : Fin 7, t i * M i 1 := by
        simp [Matrix.smul_apply, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      rw [hsum, hMt.2, mul_zero]

def lem_Etau_statement : Prop :=
  ∀ tau : Submodule K (Vec7 K), tau ≠ ⊥ →
    Module.finrank K (Etau K tau) ≤ 8 ∧
      (Module.finrank K (Etau K tau) = 8 →
        ∃ t : Vec7 K, t ≠ 0 ∧ tau = Submodule.span K {t} ∧
          t 2 = 0 ∧ t 3 = 0 ∧ t 5 = 0 ∧ t 6 = 0 ∧
          ∀ M : Mat72 K, M ∈ Etau K tau ↔
            M ∈ K5 K ∧
              t 0 * M 0 1 + t 1 * M 1 1 + t 4 * M 4 1 = 0) ∧
      (Module.finrank K (Etau K tau) = 8 →
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} =
          Etau K tau)

noncomputable def MaxAffineMatRankAvoid (K : Type u) [Field K] (m n s : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ S : AffSub K (Matrix (Fin m) (Fin n) K),
    (∀ A ∈ S.carrier, s ≤ Matrix.rank A) ∧ S.dim = d}

def thm_affine_rank_bound_statement : Prop :=
  ∀ (m n s : ℕ), s ≤ min m n →
    MaxAffineMatRankAvoid K m n s = m * n - Nat.choose (s + 1) 2

end ZpdAffine.A5
