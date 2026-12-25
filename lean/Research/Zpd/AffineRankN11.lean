import Research.Zpd.AffineRankFoundation

/-!
# Affine rank avoidance for the nilpotent (1,1) algebra N11

Concrete definitions and formalized statements for
`papers/zpd-affine-rank-n11.tex`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

variable {K : Type*} [Field K]

abbrev Mat6 (K : Type*) := Matrix (Fin 6) (Fin 6) K
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K

/-! ## The structure-constant table of `N_11` -/

/-- Integer structure constants of `N_11` in the basis `p_0,...,p_5,z`. -/
def n11CZ (i j k : Fin 7) : ℤ :=
  match (i.val, j.val, k.val) with
  | (0,0,2) => 1
  | (1,1,3) => 1
  | (1,3,4) => 1
  | (1,4,5) => 1
  | (3,1,4) => 1
  | (3,4,5) => 1
  | (4,1,5) => 1
  | (0,0,6) | (0,1,6) | (0,2,6) | (1,0,6) | (1,1,6)
  | (1,3,6) | (1,4,6) | (1,5,6) | (2,0,6) | (3,1,6)
  | (3,3,6) | (3,4,6) | (4,1,6) | (4,3,6) | (5,1,6) => -1
  | (_, _, _) => 0

/-- The algebra `N_11` over an arbitrary field `K`. -/
def n11Struct (K : Type*) [Field K] : StructAlgebra K 7 :=
  ⟨fun i j k => (n11CZ i j k : K)⟩

/-- The multiplication kernel of `N_11` in the standard basis `p_0,...,p_5,z`. -/
def n11KernelStandard (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  (n11Struct K).kerMuMat

/-- The five equations cutting out the kernel block `K_orig ⊂ M_6(K)`. -/
def KOrig (K : Type*) [Field K] : Submodule K (Mat6 K) :=
  LinearMap.ker (entryL (K := K) 0 0) ⊓
  LinearMap.ker (entryL (K := K) 1 1) ⊓
  LinearMap.ker (entryL (K := K) 1 3 + entryL (K := K) 3 1) ⊓
  LinearMap.ker (entryL (K := K) 1 4 + entryL (K := K) 3 3 + entryL (K := K) 4 1) ⊓
  LinearMap.ker (entryL (K := K) 0 1 + entryL (K := K) 0 2 + entryL (K := K) 1 0 +
    entryL (K := K) 1 5 + entryL (K := K) 2 0 + entryL (K := K) 3 4 +
    entryL (K := K) 4 3 + entryL (K := K) 5 1)

@[simp]
lemma mem_KOrig (M : Mat6 K) :
    M ∈ KOrig K ↔
      M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 3 + M 3 1 = 0 ∧
      M 1 4 + M 3 3 + M 4 1 = 0 ∧
      M 0 1 + M 0 2 + M 1 0 + M 1 5 + M 2 0 + M 3 4 + M 4 3 + M 5 1 = 0 := by
  simp [KOrig, and_assoc]

/-- The five linear forms cutting out `K_orig`. -/
def KOrigLin : Mat6 K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi fun k =>
    if k = 0 then entryL 0 0
    else if k = 1 then entryL 1 1
    else if k = 2 then entryL 1 3 + entryL 3 1
    else if k = 3 then entryL 1 4 + entryL 3 3 + entryL 4 1
    else entryL 0 1 + entryL 0 2 + entryL 1 0 + entryL 1 5 + entryL 2 0 +
      entryL 3 4 + entryL 4 3 + entryL 5 1

lemma ker_KOrigLin : LinearMap.ker (KOrigLin (K := K)) = KOrig K := by
  apply le_antisymm
  · intro M hM
    rw [mem_KOrig]
    have hMzero : KOrigLin (K := K) M = 0 := by
      simpa [LinearMap.mem_ker] using hM
    have h0 := congrFun hMzero 0
    have h1 := congrFun hMzero 1
    have h2 := congrFun hMzero 2
    have h3 := congrFun hMzero 3
    have h4 := congrFun hMzero 4
    simp [KOrigLin] at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · intro M hM
    rw [LinearMap.mem_ker]
    funext k
    rw [mem_KOrig] at hM
    fin_cases k <;> simp [KOrigLin, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2]

/-- A matrix with prescribed five pivot entries. -/
def pivotM5 (y : Fin 5 → K) : Mat6 K :=
  fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 1 ∧ j = 1 then y 1
    else if i = 1 ∧ j = 3 then y 2
    else if i = 3 ∧ j = 3 then y 3
    else if i = 0 ∧ j = 1 then y 4
    else 0

lemma KOrigLin_surjective : Function.Surjective (KOrigLin (K := K)) := by
  intro y
  refine ⟨pivotM5 (K := K) y, ?_⟩
  funext k
  fin_cases k <;> simp [KOrigLin, pivotM5]

/-- Dimension of a kernel of a surjective map to `Fin c → K`. -/
lemma finrank_ker_of_surjective {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] {c : ℕ} (f : M →ₗ[K] (Fin c → K))
    (hf : Function.Surjective f) :
    Module.finrank K (LinearMap.ker f) = Module.finrank K M - c := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top_of_surjective f hf, finrank_top] at h
  rw [Module.finrank_fin_fun] at h
  omega

lemma finrank_mat6 : Module.finrank K (Mat6 K) = 36 := by
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_mat7 : Module.finrank K (Mat7 K) = 49 := by
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_KOrig : Module.finrank K (KOrig K) = 31 := by
  rw [← ker_KOrigLin, finrank_ker_of_surjective _ KOrigLin_surjective, finrank_mat6]

/-- The normal-form kernel block `K_nf`. -/
def KNf (K : Type*) [Field K] : Submodule K (Mat6 K) :=
  LinearMap.ker (traceL (K := K) 6) ⊓
  LinearMap.ker (entryL (K := K) 0 2) ⊓
  LinearMap.ker (entryL (K := K) 1 5) ⊓
  LinearMap.ker (entryL (K := K) 1 4 + entryL (K := K) 3 5) ⊓
  LinearMap.ker (entryL (K := K) 1 3 + entryL (K := K) 3 4 + entryL (K := K) 4 5)

@[simp]
lemma mem_KNf (M : Mat6 K) :
    M ∈ KNf K ↔
      (∑ i : Fin 6, M i i) = 0 ∧ M 0 2 = 0 ∧ M 1 5 = 0 ∧
      M 1 4 + M 3 5 = 0 ∧ M 1 3 + M 3 4 + M 4 5 = 0 := by
  simp [KNf, traceL, and_assoc]

/-- The five linear forms cutting out `K_nf`. -/
def KNfLin : Mat6 K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi fun k =>
    if k = 0 then traceL 6
    else if k = 1 then entryL 0 2
    else if k = 2 then entryL 1 5
    else if k = 3 then entryL 1 4 + entryL 3 5
    else entryL 1 3 + entryL 3 4 + entryL 4 5

lemma ker_KNfLin : LinearMap.ker (KNfLin (K := K)) = KNf K := by
  apply le_antisymm
  · intro M hM
    rw [mem_KNf]
    have hMzero : KNfLin (K := K) M = 0 := by
      simpa [LinearMap.mem_ker] using hM
    have h0 := congrFun hMzero 0
    have h1 := congrFun hMzero 1
    have h2 := congrFun hMzero 2
    have h3 := congrFun hMzero 3
    have h4 := congrFun hMzero 4
    simp [KNfLin] at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · intro M hM
    rw [LinearMap.mem_ker]
    funext k
    rw [mem_KNf] at hM
    fin_cases k <;> simp [KNfLin, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2]

def pivotMNf (y : Fin 5 → K) : Mat6 K :=
  fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 0 ∧ j = 2 then y 1
    else if i = 1 ∧ j = 5 then y 2
    else if i = 1 ∧ j = 4 then y 3
    else if i = 1 ∧ j = 3 then y 4
    else 0

lemma KNfLin_surjective : Function.Surjective (KNfLin (K := K)) := by
  intro y
  refine ⟨pivotMNf (K := K) y, ?_⟩
  funext k
  fin_cases k <;>
    simp [KNfLin, pivotMNf, traceL, Fin.sum_univ_six]

lemma finrank_KNf : Module.finrank K (KNf K) = 31 := by
  rw [← ker_KNfLin, finrank_ker_of_surjective _ KNfLin_surjective, finrank_mat6]


/-! ## The unimodular matrix `R` and the normal-form model -/

/-- The integer matrix `R` from Lemma `lem:kernel`. -/
def Rint : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j =>
    match i.val, j.val with
    | 0,1 => 1 | 0,2 => 1
    | 1,0 => 1 | 1,5 => 1
    | 2,0 => 1
    | 3,4 => 1
    | 4,3 => 1
    | 5,1 => 1
    | _, _ => 0

/-- The integer inverse of `R`. -/
def RinvInt : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j =>
    match i.val, j.val with
    | 0,2 => 1
    | 1,5 => 1
    | 2,0 => 1 | 2,5 => -1
    | 3,4 => 1
    | 4,3 => 1
    | 5,1 => 1 | 5,2 => -1
    | _, _ => 0

/-- `R` viewed over `K`. -/
def Rmat (K : Type*) [Field K] : Mat6 K := fun i j => (Rint i j : K)
/-- `R⁻¹` viewed over `K`. -/
def RinvK (K : Type*) [Field K] : Mat6 K := fun i j => (RinvInt i j : K)

lemma Rmat_mul_Rinv : Rmat K * RinvK K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, RinvK, Rint, RinvInt, Matrix.mul_apply, Fin.sum_univ_six]

lemma Rinv_mul_Rmat : RinvK K * Rmat K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, RinvK, Rint, RinvInt, Matrix.mul_apply, Fin.sum_univ_six]

/-- Right multiplication by `Rᵀ` as a linear endomorphism of `M_6(K)`. -/
def rightMulRT : Mat6 K →ₗ[K] Mat6 K where
  toFun M := M * (Rmat K)ᵀ
  map_add' M N := by simp [Matrix.add_mul]
  map_smul' a M := by simp [Matrix.smul_mul]

lemma mem_KNf_of_mem_KOrig_mul_RT {M : Mat6 K} (hM : M ∈ KOrig K) :
    M * (Rmat K)ᵀ ∈ KNf K := by
  rw [mem_KOrig] at hM
  rw [mem_KNf]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Rmat, Rint, Fin.sum_univ_six]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hM.2.2.2.2
  · simpa using hM.1
  · simpa using hM.2.1
  · linear_combination hM.2.2.1
  · linear_combination hM.2.2.2.1

lemma mem_KOrig_of_mem_KNf {A : Mat6 K} (hA : A ∈ KNf K) :
    A * (RinvK K)ᵀ ∈ KOrig K := by
  rw [mem_KNf] at hA
  rw [mem_KOrig]
  simp [Matrix.mul_apply, Matrix.transpose_apply, RinvK, RinvInt, Fin.sum_univ_six]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hA.2.1
  · simpa using hA.2.2.1
  · linear_combination hA.2.2.2.1
  · linear_combination hA.2.2.2.2
  · have hA1 : A 0 0 + A 1 1 + A 2 2 + A 3 3 + A 4 4 + A 5 5 = 0 := by
      simpa [Fin.sum_univ_six] using hA.1
    linear_combination hA1

lemma KNf_eq_map_KOrig :
    KNf K = (KOrig K).map (rightMulRT (K := K)) := by
  apply le_antisymm
  · intro A hA
    refine ⟨A * (RinvK K)ᵀ, mem_KOrig_of_mem_KNf hA, ?_⟩
    calc A * (RinvK K)ᵀ * (Rmat K)ᵀ
        = A * ((RinvK K)ᵀ * (Rmat K)ᵀ) := by rw [Matrix.mul_assoc]
      _ = A * ((Rmat K * RinvK K)ᵀ) := by rw [Matrix.transpose_mul]
      _ = A := by rw [Rmat_mul_Rinv, Matrix.transpose_one, Matrix.mul_one]
  · rintro A ⟨M, hM, rfl⟩
    exact mem_KNf_of_mem_KOrig_mul_RT hM

/-- Restriction of a `7 × 7` matrix to its upper-left `6 × 6` block. -/
theorem sixLEseven : 6 ≤ 7 := by decide

def topLeftLinear (K : Type*) [Field K] : Mat7 K →ₗ[K] Mat6 K where
  toFun M := M.submatrix (Fin.castLE sixLEseven) (Fin.castLE sixLEseven)
  map_add' M N := by ext i j; rfl
  map_smul' a M := by ext i j; rfl

/-- Embedding of a `6 × 6` matrix in the upper-left block of a `7 × 7` matrix. -/
def emb6to7 (M : Mat6 K) : Mat7 K :=
  fun i j =>
    if hi : i.val < 6 then
      if hj : j.val < 6 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

def emb6to7Linear (K : Type*) [Field K] : Mat6 K →ₗ[K] Mat7 K where
  toFun := emb6to7
  map_add' M N := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;> simp [emb6to7, hi, hj]
  map_smul' a M := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;> simp [emb6to7, hi, hj]

@[simp]
lemma emb6to7Linear_apply (M : Mat6 K) : emb6to7Linear K M = emb6to7 M := rfl

lemma topLeft_emb (M : Mat6 K) : topLeftLinear K (emb6to7 M) = M := by
  ext i j
  simp [topLeftLinear, emb6to7, Fin.castLE]

lemma emb_injective : Function.Injective (emb6to7 (K := K)) := by
  intro M N h
  have := congrArg (topLeftLinear K) h
  simpa [topLeft_emb] using this

/-- The space `V_{K_nf} ⊂ M_7(K)`: all matrices whose upper-left `6 × 6`
block lies in `K_nf`. -/
def VNF (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  (KNf K).comap (topLeftLinear K)

@[simp]
lemma mem_VNF (M : Mat7 K) : M ∈ VNF K ↔ topLeftLinear K M ∈ KNf K := Iff.rfl

/-- The `13`-dimensional border space `U` (last row and column). -/
def borderU (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  LinearMap.ker (topLeftLinear K)

@[simp]
lemma mem_borderU (M : Mat7 K) :
    M ∈ borderU K ↔ topLeftLinear K M = 0 := by
  simp [borderU]

lemma topLeftLinear_surjective : Function.Surjective (topLeftLinear (K := K)) := by
  intro A
  refine ⟨emb6to7 A, ?_⟩
  exact topLeft_emb A

lemma finrank_ker_of_surjective_general {M Y : Type*}
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (f : M →ₗ[K] Y) (hf : Function.Surjective f) :
    Module.finrank K (LinearMap.ker f) = Module.finrank K M - Module.finrank K Y := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top_of_surjective f hf, finrank_top] at h
  omega

lemma finrank_borderU : Module.finrank K (borderU K) = 13 := by
  rw [borderU, finrank_ker_of_surjective_general _ topLeftLinear_surjective,
    finrank_mat7, finrank_mat6]

lemma VNF_eq_sup_emb_borderU :
    VNF K = (KNf K).map (emb6to7Linear K) ⊔ borderU K := by
  apply le_antisymm
  · intro M hM
    have hMtl : topLeftLinear K M ∈ KNf K := mem_VNF M |>.mp hM
    have hborder : M - emb6to7 (topLeftLinear K M) ∈ borderU K := by
      rw [mem_borderU, map_sub, topLeft_emb]
      simp
    have hemb : emb6to7 (topLeftLinear K M) ∈ (KNf K).map (emb6to7Linear K) := by
      exact Submodule.mem_map.mpr ⟨topLeftLinear K M, hMtl, rfl⟩
    have hsum : emb6to7 (topLeftLinear K M) + (M - emb6to7 (topLeftLinear K M)) = M := by
      abel
    rw [← hsum]
    exact Submodule.mem_sup.mpr ⟨_, hemb, _, hborder, rfl⟩
  · intro M hM
    rcases Submodule.mem_sup.mp hM with ⟨A, hA, B, hB, rfl⟩
    have hAmap : ∃ C ∈ KNf K, emb6to7Linear K C = A := Submodule.mem_map.mp hA
    rcases hAmap with ⟨C, hC, rfl⟩
    rw [mem_VNF, map_add, emb6to7Linear_apply, topLeft_emb]
    have hB0 : topLeftLinear K B = 0 := mem_borderU B |>.mp hB
    rw [hB0, add_zero]
    exact hC

lemma disjoint_emb_borderU :
    Disjoint ((KNf K).map (emb6to7Linear K)) (borderU K) := by
  rw [disjoint_iff_inf_le]
  intro M hM
  rcases Submodule.mem_inf.mp hM with ⟨hMemb, hMU⟩
  rcases Submodule.mem_map.mp hMemb with ⟨C, hC, rfl⟩
  have h0 : topLeftLinear K (emb6to7 C) = 0 := mem_borderU _ |>.mp hMU
  rw [topLeft_emb] at h0
  rw [h0]
  ext i j
  simp [emb6to7, emb6to7Linear]

lemma finrank_emb_KNf :
    Module.finrank K ((KNf K).map (emb6to7Linear K)) = 31 := by
  let f : KNf K →ₗ[K] Mat7 K :=
    (emb6to7Linear K).comp (Submodule.subtype (KNf K))
  have hfker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    apply Subtype.ext
    apply emb_injective
    exact hxy
  have hrange : LinearMap.range f = (KNf K).map (emb6to7Linear K) := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      exact Submodule.mem_map.mpr ⟨x, x.2, rfl⟩
    · intro hM
      rcases Submodule.mem_map.mp hM with ⟨C, hC, rfl⟩
      exact ⟨⟨C, hC⟩, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hfker, finrank_bot, add_zero, finrank_KNf] at h
  exact h

lemma finrank_VNF : Module.finrank K (VNF K) = 44 := by
  rw [VNF_eq_sup_emb_borderU]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    ((KNf K).map (emb6to7Linear K)) (borderU K)
  rw [disjoint_emb_borderU.eq_bot, finrank_bot, add_zero] at h
  rw [h, finrank_emb_KNf, finrank_borderU]


/-- The four coordinates `(M₁₃, M₁₄, M₃₃, M₄₃)` on `M_7(K)`. -/
def lowerL7 : Mat7 K →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun k =>
    if k = 0 then entryL 1 3
    else if k = 1 then entryL 1 4
    else if k = 2 then entryL 3 3
    else entryL 4 3

@[simp]
lemma lowerL7_apply_0 (M : Mat7 K) : lowerL7 (K := K) M 0 = M 1 3 := by simp [lowerL7]
@[simp]
lemma lowerL7_apply_1 (M : Mat7 K) : lowerL7 (K := K) M 1 = M 1 4 := by simp [lowerL7]
@[simp]
lemma lowerL7_apply_2 (M : Mat7 K) : lowerL7 (K := K) M 2 = M 3 3 := by simp [lowerL7]
@[simp]
lemma lowerL7_apply_3 (M : Mat7 K) : lowerL7 (K := K) M 3 = M 4 3 := by simp [lowerL7]

/-- Target value `(0,1,0,1)` of the four affine conditions in Lemma `lem:lower`. -/
def lowerTarget : Fin 4 → K := ![0, 1, 0, 1]

/-- The `6 × 6` model of the lift of `y ∈ K⁴` to a point of `V_{K_nf}`. -/
def lowerLift6 (y : Fin 4 → K) : Mat6 K :=
  fun i j =>
    if i = 0 ∧ j = 0 then -y 2
    else if i = 3 ∧ j = 3 then y 2
    else if i = 1 ∧ j = 3 then y 0
    else if i = 1 ∧ j = 4 then y 1
    else if i = 4 ∧ j = 3 then y 3
    else if i = 3 ∧ j = 5 then -y 1
    else if i = 4 ∧ j = 5 then -y 0
    else 0

lemma lowerLift6_mem_KNf (y : Fin 4 → K) : lowerLift6 (K := K) y ∈ KNf K := by
  rw [mem_KNf]
  simp [lowerLift6, Fin.sum_univ_six]

/-- A lift of `y ∈ K⁴` to `V_{K_nf} ⊂ M_7(K)`. -/
def lowerLift (y : Fin 4 → K) : Mat7 K := emb6to7 (lowerLift6 y)

lemma lowerLift_mem_VNF (y : Fin 4 → K) : lowerLift (K := K) y ∈ VNF K := by
  rw [mem_VNF]
  change topLeftLinear K (emb6to7 (lowerLift6 y)) ∈ KNf K
  rw [topLeft_emb]
  exact lowerLift6_mem_KNf y

lemma lowerL7_lowerLift (y : Fin 4 → K) :
    lowerL7 (K := K) (lowerLift y) = y := by
  funext k
  fin_cases k <;> simp [lowerL7, lowerLift, emb6to7, lowerLift6]

/-- The explicit affine space of Lemma `lem:lower`. -/
noncomputable def lowerFlat (K : Type*) [Field K] : AffineSubspace K (Mat7 K) :=
  AffineSubspace.mk' (lowerLift lowerTarget)
    (VNF K ⊓ LinearMap.ker (lowerL7 (K := K)))

lemma mem_lowerFlat (M : Mat7 K) :
    M ∈ lowerFlat K ↔ M ∈ VNF K ∧ lowerL7 (K := K) M = lowerTarget (K := K) := by
  rw [lowerFlat, AffineSubspace.mem_mk']
  have hsub : M -ᵥ lowerLift (K := K) lowerTarget = M - lowerLift (K := K) lowerTarget := rfl
  rw [hsub, Submodule.mem_inf]
  constructor
  · intro h
    have hV : M - lowerLift (K := K) lowerTarget ∈ VNF K := h.1
    have hker : lowerL7 (K := K) (M - lowerLift lowerTarget) = 0 :=
      LinearMap.mem_ker.mp h.2
    have hpV : lowerLift (K := K) lowerTarget ∈ VNF K := lowerLift_mem_VNF lowerTarget
    constructor
    · have hM : M = (M - lowerLift lowerTarget) + lowerLift lowerTarget := by abel
      rw [hM]
      exact Submodule.add_mem _ hV hpV
    · rw [map_sub, lowerL7_lowerLift] at hker
      exact sub_eq_zero.mp hker
  · intro h
    constructor
    · have hM : M - lowerLift (K := K) lowerTarget =
          M + (-(lowerLift lowerTarget)) := by abel
      rw [hM]
      exact Submodule.add_mem _ h.1 (Submodule.neg_mem _ (lowerLift_mem_VNF lowerTarget))
    · rw [LinearMap.mem_ker, map_sub, h.2, lowerL7_lowerLift, sub_self]

/-- Linear equivalence between the direction of `lowerFlat` and the kernel of
`lowerL7` restricted to `V_{K_nf}`. -/
noncomputable def lowerDirEquiv :
    ↥(VNF K ⊓ LinearMap.ker (lowerL7 (K := K))) ≃ₗ[K]
      ↥(LinearMap.ker ((lowerL7 (K := K)).comp (VNF K).subtype)) where
  toFun x :=
    ⟨⟨x.1, x.2.1⟩, by
      have hx : lowerL7 (K := K) x.1 = 0 := LinearMap.mem_ker.mp x.2.2
      simpa [LinearMap.comp_apply] using hx⟩
  invFun y :=
    ⟨y.1.1, ⟨y.1.2, by
      have hy0 : ((lowerL7 (K := K)).comp (VNF K).subtype) y.1 = 0 :=
        LinearMap.mem_ker.mp y.2
      exact LinearMap.mem_ker.mpr (by
        change ((lowerL7 (K := K)).comp (VNF K).subtype) y.1 = 0
        exact hy0)⟩⟩
  map_add' x y := by ext; rfl
  map_smul' a x := by ext; rfl
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

lemma lowerL7_restrict_surjective :
    Function.Surjective ((lowerL7 (K := K)).comp (VNF K).subtype) := by
  intro y
  refine ⟨⟨lowerLift y, lowerLift_mem_VNF y⟩, ?_⟩
  change lowerL7 (K := K) (lowerLift y) = y
  exact lowerL7_lowerLift y

lemma finrank_lowerDir :
    Module.finrank K ↥(VNF K ⊓ LinearMap.ker (lowerL7 (K := K))) = 40 := by
  rw [lowerDirEquiv.finrank_eq]
  rw [finrank_ker_of_surjective_general _ lowerL7_restrict_surjective]
  rw [finrank_VNF, Module.finrank_fin_fun]

/-- Row indices `(1,3,4)` and column indices `(3,4,5)` for the constant minor. -/
def lowerRow : Fin 3 → Fin 7 := fun i =>
  match i.val with | 0 => 1 | 1 => 3 | _ => 4

def lowerCol : Fin 3 → Fin 7 := fun i =>
  match i.val with | 0 => 3 | 1 => 4 | _ => 5

lemma lowerFlat_det_minor :
    ∀ M ∈ lowerFlat K, (M.submatrix lowerRow lowerCol).det = -1 := by
  intro M hM
  rw [mem_lowerFlat] at hM
  rcases hM with ⟨hV, hL⟩
  rw [mem_VNF] at hV
  rw [mem_KNf] at hV
  have h0 : M 1 3 = 0 := by simpa [lowerTarget] using congrFun hL 0
  have h1 : M 1 4 = 1 := by simpa [lowerTarget] using congrFun hL 1
  have h2 : M 3 3 = 0 := by simpa [lowerTarget] using congrFun hL 2
  have h3 : M 4 3 = 1 := by simpa [lowerTarget] using congrFun hL 3
  -- unfold the top-left membership equations on the relevant entries
  have ht := hV.1
  have h02 := hV.2.1
  have h15 := hV.2.2.1
  have h1435 := hV.2.2.2.1
  have h133445 := hV.2.2.2.2
  change M 0 2 = 0 at h02
  change M 1 5 = 0 at h15
  change M 1 4 + M 3 5 = 0 at h1435
  change M 1 3 + M 3 4 + M 4 5 = 0 at h133445
  have h35 : M 3 5 = -1 := by
    rw [h1] at h1435
    linear_combination h1435
  have h45 : M 4 5 = -M 3 4 := by
    rw [h0] at h133445
    linear_combination h133445
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix, lowerRow, lowerCol, h0, h1, h2, h3, h15, h35, h45]

lemma lowerFlat_avoids : AvoidsRankLe2 (lowerFlat K) := by
  intro M hM
  have hdet := lowerFlat_det_minor M hM
  have hdet_ne : (M.submatrix lowerRow lowerCol).det ≠ 0 := by
    rw [hdet]
    norm_num
  have hrank_sub : (M.submatrix lowerRow lowerCol).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero hdet_ne]
    norm_num
  have hle : (M.submatrix lowerRow lowerCol).rank ≤ M.rank :=
    Matrix.rank_submatrix_le_of_finite_width M lowerRow lowerCol
  omega

theorem lem_lower :
    (lowerFlat K : Set (Mat7 K)) ⊆ (VNF K : Set (Mat7 K)) ∧
    Module.finrank K (lowerFlat K).direction = 40 ∧
    AvoidsRankLe2 (lowerFlat K) ∧
    (∀ M ∈ lowerFlat K, (M.submatrix lowerRow lowerCol).det = -1) := by
  refine ⟨?_, ?_, lowerFlat_avoids, lowerFlat_det_minor⟩
  · intro M hM
    exact (mem_lowerFlat M).mp hM |>.1
  · rw [lowerFlat, AffineSubspace.direction_mk']
    exact finrank_lowerDir


theorem lem_affine_fibre {c : ℕ} (V : Submodule K (Mat7 K))
    (π : V →ₗ[K] (Fin c → K)) (hπ : Function.Surjective π) (b : Fin c → K) :
    ({v : V | π v = b} ∩ {v : V | v.1.rank ≤ 2} = ∅) ↔
      b ≠ 0 ∧ ¬ ∃ x : V, x.1.rank ≤ 2 ∧ π x = b := by
  constructor
  · intro h
    constructor
    · intro hb
      have hzero : (0 : V) ∈ ({v : V | π v = b} ∩ {v : V | v.1.rank ≤ 2}) := by
        constructor
        · simp [hb]
        · simp [RankLe2]
      rw [h] at hzero
      exact hzero
    · rintro ⟨x, hxrank, hxb⟩
      have hmem : x ∈ ({v : V | π v = b} ∩ {v : V | v.1.rank ≤ 2}) := ⟨hxb, hxrank⟩
      rw [h] at hmem
      exact hmem
  · rintro ⟨hb, hno⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    exact hno ⟨x, h2, h1⟩

lemma borderU_le_VNF : borderU K ≤ VNF K := by
  intro M hM
  rw [mem_VNF]
  have h0 : topLeftLinear K M = 0 := (mem_borderU M).mp hM
  rw [h0]
  exact (KNf K).zero_mem

/-- Inclusion of the border space into `V_{K_nf}`. -/
def borderUtoVNF (K : Type*) [Field K] : borderU K →ₗ[K] VNF K where
  toFun B := ⟨B.1, borderU_le_VNF B.2⟩
  map_add' B C := by ext; rfl
  map_smul' a B := by ext; rfl

lemma finrank_span_singleton_le_one (x : Fin 7 → K) :
    Module.finrank K ↥(Submodule.span K ({x} : Set (Fin 7 → K))) ≤ 1 := by
  have hrange : LinearMap.range (LinearMap.toSpanSingleton K (Fin 7 → K) x) =
      Submodule.span K ({x} : Set (Fin 7 → K)) := by
    ext y
    simp [LinearMap.mem_range, Submodule.mem_span_singleton]
  rw [← hrange]
  calc Module.finrank K ↥(LinearMap.range (LinearMap.toSpanSingleton K (Fin 7 → K) x))
      ≤ Module.finrank K K := LinearMap.finrank_range_le _
    _ = 1 := by simp

lemma border_rank_le_two {M : Mat7 K} (hM : M ∈ borderU K) : M.rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_col]
  let e6 : Fin 7 → K := fun i => if i = 6 then 1 else 0
  let lastCol : Fin 7 → K := M.col 6
  have hspan : Submodule.span K (Set.range M.col) ≤
      Submodule.span K {e6} ⊔ Submodule.span K {lastCol} := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = 6
    · subst hj
      exact Submodule.mem_sup_right (Submodule.subset_span (by simp [lastCol]))
    · have hval : (j : ℕ) < 6 := by
        have hjlt : (j : ℕ) < 7 := j.isLt
        have hjne : (j : ℕ) ≠ 6 := by
          intro h; apply hj; ext; exact h
        omega
      have hcol : M.col j = (M 6 j) • e6 := by
        funext i
        by_cases hi6 : i = 6
        · subst hi6
          simp [Matrix.col, e6]
        · have hilt : (i : ℕ) < 6 := by
            have hi_ne : (i : ℕ) ≠ 6 := by intro h; apply hi6; ext; exact h
            have hi7 := i.isLt
            omega
          have h0 : topLeftLinear K M = 0 := (mem_borderU M).mp hM
          have hval0 := congrFun (congrFun h0 ⟨i, hilt⟩) ⟨j, hval⟩
          have hMij : M i j = 0 := by
            simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval0
          simp [Matrix.col, hMij, e6, hi6]
      rw [hcol]
      exact Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e6])))
  have hfin_sup : Module.finrank K ↥(Submodule.span K {e6} ⊔
      Submodule.span K ({lastCol} : Set (Fin 7 → K))) ≤ 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K ({e6} : Set (Fin 7 → K)))
      (Submodule.span K ({lastCol} : Set (Fin 7 → K)))
    have h1 := finrank_span_singleton_le_one (K := K) e6
    have h2 := finrank_span_singleton_le_one (K := K) lastCol
    omega
  exact le_trans (Submodule.finrank_mono hspan) hfin_sup

/-- Case `s = 3` of the reduction (Lemma `lem:s3`). -/
theorem lem_s3 (π : VNF K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hs : Module.finrank K (LinearMap.range (π.comp (borderUtoVNF K))) = 3) :
    ∃ M : VNF K, π M = b ∧ M.1.rank ≤ 2 := by
  have hrange : LinearMap.range (π.comp (borderUtoVNF K)) = ⊤ := by
    by_contra hne
    have hlt := Submodule.finrank_lt (K := K) (V := Fin 3 → K) hne
    rw [hs] at hlt
    simp [Module.finrank_fin_fun] at hlt
  have hsurj : Function.Surjective (π.comp (borderUtoVNF K)) :=
    (LinearMap.range_eq_top.mp hrange)
  rcases hsurj b with ⟨B, hB⟩
  refine ⟨borderUtoVNF K B, hB, ?_⟩
  exact border_rank_le_two B.2


/-! ## Concrete F₂ objects and precise statements of the computational lemmas -/

/-- The field `F₂` used in the N11 paper. -/
abbrev F2 : Type := ZMod 2

/-- The trace pairing representative of a linear functional on `K_nf`. -/
def traceDotL (F : Mat6 K) : Mat6 K →ₗ[K] K where
  toFun A := ∑ i, ∑ j, F i j * A i j
  map_add' A B := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    simp [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Restriction of the trace pairing to `K_nf`. -/
def dualRep (F : Mat6 K) : Module.Dual K (KNf K) :=
  (traceDotL (K := K) F).comp (KNf K).subtype

/-- `IsTwoPlane V` means `dim V = 2` inside `F₂^6`. -/
def IsTwoPlane (V : Submodule F2 (Fin 6 → F2)) : Prop :=
  Module.finrank F2 V = 2

/-- `α` vanishes on the subspace `L_V = K_nf ∩ {A : col A ⊆ V}`. -/
def Kills (α : Module.Dual F2 (KNf F2)) (V : Submodule F2 (Fin 6 → F2)) : Prop :=
  ∀ A : KNf F2, (∀ j : Fin 6, A.1.col j ∈ V) → α A = 0

/-- The kill count `κ(α)` of a functional `α` on `K_nf`. -/
noncomputable def kappa (α : Module.Dual F2 (KNf F2)) : ℕ :=
  Nat.card {V : Submodule F2 (Fin 6 → F2) // IsTwoPlane V ∧ Kills α V}

/-- The coset of `α` under the trace pairing contains no matrix of rank at most two. -/
def CosetNoRankLe2 (α : Module.Dual F2 (KNf F2)) : Prop :=
  ∀ F : Mat6 F2, dualRep (K := F2) F = α → 3 ≤ F.rank

/-- Four functionals are the corners of an affine plane in the dual space.
The paper normalizes the target of a codimension-three slice so that the four
corners are `f₁, f₁+f₂, f₁+f₃, f₁+f₂+f₃`, which forces them to be four
distinct nonzero functionals summing to zero (equivalently, any three are
linearly independent).  The conditions `a,b,c,d ≠ 0` are essential: a
"plane" containing `0` would be killed trivially by the zero functional. -/
def AffinePlaneCorners (a b c d : Module.Dual F2 (KNf F2)) : Prop :=
  a + b + c + d = 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0

/-- The number of rank-one matrices in `K_nf`. -/
def rankOneCount : Prop :=
  Nat.card {A : KNf F2 // A.1.rank = 1} = 385

/-- The rank-one span `L_0 ⊂ K_nf`. -/
noncomputable def L0 : Submodule F2 (KNf F2) :=
  Submodule.span F2 {A : KNf F2 | A.1.rank = 1}

/-- Complementary rank-one points for the pair `(μ,ν)`. -/
noncomputable def complementSpan (μ ν : Fin 6 → F2) : Submodule F2 (KNf F2) :=
  Submodule.span F2 {A : KNf F2 | A.1.rank = 1 ∧
    (Matrix.vecMul ν A.1 ≠ 0 ∨ Matrix.mulVec A.1 μ ≠ 0)}

/-- Complementary rank-one points together with the rank-two matrices selected by
`(μ,ν)`. -/
noncomputable def exceptionSpan (μ ν : Fin 6 → F2) : Submodule F2 (KNf F2) :=
  complementSpan μ ν ⊔ Submodule.span F2 {A : KNf F2 | A.1.rank = 2 ∧
    Matrix.vecMul ν A.1 ≠ 0 ∧ Matrix.mulVec A.1 μ ≠ 0}

/-- Exceptional ordered pairs `(μ,ν)`. -/
def IsExceptional (μ ν : Fin 6 → F2) : Prop :=
  complementSpan μ ν ≠ L0

/-- Lemma `lem:kappa-128` (stated, not proved). -/
def lem_kappa_128 : Prop :=
  ∀ α : Module.Dual F2 (KNf F2), CosetNoRankLe2 α → kappa α ≤ 128

/-- Lemma `lem:highkill` (stated, not proved). -/
def lem_highkill : Prop :=
  Nat.card {α : Module.Dual F2 (KNf F2) // 150 ≤ kappa α} = 4008

/-- Proposition `prop:no-cover` (stated, not proved). -/
def prop_no_cover : Prop :=
  ∀ a b c d : Module.Dual F2 (KNf F2), AffinePlaneCorners a b c d →
    ¬ (∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V)

/-- No affine codimension-three subspace of `K_nf` avoids rank at most two. -/
def AvoidsKNfCodim3 : Prop :=
  ∀ S : AffineSubspace F2 (Mat6 F2),
    (↑S : Set (Mat6 F2)) ⊆ ↑(KNf F2) →
    (↑S : Set (Mat6 F2)).Nonempty →
    Module.finrank F2 S.direction = 28 →
    ¬ AvoidsRankLe2 S

/-- Corollary `cor:no-s0` (stated, not proved). -/
def cor_no_s0 : Prop := AvoidsKNfCodim3

/-- The fibre `π⁻¹(b)` avoids rank at most two. -/
def FiberAvoids (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2) : Prop :=
  ∀ M : VNF F2, π M = b → 3 ≤ M.1.rank

/-- Dimension `s = dim π(U)` of the border image. -/
noncomputable def borderImageDim (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) : ℕ :=
  Module.finrank F2 (LinearMap.range (π.comp (borderUtoVNF F2)))

/-- Proposition `prop:no-s1` (stated, not proved). -/
def prop_no_s1 : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 1 → ¬ FiberAvoids π b

/-- Proposition `prop:no-s2` (stated, not proved). -/
def prop_no_s2 : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 2 → ¬ FiberAvoids π b

/-- Embedding of `K_nf` as the top-left block of `V_{K_nf}`. -/
def KNftoVNF (K : Type*) [Field K] : KNf K →ₗ[K] VNF K where
  toFun A := ⟨emb6to7 A.1, by
    rw [mem_VNF]
    change topLeftLinear K (emb6to7 A.1) ∈ KNf K
    rw [topLeft_emb]
    exact A.2⟩
  map_add' A B := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;> simp [emb6to7, hi, hj]
  map_smul' a A := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;> simp [emb6to7, hi, hj]

/-- The set `S_K` of a slice of codimension two in `K_nf`, for `s = 1`.
The quotient map `q : F₂³ →ₗ[F₂] (Fin 2 → F₂)` has kernel `W = π(U)` of
dimension one, so `S_K = {A ∈ K_nf : q (π A) = q b}` is cut out by the two
quotient equations.  (The earlier draft in this file used a scalar `q`
whose kernel would have dimension two, which is impossible for `s = 1`.) -/
def SKSet (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2)) : Set (KNf F2) :=
  {A | q (π (KNftoVNF F2 A)) = q b}

/-- Lemma `lem:s1-rank-one`: the `s = 1` slice `S_K` contains no rank-one
matrix. -/
def lem_s1_rank_one : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2)),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 1 →
    Function.Surjective q →
    LinearMap.ker q = LinearMap.range (π.comp (borderUtoVNF F2)) →
    q b ≠ 0 → FiberAvoids π b →
    ∀ A : KNf F2, q (π (KNftoVNF F2 A)) = q b → A.1.rank ≠ 1

/-- A rank-one `6 × 6` matrix `u vᵀ`. -/
def rankOneMatrix (u v : Fin 6 → K) : Mat6 K :=
  fun i j => u i * v j

/-- The `7 × 7` border completion of `A` by `(b,c,d)`. -/
def borderCompletion (A : Mat6 K) (b c : Fin 6 → K) (d : K) : Mat7 K :=
  fun i j =>
    if hi : i.val < 6 then
      if hj : j.val < 6 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else b ⟨i.val, hi⟩
    else
      if hj : j.val < 6 then c ⟨j.val, hj⟩ else d

/-- Lemma `lem:s2-rank-one` (stated, not proved). -/
def lem_s2_rank_one : Prop :=
  ∀ (u v : Fin 6 → F2),
    (rankOneMatrix (K := F2) u v).rank = 1 →
    ∀ (b c : Fin 6 → F2) (d : F2),
      (borderCompletion (rankOneMatrix (K := F2) u v) b c d).rank ≤ 2 ↔
        ((∃ a : F2, b = a • u) ∨ (∃ a : F2, c = a • v))

/-- Lemma `lem:exceptions` (stated, not proved). -/
def lem_exceptions : Prop :=
  rankOneCount ∧
  Module.finrank F2 L0 = 28 ∧
  Nat.card {p : (Fin 6 → F2) × (Fin 6 → F2) //
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsExceptional p.1 p.2} = 19 ∧
  (∀ μ ν : Fin 6 → F2, μ ≠ 0 → ν ≠ 0 → IsExceptional μ ν →
    Module.finrank F2 (exceptionSpan μ ν) = 31) ∧
  (∀ μ ν : Fin 6 → F2, μ ≠ 0 → ν ≠ 0 → ¬ IsExceptional μ ν →
    complementSpan μ ν = L0)

/-- The value `m_{F₂}(N₁₁)` in the normal-form matrix model. -/
noncomputable def mF2N11 : ℕ := mValue (VNF (K := F2))

/-- Theorem `thm:n11-main` (stated; not proved unconditionally). -/
def thm_n11_main : Prop := mF2N11 = 40

end N11
end ZpdAffineRank
