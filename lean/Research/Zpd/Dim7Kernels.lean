import Research.Zpd.Foundation

/-!
# Kernel normal forms for 7-dimensional algebras with `dim A^2 = 5`

This file formalises the matrix normal forms `K_A, K_A', K_A'', K_B, K_C`
from Theorem `thm:kernels` of the paper *Affine Rank Avoidance in
Seven-Dimensional Algebras with dim A^2 = 5*, together with the explicit
multiplication-kernel calculation for each of the 13 model classes
`R_2, R_3a, R_3b, R_3c, R_3d, R_4i, R_4p, R_6` and
`N_all, N_mn, N_ml, N_nl, N_dist`.

The matrices below represent the multiplication map `β : X₁ ⊗ Y₁ → A²`
in the bases displayed in the paper; `Fin 3 × Fin 3` indexes the basis
`x_i ⊗ y_j`.  Left-right equivalence is the action `M ↦ P M Q` by
invertible `3 × 3` matrices.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

open Matrix
open scoped Matrix

namespace ZpdDim7

abbrev M3 (K : Type*) := Matrix (Fin 3) (Fin 3) K

variable {K : Type*} [Field K]

/-! ## The five normal forms -/

def KA : Submodule K (M3 K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0}
  add_mem' := by
    rintro M N ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨a1,a2,a3,a4,a5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5]

@[simp] lemma mem_KA {M : M3 K} : M ∈ KA ↔
    M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 := Iff.rfl

def KAp : Submodule K (M3 K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0}
  add_mem' := by
    rintro M N ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨a1,a2,a3,a4,a5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5]

@[simp] lemma mem_KAp {M : M3 K} : M ∈ KAp ↔
    M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 := Iff.rfl

def KApp : Submodule K (M3 K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  add_mem' := by
    rintro M N ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨a1,a2,a3,a4,a5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5]

@[simp] lemma mem_KApp {M : M3 K} : M ∈ KApp ↔
    M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := Iff.rfl

def KB : Submodule K (M3 K) where
  carrier := {M | M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  add_mem' := by
    rintro M N ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨a1,a2,a3,a4,a5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5]

@[simp] lemma mem_KB {M : M3 K} : M ∈ KB ↔
    M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 := Iff.rfl

def KC : Submodule K (M3 K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 0 1 = M 1 0}
  add_mem' := by
    rintro M N ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  zero_mem' := by simp
  smul_mem' := by
    rintro c M ⟨a1,a2,a3,a4,a5⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a1,a2,a3,a4,a5]

@[simp] lemma mem_KC {M : M3 K} : M ∈ KC ↔
    M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 0 1 = M 1 0 := Iff.rfl

/-! ## Left-right action and transpose -/

def lrMap (P Q : M3 K) : M3 K →ₗ[K] M3 K where
  toFun M := P * M * Q
  map_add' := by intro M N; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intro c M; simp [Matrix.mul_smul, Matrix.smul_mul]

def LeftRightEquiv (Ksub Lsub : Submodule K (M3 K)) : Prop :=
  ∃ P Q : M3 K, P.det ≠ 0 ∧ Q.det ≠ 0 ∧
    ∀ M : M3 K, M ∈ Lsub ↔ lrMap P Q M ∈ Ksub

/-! ## Explicit invertible 3×3 matrices used in the reductions -/

def swap01 : M3 K := Matrix.of fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0

def swap12 : M3 K := Matrix.of fun i j =>
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

def perm301 : M3 K := Matrix.of fun i j =>
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

def perm301T : M3 K := (perm301 (K := K)).transpose

def diagSign : M3 K := Matrix.of fun i j =>
  if i = j then (if i = 1 then (-1 : K) else 1) else 0

def leftN1 : M3 K := Matrix.of fun i j =>
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
    (if i = 1 then (-1 : K) else 1) else 0

def rightN2 : M3 K := Matrix.of fun i j =>
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) then 1
  else if i = 2 ∧ j = 1 then (-1 : K) else 0

def rightN3 : M3 K := Matrix.of fun i j =>
  if i = 0 ∧ j = 0 then (-1 : K)
  else if i = 1 ∧ j = 0 then (-1 : K)
  else if i = 1 ∧ j = 2 then 1
  else if i = 2 ∧ j = 1 then 1 else 0

lemma swap01_det : (swap01 (K := K)).det ≠ 0 := by simp [swap01, Matrix.det_fin_three]
lemma swap12_det : (swap12 (K := K)).det ≠ 0 := by simp [swap12, Matrix.det_fin_three]
lemma perm301_det : (perm301 (K := K)).det ≠ 0 := by simp [perm301, Matrix.det_fin_three]
lemma perm301T_det : (perm301T (K := K)).det ≠ 0 := by
  simpa [perm301T, Matrix.det_transpose] using perm301_det
lemma diagSign_det : (diagSign (K := K)).det ≠ 0 := by simp [diagSign, Matrix.det_fin_three]
lemma leftN1_det : (leftN1 (K := K)).det ≠ 0 := by simp [leftN1, Matrix.det_fin_three]
lemma rightN2_det : (rightN2 (K := K)).det ≠ 0 := by simp [rightN2, Matrix.det_fin_three]
lemma rightN3_det : (rightN3 (K := K)).det ≠ 0 := by simp [rightN3, Matrix.det_fin_three]

/-! ## The multiplication maps `β` for the model classes -/

def eLM (i j : Fin 3) : M3 K →ₗ[K] K where
  toFun M := M i j
  map_add' := by intro M N; rfl
  map_smul' := by intro c M; rfl

def mkBeta (f : Fin 5 → (M3 K →ₗ[K] K)) : M3 K →ₗ[K] (Fin 5 → K) where
  toFun M k := f k M
  map_add' := by intro M N; funext k; exact (f k).map_add M N
  map_smul' := by intro c M; funext k; exact (f k).map_smul c M

/-- `R_2`: bases `X₁=(e,y₁,y₂)`, `Y₁=(e,x₁,x₂)`. -/
def betaR2 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 0 2
    | 3 => eLM 1 0 | 4 => eLM 2 0

/-- `R_3a`: bases `X₁=(e₁,e₂,y)`, `Y₁=(e₁,e₂,x)`. -/
def betaR3a : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 2 | 2 => eLM 1 1
    | 3 => eLM 2 0 | 4 => eLM 2 2

/-- `R_3b`: bases `X₁=(e,y₁,y₂)`, `Y₁=(e,x,y₀)`. -/
def betaR3b : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 1 0
    | 3 => eLM 1 1 | 4 => eLM 2 0

/-- `R_3c`, the reversed multiplication of `R_3b`:
bases `X₁=(e,x₁,x₂)`, `Y₁=(e,x₁,x₂)`. -/
def betaR3c : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 0 2
    | 3 => eLM 1 0 | 4 => eLM 1 1

/-- `R_3d`: bases `X₁=(e,ε,y)`, `Y₁=(e,ε,x)`; the collision `eε=εe`. -/
def betaR3d : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 + eLM 1 0 | 2 => eLM 0 2
    | 3 => eLM 2 0 | 4 => eLM 2 2

/-- `R_4i` and `R_4p`: the chosen bases `X₁=(e,y,u₁)`, `Y₁=(e,x,u₂)` (resp.
`Y₁=(e,x,u₁)`) give the same coordinate map. -/
def betaR4 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 1 0
    | 3 => eLM 1 1 | 4 => eLM 2 2

/-- `R_6`: bases `X₁=Y₁=(e,x,y)`. -/
def betaR6 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 1 1 | 2 => eLM 1 2
    | 3 => eLM 2 1 | 4 => eLM 2 2

/-- `N_all` and `N_ml`: the two products whose images collide in `Kw`. -/
def betaN1 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 1 0
    | 3 => eLM 1 1 | 4 => eLM 0 2 + eLM 2 0

/-- `N_mn` and `N_nl`. -/
def betaN2 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 1 0
    | 3 => eLM 1 1 | 4 => eLM 0 2 + eLM 2 1

/-- `N_dist`: three products in `V·V` collide in `Kw`. -/
def betaN3 : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 1 | 2 => eLM 1 0
    | 3 => eLM 1 1 | 4 => eLM 0 2 + eLM 2 0 + eLM 2 1

/-! ## Membership in the explicit kernels -/

lemma mem_ker_betaR2 {M : M3 K} :
    M ∈ LinearMap.ker betaR2 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 := by
  simp only [LinearMap.mem_ker, betaR2, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 0 2 = 0; exact h2
    · change M 1 0 = 0; exact h3
    · change M 2 0 = 0; exact h4

lemma mem_ker_betaR3a {M : M3 K} :
    M ∈ LinearMap.ker betaR3a ↔
      M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 := by
  simp only [LinearMap.mem_ker, betaR3a, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 2 = 0; exact h1
    · change M 1 1 = 0; exact h2
    · change M 2 0 = 0; exact h3
    · change M 2 2 = 0; exact h4

lemma mem_ker_betaR3b {M : M3 K} :
    M ∈ LinearMap.ker betaR3b ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 := by
  simp only [LinearMap.mem_ker, betaR3b, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 1 0 = 0; exact h2
    · change M 1 1 = 0; exact h3
    · change M 2 0 = 0; exact h4

lemma mem_ker_betaR3c {M : M3 K} :
    M ∈ LinearMap.ker betaR3c ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
  simp only [LinearMap.mem_ker, betaR3c, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 0 2 = 0; exact h2
    · change M 1 0 = 0; exact h3
    · change M 1 1 = 0; exact h4

lemma mem_ker_betaR3d {M : M3 K} :
    M ∈ LinearMap.ker betaR3d ↔
      M 0 0 = 0 ∧ M 0 1 + M 1 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 := by
  simp only [LinearMap.mem_ker, betaR3d, mkBeta, eLM, LinearMap.add_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 + M 1 0 = 0; exact h1
    · change M 0 2 = 0; exact h2
    · change M 2 0 = 0; exact h3
    · change M 2 2 = 0; exact h4

lemma mem_ker_betaR4 {M : M3 K} :
    M ∈ LinearMap.ker betaR4 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 2 = 0 := by
  simp only [LinearMap.mem_ker, betaR4, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 1 0 = 0; exact h2
    · change M 1 1 = 0; exact h3
    · change M 2 2 = 0; exact h4

lemma mem_ker_betaR6 {M : M3 K} :
    M ∈ LinearMap.ker betaR6 ↔
      M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 := by
  simp only [LinearMap.mem_ker, betaR6, mkBeta, eLM]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 1 1 = 0; exact h1
    · change M 1 2 = 0; exact h2
    · change M 2 1 = 0; exact h3
    · change M 2 2 = 0; exact h4

lemma mem_ker_betaN1 {M : M3 K} :
    M ∈ LinearMap.ker betaN1 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 0 2 + M 2 0 = 0 := by
  simp only [LinearMap.mem_ker, betaN1, mkBeta, eLM, LinearMap.add_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 1 0 = 0; exact h2
    · change M 1 1 = 0; exact h3
    · change M 0 2 + M 2 0 = 0; exact h4

lemma mem_ker_betaN2 {M : M3 K} :
    M ∈ LinearMap.ker betaN2 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 0 2 + M 2 1 = 0 := by
  simp only [LinearMap.mem_ker, betaN2, mkBeta, eLM, LinearMap.add_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 1 0 = 0; exact h2
    · change M 1 1 = 0; exact h3
    · change M 0 2 + M 2 1 = 0; exact h4

lemma mem_ker_betaN3 {M : M3 K} :
    M ∈ LinearMap.ker betaN3 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧
        M 0 2 + M 2 0 + M 2 1 = 0 := by
  simp only [LinearMap.mem_ker, betaN3, mkBeta, eLM, LinearMap.add_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 1 = 0; exact h1
    · change M 1 0 = 0; exact h2
    · change M 1 1 = 0; exact h3
    · change M 0 2 + M 2 0 + M 2 1 = 0; exact h4

/-! ## Kernel normal forms for the 13 classes -/

lemma ker_betaR2_eq_KA : LinearMap.ker (betaR2 (K := K)) = KA := by
  ext M; rw [mem_ker_betaR2, mem_KA]

lemma ker_betaR3b_eq_KAp : LinearMap.ker (betaR3b (K := K)) = KAp := by
  ext M; rw [mem_ker_betaR3b, mem_KAp]

lemma ker_betaR3c_eq_KApp : LinearMap.ker (betaR3c (K := K)) = KApp := by
  ext M; rw [mem_ker_betaR3c, mem_KApp]

lemma ker_betaR6_eq_KB : LinearMap.ker (betaR6 (K := K)) = KB := by
  ext M; rw [mem_ker_betaR6, mem_KB]

lemma ker_betaR3a_lr_KB : LeftRightEquiv (K := K) KB (LinearMap.ker betaR3a) := by
  refine ⟨swap01 (K := K), swap01 (K := K), swap01_det, swap01_det, ?_⟩
  intro M
  rw [mem_ker_betaR3a, mem_KB]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h00 : (swap01 (K := K) * M * swap01 (K := K)) 0 0 = M 1 1 := by simp [swap01, Matrix.mul_apply]
  have h11 : (swap01 (K := K) * M * swap01 (K := K)) 1 1 = M 0 0 := by simp [swap01, Matrix.mul_apply]
  have h12 : (swap01 (K := K) * M * swap01 (K := K)) 1 2 = M 0 2 := by simp [swap01, Matrix.mul_apply]
  have h21 : (swap01 (K := K) * M * swap01 (K := K)) 2 1 = M 2 0 := by simp [swap01, Matrix.mul_apply]
  have h22 : (swap01 (K := K) * M * swap01 (K := K)) 2 2 = M 2 2 := by simp [swap01, Matrix.mul_apply]
  rw [h00,h11,h12,h21,h22]
  constructor
  · intro h; exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro h; exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2⟩

lemma ker_betaR4_lr_KB : LeftRightEquiv (K := K) KB (LinearMap.ker betaR4) := by
  refine ⟨perm301 (K := K), perm301T (K := K), perm301_det, perm301T_det, ?_⟩
  intro M
  rw [mem_ker_betaR4, mem_KB]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  have e00 : (perm301 (K := K) * M * perm301T (K := K)) 0 0 = M 2 2 := by
    simp [perm301, perm301T, Matrix.mul_apply]
  have e11 : (perm301 (K := K) * M * perm301T (K := K)) 1 1 = M 0 0 := by
    simp [perm301, perm301T, Matrix.mul_apply]
  have e12 : (perm301 (K := K) * M * perm301T (K := K)) 1 2 = M 0 1 := by
    simp [perm301, perm301T, Matrix.mul_apply]
  have e21 : (perm301 (K := K) * M * perm301T (K := K)) 2 1 = M 1 0 := by
    simp [perm301, perm301T, Matrix.mul_apply]
  have e22 : (perm301 (K := K) * M * perm301T (K := K)) 2 2 = M 1 1 := by
    simp [perm301, perm301T, Matrix.mul_apply]
  rw [e00,e11,e12,e21,e22]
  constructor
  · intro h; exact ⟨h.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro h; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩

lemma ker_betaR3d_lr_KC : LeftRightEquiv (K := K) KC (LinearMap.ker betaR3d) := by
  refine ⟨diagSign (K := K), 1, diagSign_det, by simp, ?_⟩
  intro M
  rw [mem_ker_betaR3d, mem_KC]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]
  have h00 : (diagSign (K := K) * M) 0 0 = M 0 0 := by
    simp [diagSign, Matrix.mul_apply]
  have h02 : (diagSign (K := K) * M) 0 2 = M 0 2 := by
    simp [diagSign, Matrix.mul_apply]
  have h20 : (diagSign (K := K) * M) 2 0 = M 2 0 := by
    simp [diagSign, Matrix.mul_apply]
  have h22 : (diagSign (K := K) * M) 2 2 = M 2 2 := by
    simp [diagSign, Matrix.mul_apply]
  have h01 : (diagSign (K := K) * M) 0 1 = M 0 1 := by
    simp [diagSign, Matrix.mul_apply]
  have h10 : (diagSign (K := K) * M) 1 0 = - M 1 0 := by
    simp [diagSign, Matrix.mul_apply]
  rw [h00,h02,h20,h22,h01,h10]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,c,d,e,?_⟩
    linear_combination b
  · rintro ⟨a,c,d,e,b⟩
    refine ⟨a,?_,c,d,e⟩
    rw [b]; simp

lemma ker_betaN1_lr_KC : LeftRightEquiv (K := K) KC (LinearMap.ker betaN1) := by
  refine ⟨leftN1 (K := K), swap12 (K := K), leftN1_det, swap12_det, ?_⟩
  intro M
  rw [mem_ker_betaN1, mem_KC]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h00 : (leftN1 (K := K) * M * swap12 (K := K)) 0 0 = M 0 0 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  have h02 : (leftN1 (K := K) * M * swap12 (K := K)) 0 2 = M 0 1 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  have h20 : (leftN1 (K := K) * M * swap12 (K := K)) 2 0 = M 1 0 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  have h22 : (leftN1 (K := K) * M * swap12 (K := K)) 2 2 = M 1 1 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  have h01 : (leftN1 (K := K) * M * swap12 (K := K)) 0 1 = M 0 2 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  have h10 : (leftN1 (K := K) * M * swap12 (K := K)) 1 0 = - M 2 0 := by
    simp [leftN1, swap12, Matrix.mul_apply]
  rw [h00,h02,h20,h22,h01,h10]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,b,c,d,?_⟩
    linear_combination e
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,b,c,d,?_⟩
    rw [e]; simp

lemma ker_betaN2_lr_KC : LeftRightEquiv (K := K) KC (LinearMap.ker betaN2) := by
  refine ⟨swap12 (K := K), rightN2 (K := K), swap12_det, rightN2_det, ?_⟩
  intro M
  rw [mem_ker_betaN2, mem_KC]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h00 : (swap12 (K := K) * M * rightN2 (K := K)) 0 0 = M 0 1 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  have h02 : (swap12 (K := K) * M * rightN2 (K := K)) 0 2 = M 0 0 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  have h20 : (swap12 (K := K) * M * rightN2 (K := K)) 2 0 = M 1 1 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  have h22 : (swap12 (K := K) * M * rightN2 (K := K)) 2 2 = M 1 0 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  have h01 : (swap12 (K := K) * M * rightN2 (K := K)) 0 1 = - M 0 2 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  have h10 : (swap12 (K := K) * M * rightN2 (K := K)) 1 0 = M 2 1 := by
    simp [swap12, rightN2, Matrix.mul_apply]
  rw [h00,h02,h20,h22,h01,h10]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨b,a,d,c,?_⟩
    linear_combination -e
  · rintro ⟨b,a,d,c,e⟩
    refine ⟨a,b,c,d,?_⟩
    linear_combination -e

lemma ker_betaN3_lr_KC : LeftRightEquiv (K := K) KC (LinearMap.ker betaN3) := by
  refine ⟨swap12 (K := K), rightN3 (K := K), swap12_det, rightN3_det, ?_⟩
  intro M
  rw [mem_ker_betaN3, mem_KC]
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h00 : (swap12 (K := K) * M * rightN3 (K := K)) 0 0 = -(M 0 0 + M 0 1) := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [add_comm]
  have h02 : (swap12 (K := K) * M * rightN3 (K := K)) 0 2 = M 0 1 := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
  have h20 : (swap12 (K := K) * M * rightN3 (K := K)) 2 0 = -(M 1 0 + M 1 1) := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [add_comm]
  have h22 : (swap12 (K := K) * M * rightN3 (K := K)) 2 2 = M 1 1 := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
  have h01 : (swap12 (K := K) * M * rightN3 (K := K)) 0 1 = M 0 2 := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
  have h10 : (swap12 (K := K) * M * rightN3 (K := K)) 1 0 = -(M 2 0 + M 2 1) := by
    simp [swap12, rightN3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [add_comm]
  rw [h00,h02,h20,h22,h01,h10]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨by simp [a,b], b, by simp [c,d], d, ?_⟩
    linear_combination e
  · rintro ⟨hn0, hb, hn2, hd, heq⟩
    refine ⟨?_, hb, ?_, hd, ?_⟩
    · have h := hn0
      rw [hb] at h
      simpa using h
    · have h := hn2
      rw [hd] at h
      simpa using h
    · linear_combination heq

/-! ## Dimension of the normal forms -/

/-- The kernel of `betaC` is the Type C normal form. -/
def betaC : M3 K →ₗ[K] (Fin 5 → K) :=
  mkBeta fun k => match k with
    | 0 => eLM 0 0 | 1 => eLM 0 2 | 2 => eLM 2 0
    | 3 => eLM 2 2 | 4 => eLM 0 1 - eLM 1 0

lemma mem_ker_betaC {M : M3 K} :
    M ∈ LinearMap.ker betaC ↔
      M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 0 1 - M 1 0 = 0 := by
  simp only [LinearMap.mem_ker, betaC, mkBeta, eLM, LinearMap.sub_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2;
      exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext k; fin_cases k
    · change M 0 0 = 0; exact h0
    · change M 0 2 = 0; exact h1
    · change M 2 0 = 0; exact h2
    · change M 2 2 = 0; exact h3
    · change M 0 1 - M 1 0 = 0; exact h4

lemma ker_betaC_eq_KC : LinearMap.ker (betaC (K := K)) = KC := by
  ext M
  rw [mem_ker_betaC, mem_KC]
  simp [sub_eq_zero]

lemma KApp_mem_iff_transpose_KAp {M : M3 K} : M ∈ KApp ↔ Mᵀ ∈ KAp := by
  simp [KAp, KApp, Matrix.transpose_apply]
  tauto

lemma betaR2_surjective : Function.Surjective (betaR2 (K := K)) := by
  intro y
  let M : M3 K := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 0 ∧ j = 1 then y 1
    else if i = 0 ∧ j = 2 then y 2
    else if i = 1 ∧ j = 0 then y 3
    else if i = 2 ∧ j = 0 then y 4 else 0
  refine ⟨M, ?_⟩
  funext k; fin_cases k
  · change M 0 0 = y 0; simp [M]
  · change M 0 1 = y 1; simp [M]
  · change M 0 2 = y 2; simp [M]
  · change M 1 0 = y 3; simp [M]
  · change M 2 0 = y 4; simp [M]

lemma betaR3b_surjective : Function.Surjective (betaR3b (K := K)) := by
  intro y
  let M : M3 K := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 0 ∧ j = 1 then y 1
    else if i = 1 ∧ j = 0 then y 2
    else if i = 1 ∧ j = 1 then y 3
    else if i = 2 ∧ j = 0 then y 4 else 0
  refine ⟨M, ?_⟩
  funext k; fin_cases k
  · change M 0 0 = y 0; simp [M]
  · change M 0 1 = y 1; simp [M]
  · change M 1 0 = y 2; simp [M]
  · change M 1 1 = y 3; simp [M]
  · change M 2 0 = y 4; simp [M]

lemma betaR3c_surjective : Function.Surjective (betaR3c (K := K)) := by
  intro y
  let M : M3 K := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 0 ∧ j = 1 then y 1
    else if i = 0 ∧ j = 2 then y 2
    else if i = 1 ∧ j = 0 then y 3
    else if i = 1 ∧ j = 1 then y 4 else 0
  refine ⟨M, ?_⟩
  funext k; fin_cases k
  · change M 0 0 = y 0; simp [M]
  · change M 0 1 = y 1; simp [M]
  · change M 0 2 = y 2; simp [M]
  · change M 1 0 = y 3; simp [M]
  · change M 1 1 = y 4; simp [M]

lemma betaR6_surjective : Function.Surjective (betaR6 (K := K)) := by
  intro y
  let M : M3 K := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 1 ∧ j = 1 then y 1
    else if i = 1 ∧ j = 2 then y 2
    else if i = 2 ∧ j = 1 then y 3
    else if i = 2 ∧ j = 2 then y 4 else 0
  refine ⟨M, ?_⟩
  funext k; fin_cases k
  · change M 0 0 = y 0; simp [M]
  · change M 1 1 = y 1; simp [M]
  · change M 1 2 = y 2; simp [M]
  · change M 2 1 = y 3; simp [M]
  · change M 2 2 = y 4; simp [M]

lemma betaC_surjective : Function.Surjective (betaC (K := K)) := by
  intro y
  let M : M3 K := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then y 0
    else if i = 0 ∧ j = 2 then y 1
    else if i = 2 ∧ j = 0 then y 2
    else if i = 2 ∧ j = 2 then y 3
    else if i = 0 ∧ j = 1 then y 4 else 0
  refine ⟨M, ?_⟩
  funext k; fin_cases k
  · change M 0 0 = y 0; simp [M]
  · change M 0 2 = y 1; simp [M]
  · change M 2 0 = y 2; simp [M]
  · change M 2 2 = y 3; simp [M]
  · change M 0 1 - M 1 0 = y 4; simp [M]

lemma finrank_ker_eq_four_of_surjective
    (β : M3 K →ₗ[K] (Fin 5 → K)) (hβ : Function.Surjective β) :
    Module.finrank K (LinearMap.ker β) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker β
  have hr : β.range = ⊤ := LinearMap.range_eq_top.mpr hβ
  have h1 : Module.finrank K β.range = 5 := by
    rw [hr]
    simp [Module.finrank_fin_fun]
  have hdom : Module.finrank K (M3 K) = 9 := by
    rw [Module.finrank_matrix]
    simp
  rw [h1, hdom] at h
  omega

lemma finrank_KA : Module.finrank K (KA (K := K)) = 4 := by
  rw [← ker_betaR2_eq_KA]
  exact finrank_ker_eq_four_of_surjective (betaR2 (K := K)) (betaR2_surjective (K := K))

lemma finrank_KAp : Module.finrank K (KAp (K := K)) = 4 := by
  rw [← ker_betaR3b_eq_KAp]
  exact finrank_ker_eq_four_of_surjective (betaR3b (K := K)) (betaR3b_surjective (K := K))

lemma finrank_KApp : Module.finrank K (KApp (K := K)) = 4 := by
  rw [← ker_betaR3c_eq_KApp]
  exact finrank_ker_eq_four_of_surjective (betaR3c (K := K)) (betaR3c_surjective (K := K))

lemma finrank_KB : Module.finrank K (KB (K := K)) = 4 := by
  rw [← ker_betaR6_eq_KB]
  exact finrank_ker_eq_four_of_surjective (betaR6 (K := K)) (betaR6_surjective (K := K))

lemma finrank_KC : Module.finrank K (KC (K := K)) = 4 := by
  rw [← ker_betaC_eq_KC]
  exact finrank_ker_eq_four_of_surjective (betaC (K := K)) (betaC_surjective (K := K))

/-! ## The packaged kernel-normal-form theorem for the 13 model classes -/

theorem thm_kernels_models :
    -- R_2, R_3a, R_3b, R_3c, R_3d
    (LinearMap.ker (betaR2 (K := K)) = KA) ∧
    (LeftRightEquiv (K := K) KB (LinearMap.ker betaR3a)) ∧
    (LinearMap.ker (betaR3b (K := K)) = KAp) ∧
    (LinearMap.ker (betaR3c (K := K)) = KApp) ∧
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaR3d)) ∧
    -- R_4i, R_4p, R_6
    (LeftRightEquiv (K := K) KB (LinearMap.ker betaR4)) ∧
    (LeftRightEquiv (K := K) KB (LinearMap.ker betaR4)) ∧
    (LinearMap.ker (betaR6 (K := K)) = KB) ∧
    -- N_all, N_mn, N_ml, N_nl, N_dist
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaN1)) ∧
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaN2)) ∧
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaN1)) ∧
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaN2)) ∧
    (LeftRightEquiv (K := K) KC (LinearMap.ker betaN3)) := by
  exact ⟨ker_betaR2_eq_KA, ker_betaR3a_lr_KB, ker_betaR3b_eq_KAp,
    ker_betaR3c_eq_KApp, ker_betaR3d_lr_KC, ker_betaR4_lr_KB,
    ker_betaR4_lr_KB, ker_betaR6_eq_KB, ker_betaN1_lr_KC,
    ker_betaN2_lr_KC, ker_betaN1_lr_KC, ker_betaN2_lr_KC,
    ker_betaN3_lr_KC⟩

/-- All five normal forms are four-dimensional. -/
theorem normal_forms_finrank :
    Module.finrank K (KA (K := K)) = 4 ∧ Module.finrank K (KAp (K := K)) = 4 ∧
    Module.finrank K (KApp (K := K)) = 4 ∧ Module.finrank K (KB (K := K)) = 4 ∧
    Module.finrank K (KC (K := K)) = 4 :=
  ⟨finrank_KA, finrank_KAp, finrank_KApp, finrank_KB, finrank_KC⟩

/-! ## Individually named kernel results matching the table of Theorem `thm:kernels` -/

lemma kernel_R2 : LinearMap.ker (betaR2 (K := K)) = KA := ker_betaR2_eq_KA
lemma kernel_R3a : LeftRightEquiv (K := K) KB (LinearMap.ker betaR3a) := ker_betaR3a_lr_KB
lemma kernel_R3b : LinearMap.ker (betaR3b (K := K)) = KAp := ker_betaR3b_eq_KAp
lemma kernel_R3c : LinearMap.ker (betaR3c (K := K)) = KApp := ker_betaR3c_eq_KApp
lemma kernel_R3d : LeftRightEquiv (K := K) KC (LinearMap.ker betaR3d) := ker_betaR3d_lr_KC
lemma kernel_R4i : LeftRightEquiv (K := K) KB (LinearMap.ker betaR4) := ker_betaR4_lr_KB
lemma kernel_R4p : LeftRightEquiv (K := K) KB (LinearMap.ker betaR4) := ker_betaR4_lr_KB
lemma kernel_R6 : LinearMap.ker (betaR6 (K := K)) = KB := ker_betaR6_eq_KB
lemma kernel_N_all : LeftRightEquiv (K := K) KC (LinearMap.ker betaN1) := ker_betaN1_lr_KC
lemma kernel_N_mn : LeftRightEquiv (K := K) KC (LinearMap.ker betaN2) := ker_betaN2_lr_KC
lemma kernel_N_ml : LeftRightEquiv (K := K) KC (LinearMap.ker betaN1) := ker_betaN1_lr_KC
lemma kernel_N_nl : LeftRightEquiv (K := K) KC (LinearMap.ker betaN2) := ker_betaN2_lr_KC
lemma kernel_N_dist : LeftRightEquiv (K := K) KC (LinearMap.ker betaN3) := ker_betaN3_lr_KC

end ZpdDim7


#print axioms ZpdDim7.thm_kernels_models
#print axioms ZpdDim7.normal_forms_finrank
#print axioms ZpdDim7.kernel_R2
#print axioms ZpdDim7.kernel_R3a
#print axioms ZpdDim7.kernel_R3b
#print axioms ZpdDim7.kernel_R3c
#print axioms ZpdDim7.kernel_R3d
#print axioms ZpdDim7.kernel_R4i
#print axioms ZpdDim7.kernel_R4p
#print axioms ZpdDim7.kernel_R6
#print axioms ZpdDim7.kernel_N_all
#print axioms ZpdDim7.kernel_N_mn
#print axioms ZpdDim7.kernel_N_ml
#print axioms ZpdDim7.kernel_N_nl
#print axioms ZpdDim7.kernel_N_dist
