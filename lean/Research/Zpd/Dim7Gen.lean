import Research.Zpd.Dim7Alg

/-!
# Seven-dimensional algebras with structure constants in the field

`Alg7Gen K` is the arbitrary-field counterpart of `Dim7.Alg7 K`: its structure
constants are elements of `K`, rather than natural numbers cast to `K`.
The intrinsic API mirrors `Dim7Alg`; the final section relates the two
encodings and transports the proved model computations.
-/

open scoped TensorProduct
open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Zpd.Dim7

variable {K : Type*} [Field K]

/-- Structure constants on `Fin 7` with entries in `K`. -/
abbrev Table7K (K : Type*) := Fin 7 → Fin 7 → Fin 7 → K

/-- Associativity of a `K`-valued structure-constant table. -/
abbrev TableAssocK {K : Type*} [Field K] (n : Table7K K) : Prop :=
  ∀ i j k l : Fin 7,
    sum7 (fun m : Fin 7 => n i j m * n m k l) =
      sum7 (fun m : Fin 7 => n j k m * n i m l)

/-- A seven-dimensional associative `K`-algebra in a chosen basis, with
arbitrary `K`-valued structure constants. -/
structure Alg7Gen (K : Type*) [Field K] where
  n : Table7K K
  assoc_n : TableAssocK n

namespace Alg7Gen

/-- Structure constants cast to K. -/
def c (A : Alg7Gen K) (i j l : Fin 7) : K := (A.n i j l : K)

/-- Bilinear multiplication from the structure constants. -/
def mulBilin (A : Alg7Gen K) : V7 K →ₗ[K] V7 K →ₗ[K] V7 K :=
  LinearMap.mk₂ K
    (fun x y l => ∑ i : Fin 7, ∑ j : Fin 7, x i * y j * A.c i j l)
    (by
      intro x x' y
      ext l
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro a x y
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by
      intro x y y'
      ext l
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, mul_apply])
    (by
      intro a x y
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, mul_apply]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

/-- Multiplication in A. -/
def mul (A : Alg7Gen K) (x y : V7 K) : V7 K := A.mulBilin x y

@[simp] lemma mul_apply (A : Alg7Gen K) (x y : V7 K) (l : Fin 7) :
    A.mul x y l = ∑ i : Fin 7, ∑ j : Fin 7, x i * y j * A.c i j l := rfl

lemma mul_add_left (A : Alg7Gen K) (x x' y : V7 K) :
    A.mul (x + x') y = A.mul x y + A.mul x' y := by
  change A.mulBilin (x + x') y = A.mulBilin x y + A.mulBilin x' y
  simp only [map_add, LinearMap.add_apply]

lemma mul_smul_left (A : Alg7Gen K) (a : K) (x y : V7 K) :
    A.mul (a • x) y = a • A.mul x y := by
  change A.mulBilin (a • x) y = a • A.mulBilin x y
  simp only [map_smul, LinearMap.smul_apply]

lemma mul_add_right (A : Alg7Gen K) (x y y' : V7 K) :
    A.mul x (y + y') = A.mul x y + A.mul x y' := by
  change A.mulBilin x (y + y') = A.mulBilin x y + A.mulBilin x y'
  exact map_add (A.mulBilin x) y y'

lemma mul_smul_right (A : Alg7Gen K) (a : K) (x y : V7 K) :
    A.mul x (a • y) = a • A.mul x y := by
  change A.mulBilin x (a • y) = a • A.mulBilin x y
  exact (A.mulBilin x).map_smul a y

lemma mul_zero_left (A : Alg7Gen K) (y : V7 K) : A.mul 0 y = 0 := by
  simpa only [zero_smul] using A.mul_smul_left 0 0 y

lemma mul_zero_right (A : Alg7Gen K) (x : V7 K) : A.mul x 0 = 0 := by
  simpa only [zero_smul] using A.mul_smul_right 0 x 0

/-- Associativity of multiplication. -/
private lemma sum_mul_mul (f : Fin 7 → Fin 7 → K) (z d : K) :
    (∑ i : Fin 7, ∑ j : Fin 7, f i j) * z * d =
      ∑ i : Fin 7, ∑ j : Fin 7, f i j * z * d := by
  simp_rw [Finset.sum_mul]

private lemma mul_sum_mul (x d : K) (f : Fin 7 → Fin 7 → K) :
    x * (∑ j : Fin 7, ∑ k : Fin 7, f j k) * d =
      ∑ j : Fin 7, ∑ k : Fin 7, x * f j k * d := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma c_assoc (A : Alg7Gen K) (i j k l : Fin 7) :
    (∑ m : Fin 7, A.c i j m * A.c m k l) =
      (∑ m : Fin 7, A.c j k m * A.c i m l) := by
  simpa only [c, fin_sum7] using A.assoc_n i j k l

theorem mul_assoc (A : Alg7Gen K) (x y z : V7 K) :
    A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  ext l
  simp only [mul_apply]
  have h1 : (∑ m : Fin 7, ∑ k : Fin 7,
      (∑ i : Fin 7, ∑ j : Fin 7, x i * y j * A.c i j m) * z k * A.c m k l)
      = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
          x i * y j * z k * (A.c i j m * A.c m k l) := by
    calc
      (∑ m : Fin 7, ∑ k : Fin 7,
        (∑ i : Fin 7, ∑ j : Fin 7, x i * y j * A.c i j m) * z k * A.c m k l)
          = ∑ m : Fin 7, ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
              x i * y j * A.c i j m * z k * A.c m k l := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro k _
            exact sum_mul_mul (fun i j => x i * y j * A.c i j m) (z k) (A.c m k l)
      _ = ∑ m : Fin 7, ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
              x i * y j * z k * (A.c i j m * A.c m k l) := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            ring
      _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
              x i * y j * z k * (A.c i j m * A.c m k l) := by
            calc
              (∑ m : Fin 7, ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
                  x i * y j * z k * (A.c i j m * A.c m k l))
                  = ∑ k : Fin 7, ∑ m : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
                      x i * y j * z k * (A.c i j m * A.c m k l) := by
                    rw [Finset.sum_comm]
              _ = ∑ k : Fin 7, ∑ i : Fin 7, ∑ m : Fin 7, ∑ j : Fin 7,
                      x i * y j * z k * (A.c i j m * A.c m k l) := by
                    apply Finset.sum_congr rfl; intro k _
                    rw [Finset.sum_comm]
              _ = ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7, ∑ m : Fin 7,
                      x i * y j * z k * (A.c i j m * A.c m k l) := by
                    apply Finset.sum_congr rfl; intro k _
                    apply Finset.sum_congr rfl; intro i _
                    rw [Finset.sum_comm]
              _ = ∑ i : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7, ∑ m : Fin 7,
                      x i * y j * z k * (A.c i j m * A.c m k l) := by
                    rw [Finset.sum_comm]
              _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
                      x i * y j * z k * (A.c i j m * A.c m k l) := by
                    apply Finset.sum_congr rfl; intro i _
                    rw [Finset.sum_comm]
  have h2 : (∑ i : Fin 7, ∑ m : Fin 7,
      x i * (∑ j : Fin 7, ∑ k : Fin 7, y j * z k * A.c j k m) * A.c i m l)
      = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
          x i * y j * z k * (A.c j k m * A.c i m l) := by
    calc
      (∑ i : Fin 7, ∑ m : Fin 7,
        x i * (∑ j : Fin 7, ∑ k : Fin 7, y j * z k * A.c j k m) * A.c i m l)
          = ∑ i : Fin 7, ∑ m : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
              x i * (y j * z k * A.c j k m) * A.c i m l := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro m _
            exact mul_sum_mul (x i) (A.c i m l) (fun j k => y j * z k * A.c j k m)
      _ = ∑ i : Fin 7, ∑ m : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
              x i * y j * z k * (A.c j k m * A.c i m l) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            ring
      _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
              x i * y j * z k * (A.c j k m * A.c i m l) := by
            calc
              (∑ i : Fin 7, ∑ m : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
                  x i * y j * z k * (A.c j k m * A.c i m l))
                  = ∑ i : Fin 7, ∑ j : Fin 7, ∑ m : Fin 7, ∑ k : Fin 7,
                      x i * y j * z k * (A.c j k m * A.c i m l) := by
                    apply Finset.sum_congr rfl; intro i _
                    rw [Finset.sum_comm]
              _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ m : Fin 7,
                      x i * y j * z k * (A.c j k m * A.c i m l) := by
                    apply Finset.sum_congr rfl; intro i _
                    apply Finset.sum_congr rfl; intro j _
                    rw [Finset.sum_comm]
  rw [h1, h2]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.mul_sum, ← Finset.mul_sum, c_assoc A i j k l]


end Alg7Gen

/-- Construct a `K`-valued algebra from a table and its associativity certificate. -/
def Alg7Gen.ofTable (n : Table7K K) (h : TableAssocK n) : Alg7Gen K := ⟨n, h⟩

/-- Embed a natural-number table into the arbitrary-field encoding by casting
each structure constant to `K`. -/
def Alg7Gen.ofAlg7 (A : Alg7 K) : Alg7Gen K where
  n := fun i j l => (A.n i j l : K)
  assoc_n := by
    intro i j k l
    have h := congrArg (fun m : ℕ => (m : K)) (A.assoc_n i j k l)
    simpa only [sum7, Nat.cast_add, Nat.cast_mul] using h

@[simp] lemma Alg7Gen.ofAlg7_n (A : Alg7 K) (i j l : Fin 7) :
    (Alg7Gen.ofAlg7 A).n i j l = (A.n i j l : K) := rfl

/-- Casting a natural table does not change its multiplication. -/
lemma Alg7Gen.ofAlg7_mul (A : Alg7 K) (x y : V7 K) :
    (Alg7Gen.ofAlg7 A).mul x y = A.mul x y := rfl

end Zpd.Dim7

namespace Zpd.Dim7Gen

open Zpd.Dim7

variable {K : Type*} [Field K]

/-! ## Powers and ideals of an `Alg7Gen` -/

/-- One multiplication step on a subspace: `S ↦ span {x * y | x ∈ S, y ∈ A}`. -/
def powStep (A : Alg7Gen K) (S : Submodule K (V7 K)) : Submodule K (V7 K) :=
  Submodule.span K {z : V7 K | ∃ x ∈ S, ∃ y : V7 K, z = A.mul x y}

/-- `apow A n` is the `(n+1)`-st power of `A`: `apow A 0 = A = A¹`,
`apow A 1 = A²`, `apow A 2 = A³`, and so on. -/
def apow (A : Alg7Gen K) : ℕ → Submodule K (V7 K)
  | 0 => ⊤
  | n + 1 => powStep A (apow A n)

/-- The square `A²` of `A`. -/
def A2 (A : Alg7Gen K) : Submodule K (V7 K) := apow A 1

/-- The cube `A³` of `A`. -/
def A3 (A : Alg7Gen K) : Submodule K (V7 K) := apow A 2

@[simp]
lemma apow_zero (A : Alg7Gen K) : apow A 0 = ⊤ := rfl

@[simp]
lemma apow_one (A : Alg7Gen K) : apow A 1 = powStep A ⊤ := rfl

@[simp]
lemma A2_eq (A : Alg7Gen K) : A2 A = powStep A ⊤ := rfl

@[simp]
lemma A3_eq (A : Alg7Gen K) : A3 A = powStep A (A2 A) := rfl

/-- Products of an element of `S` with an element of `A` lie in `powStep A S`. -/
lemma mul_mem_powStep {A : Alg7Gen K} {S : Submodule K (V7 K)} {x : V7 K}
    (hx : x ∈ S) (y : V7 K) : A.mul x y ∈ powStep A S :=
  Submodule.subset_span ⟨x, hx, y, rfl⟩

/-- A product of two elements of `A` lies in `A²`. -/
lemma mul_mem_A2 (A : Alg7Gen K) (x y : V7 K) : A.mul x y ∈ A2 A :=
  mul_mem_powStep (Submodule.mem_top) y

/-- `powStep` is monotone in the subspace. -/
lemma powStep_mono {A : Alg7Gen K} {S T : Submodule K (V7 K)} (h : S ≤ T) :
    powStep A S ≤ powStep A T := by
  refine Submodule.span_mono ?_
  rintro z ⟨x, hx, y, rfl⟩
  exact ⟨x, h hx, y, rfl⟩

/-- Multiplication on the right by `y` sends `A²` into `A²`. -/
lemma mul_right_mem_A2 {A : Alg7Gen K} {x : V7 K} (hx : x ∈ A2 A) (y : V7 K) :
    A.mul x y ∈ A2 A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro u ⟨a, -, b, rfl⟩
    have h : A.mul (A.mul a b) y = A.mul a (A.mul b y) := A.mul_assoc a b y
    rw [h]
    exact mul_mem_A2 A a (A.mul b y)
  · rw [A.mul_zero_left]
    exact (A2 A).zero_mem
  · intro u v _ _ hu hv
    rw [A.mul_add_left]
    exact (A2 A).add_mem hu hv
  · intro c u _ hu
    rw [A.mul_smul_left]
    exact (A2 A).smul_mem c hu

/-- Multiplication on the right by any element sends `powStep A S` into itself. -/
lemma mul_right_mem_powStep {A : Alg7Gen K} {S : Submodule K (V7 K)}
    {x : V7 K} (hx : x ∈ powStep A S) (y : V7 K) :
    A.mul x y ∈ powStep A S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro u ⟨a, ha, b, rfl⟩
    have h : A.mul (A.mul a b) y = A.mul a (A.mul b y) := A.mul_assoc a b y
    rw [h]
    exact mul_mem_powStep ha (A.mul b y)
  · rw [A.mul_zero_left]
    exact (powStep A S).zero_mem
  · intro u v _ _ hu hv
    rw [A.mul_add_left]
    exact (powStep A S).add_mem hu hv
  · intro c u _ hu
    rw [A.mul_smul_left]
    exact (powStep A S).smul_mem c hu

/-- The powers of `A` are descending from `A²` on: `A^{n+2} ⊆ A^{n+1}`. -/
lemma apow_succ_le (A : Alg7Gen K) : ∀ n : ℕ, apow A (n + 2) ≤ apow A (n + 1)
  | 0 => by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro z ⟨x, hx, y, rfl⟩
        exact mul_right_mem_A2 hx y
      · exact (A2 A).zero_mem
      · intro u v _ _ hu hv
        exact (A2 A).add_mem hu hv
      · intro c u _ hu
        exact (A2 A).smul_mem c hu
  | n + 1 => powStep_mono (apow_succ_le A n)

/-- Every power `apow A n` with `n ≥ 1` is contained in `A²`. -/
lemma apow_le_A2 (A : Alg7Gen K) : ∀ {n : ℕ}, 1 ≤ n → apow A n ≤ A2 A
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => le_rfl
  | n + 2, _ => le_trans (apow_succ_le A n)
      (apow_le_A2 A (Nat.succ_le_succ (Nat.zero_le n)))

/-- Products of `A²` with `A` lie in `A²`. -/
lemma mul_mem_A2_of_left {A : Alg7Gen K} {x : V7 K} (hx : x ∈ A2 A) (y : V7 K) :
    A.mul x y ∈ A2 A := mul_right_mem_A2 hx y

/-! ## Annihilators -/

/-- Left annihilator `Ann_l(A) = {a : aA = 0}`. -/
def AnnL (A : Alg7Gen K) : Submodule K (V7 K) where
  carrier := {a : V7 K | ∀ b : V7 K, A.mul a b = 0}
  zero_mem' := by
    intro b
    exact A.mul_zero_left b
  add_mem' := by
    intro x y hx hy b
    rw [A.mul_add_left, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [A.mul_smul_left, hx b, smul_zero]

/-- Right annihilator `Ann_r(A) = {a : Aa = 0}`. -/
def AnnR (A : Alg7Gen K) : Submodule K (V7 K) where
  carrier := {a : V7 K | ∀ b : V7 K, A.mul b a = 0}
  zero_mem' := by
    intro b
    exact A.mul_zero_right b
  add_mem' := by
    intro x y hx hy b
    rw [A.mul_add_right, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [A.mul_smul_right, hx b, smul_zero]

/-- The two-sided annihilator `Ann(A) = Ann_l(A) ∩ Ann_r(A)`. -/
def AnnA (A : Alg7Gen K) : Submodule K (V7 K) := AnnL A ⊓ AnnR A

@[simp]
lemma mem_AnnL {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnL A ↔ ∀ b : V7 K, A.mul a b = 0 := Iff.rfl

@[simp]
lemma mem_AnnR {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnR A ↔ ∀ b : V7 K, A.mul b a = 0 := Iff.rfl

@[simp]
lemma mem_AnnA {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnA A ↔ (∀ b : V7 K, A.mul a b = 0) ∧ (∀ b : V7 K, A.mul b a = 0) := by
  simp only [AnnA, Submodule.mem_inf, mem_AnnL, mem_AnnR]

/-- Every product with a left-annihilator element vanishes. -/
lemma mul_eq_zero_of_mem_AnnL {A : Alg7Gen K} {a : V7 K} (ha : a ∈ AnnL A) (b : V7 K) :
    A.mul a b = 0 := (mem_AnnL.mp ha) b

/-- Every product with a right-annihilator element vanishes. -/
lemma mul_eq_zero_of_mem_AnnR {A : Alg7Gen K} {a : V7 K} (ha : a ∈ AnnR A) (b : V7 K) :
    A.mul b a = 0 := (mem_AnnR.mp ha) b

/-! ## Nilpotence and the decomposition class -/

/-- `A` is nilpotent if some power `apow A n` is zero. -/
def IsNilpotentAlg (A : Alg7Gen K) : Prop := ∃ n : ℕ, apow A n = ⊥

/-- `A` is not nilpotent. -/
def IsNonNilpotentAlg (A : Alg7Gen K) : Prop := ¬ IsNilpotentAlg A

/-- Definition 1.1: `A` has `dim A² = 5` and admits decompositions
`A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` with `X₀ ≤ Ann_l(A)`, `Y₀ ≤ Ann_r(A)` and
`dim X₁ = dim Y₁ = 3`. -/
def InDecompClass (A : Alg7Gen K) : Prop :=
  Module.finrank K (A2 A) = 5 ∧
    ∃ X1 X0 Y1 Y0 : Submodule K (V7 K),
      IsCompl X1 X0 ∧ IsCompl Y1 Y0 ∧
        X0 ≤ AnnL A ∧ Y0 ≤ AnnR A ∧
        Module.finrank K X1 = 3 ∧ Module.finrank K Y1 = 3

/-! ## Isomorphism of `Alg7Gen` models -/

/-- Two seven-dimensional algebras (with fixed bases) are isomorphic if there
is an invertible linear map preserving multiplication. -/
def IsIso (A B : Alg7Gen K) : Prop :=
  ∃ e : V7 K ≃ₗ[K] V7 K, ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)

lemma isIso_refl (A : Alg7Gen K) : IsIso A A :=
  ⟨LinearEquiv.refl K (V7 K), by intro x y; rfl⟩

lemma isIso_symm {A B : Alg7Gen K} (h : IsIso A B) : IsIso B A := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro x y
  have h' := he (e.symm x) (e.symm y)
  have h2 := congrArg e.symm h'.symm
  simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h2

lemma isIso_trans {A B C : Alg7Gen K} (hAB : IsIso A B) (hBC : IsIso B C) : IsIso A C := by
  rcases hAB with ⟨e, he⟩
  rcases hBC with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  intro x y
  change f (e (A.mul x y)) = C.mul (f (e x)) (f (e y))
  rw [he x y, hf (e x) (e y)]

/-! ## Isomorphism invariance of powers and annihilators -/

lemma powStep_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (S : Submodule K (V7 K)) :
    powStep B (S.map e.toLinearMap) = (powStep A S).map e.toLinearMap := by
  have hset : Submodule.span K {z : V7 K | ∃ x ∈ S.map e.toLinearMap,
        ∃ y : V7 K, z = B.mul x y} =
      Submodule.map e.toLinearMap
        (Submodule.span K {z : V7 K | ∃ x ∈ S, ∃ y : V7 K, z = A.mul x y}) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, y, rfl⟩
      rcases hx with ⟨x0, hx0, rfl⟩
      refine ⟨A.mul x0 (e.symm y), ⟨x0, hx0, e.symm y, rfl⟩, ?_⟩
      show e (A.mul x0 (e.symm y)) = B.mul (e x0) y
      simpa only [LinearEquiv.apply_symm_apply] using he x0 (e.symm y)
    · rintro ⟨w, ⟨x, hx, y, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, e y, ?_⟩
      show e (A.mul x y) = B.mul (e x) (e y)
      exact he x y
  rw [powStep, powStep, hset]

lemma apow_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) (n : ℕ) :
    apow B n = (apow A n).map e.toLinearMap := by
  induction n with
  | zero =>
      change (⊤ : Submodule K (V7 K)) =
        (⊤ : Submodule K (V7 K)).map e.toLinearMap
      symm
      rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr e.surjective
  | succ n ih =>
      simp only [apow]
      rw [ih, powStep_map e he]

lemma A2_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    A2 B = (A2 A).map e.toLinearMap :=
  apow_map e he 1

lemma AnnL_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnL B = (AnnL A).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    intro y
    have h := congrArg e.symm (hx (e y))
    have hB : B.mul x (e y) = e (A.mul (e.symm x) y) := by
      simpa only [LinearEquiv.apply_symm_apply] using (he (e.symm x) y).symm
    rw [hB] at h
    simpa only [LinearEquiv.symm_apply_apply, map_zero] using h
  · rintro ⟨a, ha, rfl⟩ y
    have h := ha (e.symm y)
    have hB : B.mul (e a) y = e (A.mul a (e.symm y)) := by
      simpa only [LinearEquiv.apply_symm_apply] using (he a (e.symm y)).symm
    change B.mul (e a) y = 0
    rw [hB, h, map_zero]

lemma AnnR_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnR B = (AnnR A).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    intro y
    have h := congrArg e.symm (hx (e y))
    have hB : B.mul (e y) x = e (A.mul y (e.symm x)) := by
      simpa only [LinearEquiv.apply_symm_apply] using (he y (e.symm x)).symm
    rw [hB] at h
    simpa only [LinearEquiv.symm_apply_apply, map_zero] using h
  · rintro ⟨a, ha, rfl⟩ y
    have h := ha (e.symm y)
    have hB : B.mul y (e a) = e (A.mul (e.symm y) a) := by
      simpa only [LinearEquiv.apply_symm_apply] using (he (e.symm y) a).symm
    change B.mul y (e a) = 0
    rw [hB, h, map_zero]

lemma finrank_A2_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    Module.finrank K (A2 A) = Module.finrank K (A2 B) := by
  rcases h with ⟨e, he⟩
  rw [A2_map e he, LinearEquiv.finrank_map_eq e (A2 A)]

lemma finrank_AnnL_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    Module.finrank K (AnnL A) = Module.finrank K (AnnL B) := by
  rcases h with ⟨e, he⟩
  rw [AnnL_map e he, LinearEquiv.finrank_map_eq e (AnnL A)]

lemma finrank_AnnR_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    Module.finrank K (AnnR A) = Module.finrank K (AnnR B) := by
  rcases h with ⟨e, he⟩
  rw [AnnR_map e he, LinearEquiv.finrank_map_eq e (AnnR A)]

lemma isNilpotentAlg_iff_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    IsNilpotentAlg A ↔ IsNilpotentAlg B := by
  rcases h with ⟨e, he⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [apow_map e he n, hn]
    exact Submodule.map_bot e.toLinearMap
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmap : (apow A n).map e.toLinearMap = ⊥ := by
      rw [← apow_map e he n, hn]
    apply le_antisymm ?_ bot_le
    intro x hx
    have hmem : e x ∈ (apow A n).map e.toLinearMap := ⟨x, hx, rfl⟩
    rw [hmap] at hmem
    have hx0 : e x = 0 := by
      simpa only [Submodule.mem_bot] using hmem
    apply e.injective
    rw [hx0, map_zero]

lemma isNonNilpotentAlg_iff_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    IsNonNilpotentAlg A ↔ IsNonNilpotentAlg B := by
  simp only [IsNonNilpotentAlg, isNilpotentAlg_iff_of_iso h]

/-! ## Intrinsic rank-avoidance number `mAlg`

The tensor square `V7 K ⊗[K] V7 K` is identified with `Mat7 K` by
`matTensorEquiv`; tensor rank is matrix rank in this basis (as in the paper).
The invariant `mAlg A` is the maximal affine dimension of an affine subspace
of `ker μ_A` all of whose matrices have rank at least three. -/

/-- The multiplication map `A ⊗ A → A` of an `Alg7Gen`. -/
noncomputable def mulTensorMap (A : Alg7Gen K) : V7 K ⊗[K] V7 K →ₗ[K] V7 K :=
  TensorProduct.lift A.mulBilin

@[simp]
lemma mulTensorMap_tmul (A : Alg7Gen K) (x y : V7 K) :
    mulTensorMap A (x ⊗ₜ[K] y) = A.mul x y := rfl

/-- The multiplication map in matrix coordinates: `M ↦ μ_A (matTensorEquiv⁻¹ M)`. -/
noncomputable def mulMatrixMap (A : Alg7Gen K) : Mat7 K →ₗ[K] V7 K :=
  (mulTensorMap A).comp (matTensorEquiv (K := K)).symm.toLinearMap

/-- An affine subspace `v + W` of `ker μ_A` on which every matrix has rank ≥ 3. -/
def AvoidsAlg (A : Alg7Gen K) (v : Mat7 K) (W : Submodule K (Mat7 K)) : Prop :=
  W ≤ LinearMap.ker (mulMatrixMap A) ∧ v ∈ LinearMap.ker (mulMatrixMap A) ∧
    ∀ w ∈ W, 3 ≤ Matrix.rank (v + w)

/-- Attainable affine dimensions of rank-at-least-three affine subspaces of `ker μ_A`. -/
noncomputable def mAlgSet (A : Alg7Gen K) : Set ℕ :=
  insert 0 {d : ℕ | ∃ (W : Submodule K (Mat7 K)) (v : Mat7 K),
    AvoidsAlg A v W ∧ Module.finrank K W = d}

lemma finrank_Mat7 : Module.finrank K (Mat7 K) = 49 := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin]
  norm_num

lemma finrank_V7 : Module.finrank K (V7 K) = 7 := by
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma mAlgSet_bddAbove (A : Alg7Gen K) : BddAbove (mAlgSet A) := by
  refine ⟨49, ?_⟩
  rintro d (rfl | ⟨W, v, -, rfl⟩)
  · norm_num
  · calc Module.finrank K W ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le W
      _ = 49 := finrank_Mat7

/-- The intrinsic affine rank-avoidance number `m(A)` of an `Alg7Gen`. -/
noncomputable def mAlg (A : Alg7Gen K) : ℕ := sSup (mAlgSet A)

lemma le_mAlg {A : Alg7Gen K} {v : Mat7 K} {W : Submodule K (Mat7 K)}
    (h : AvoidsAlg A v W) : Module.finrank K W ≤ mAlg A := by
  apply le_csSup (mAlgSet_bddAbove A)
  exact Set.mem_insert_of_mem _ ⟨W, v, h, rfl⟩

lemma mAlg_le_of_forall {A : Alg7Gen K} {D : ℕ}
    (h : ∀ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsAlg A v W → Module.finrank K W ≤ D) : mAlg A ≤ D := by
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨W, v, hav, rfl⟩)
    · exact Nat.zero_le D
    · exact h v W hav

lemma mAlg_eq_of_bounds {A : Alg7Gen K} {n : ℕ}
    (hlow : ∃ v W, AvoidsAlg A v W ∧ Module.finrank K W = n)
    (hup : ∀ v W, AvoidsAlg A v W → Module.finrank K W ≤ n) :
    mAlg A = n := by
  apply le_antisymm
  · exact mAlg_le_of_forall hup
  · rcases hlow with ⟨v, W, hAW, hdim⟩
    rw [← hdim]
    exact le_mAlg hAW

/-! ## Invariance of `mAlg` under algebra isomorphisms -/

lemma mulTensorMap_congr {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (z : V7 K ⊗[K] V7 K) :
    mulTensorMap B (TensorProduct.congr e e z) = e (mulTensorMap A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      show B.mul (e x) (e y) = e (A.mul x y)
      exact (he x y).symm
  | add x y hx hy =>
      simp only [map_add, hx, hy]

lemma mAlg_le_of_iso {A B : Alg7Gen K} (h : IsIso A B) : mAlg A ≤ mAlg B := by
  rcases h with ⟨e, he⟩
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨W, v, ⟨hW, hv, hav⟩, rfl⟩)
    · exact Nat.zero_le _
    · let Φ : Mat7 K ≃ₗ[K] Mat7 K :=
        (matTensorEquiv (K := K)).symm.trans
          ((TensorProduct.congr e e).trans (matTensorEquiv (K := K)))
      have hker_iff : ∀ M : Mat7 K,
          mulMatrixMap B (Φ M) = e (mulMatrixMap A M) := by
        intro M
        change mulTensorMap B ((matTensorEquiv (K := K)).symm (Φ M)) =
          e (mulTensorMap A ((matTensorEquiv (K := K)).symm M))
        have hφM : (matTensorEquiv (K := K)).symm (Φ M) =
            TensorProduct.congr e e ((matTensorEquiv (K := K)).symm M) := by
          simp only [Φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rw [hφM]
        exact mulTensorMap_congr e he _
      have hAvoid : AvoidsAlg B (Φ v) (W.map Φ.toLinearMap) := by
        refine ⟨?_, ?_, ?_⟩
        · intro w hw
          rw [Submodule.mem_map] at hw
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          rw [LinearMap.mem_ker]
          change mulMatrixMap B (Φ w₀) = 0
          rw [hker_iff w₀]
          have hw0 := LinearMap.mem_ker.mp (hW hw₀)
          rw [hw0, map_zero]
        · rw [LinearMap.mem_ker]
          change mulMatrixMap B (Φ v) = 0
          rw [hker_iff v]
          have hv0 := LinearMap.mem_ker.mp hv
          rw [hv0, map_zero]
        · intro w hw
          rw [Submodule.mem_map] at hw
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          change 3 ≤ Matrix.rank (Φ v + Φ w₀)
          have hsum : Φ v + Φ w₀ = Φ (v + w₀) := (map_add Φ v w₀).symm
          rw [hsum]
          change 3 ≤ Matrix.rank (matTensorEquiv (K := K)
            (TensorProduct.congr e e ((matTensorEquiv (K := K)).symm (v + w₀))))
          rw [matTensorEquiv_congr_rank e (v + w₀)]
          exact hav w₀ hw₀
      have hdim : Module.finrank K (W.map Φ.toLinearMap) = Module.finrank K W :=
        LinearEquiv.finrank_map_eq Φ W
      calc Module.finrank K W
          = Module.finrank K (W.map Φ.toLinearMap) := hdim.symm
        _ ≤ mAlg B := le_mAlg hAvoid

lemma mAlg_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) : mAlg A = mAlg B :=
  le_antisymm (mAlg_le_of_iso h) (mAlg_le_of_iso (isIso_symm h))

/-- Explicit name for the intrinsic invariant on `K`-valued tables. -/
noncomputable def mAlgGen (A : Alg7Gen K) : ℕ := mAlg A

lemma mAlgGen_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    mAlgGen A = mAlgGen B := mAlg_eq_of_iso h

/-! ## Bridge from the natural-number table encoding -/

lemma powStep_ofAlg7 (A : Alg7 K) (S : Submodule K (V7 K)) :
    powStep (Alg7Gen.ofAlg7 A) S = Zpd.Dim7.powStep A S := by
  unfold powStep Zpd.Dim7.powStep
  congr 1

lemma apow_ofAlg7 (A : Alg7 K) : ∀ n : ℕ,
    apow (Alg7Gen.ofAlg7 A) n = Zpd.Dim7.apow A n
  | 0 => rfl
  | n + 1 => by
      rw [apow, Zpd.Dim7.apow, apow_ofAlg7, powStep_ofAlg7]

lemma A2_ofAlg7 (A : Alg7 K) :
    A2 (Alg7Gen.ofAlg7 A) = Zpd.Dim7.A2 A := by
  rw [A2, Zpd.Dim7.A2, apow_ofAlg7]

lemma A3_ofAlg7 (A : Alg7 K) :
    A3 (Alg7Gen.ofAlg7 A) = Zpd.Dim7.A3 A := by
  rw [A3, Zpd.Dim7.A3, apow_ofAlg7]

lemma AnnL_ofAlg7 (A : Alg7 K) :
    AnnL (Alg7Gen.ofAlg7 A) = Zpd.Dim7.AnnL A := by
  ext x
  simp only [mem_AnnL, Zpd.Dim7.mem_AnnL, Alg7Gen.ofAlg7_mul]

lemma AnnR_ofAlg7 (A : Alg7 K) :
    AnnR (Alg7Gen.ofAlg7 A) = Zpd.Dim7.AnnR A := by
  ext x
  simp only [mem_AnnR, Zpd.Dim7.mem_AnnR, Alg7Gen.ofAlg7_mul]

lemma AnnA_ofAlg7 (A : Alg7 K) :
    AnnA (Alg7Gen.ofAlg7 A) = Zpd.Dim7.AnnA A := by
  simp only [AnnA, Zpd.Dim7.AnnA, AnnL_ofAlg7, AnnR_ofAlg7]

lemma isNilpotentAlg_ofAlg7_iff (A : Alg7 K) :
    IsNilpotentAlg (Alg7Gen.ofAlg7 A) ↔ Zpd.Dim7.IsNilpotentAlg A := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← apow_ofAlg7 A n]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [apow_ofAlg7 A n]
    exact hn

lemma inDecompClass_ofAlg7_iff (A : Alg7 K) :
    InDecompClass (Alg7Gen.ofAlg7 A) ↔ Zpd.Dim7.InDecompClass A := by
  simp only [InDecompClass, Zpd.Dim7.InDecompClass]
  constructor
  · rintro ⟨h2, X1, X0, Y1, Y0, hX, hY, hXL, hYR, hX1, hY1⟩
    refine ⟨?_, X1, X0, Y1, Y0, hX, hY, ?_, ?_, hX1, hY1⟩
    · rw [← A2_ofAlg7 A]
      exact h2
    · rw [← AnnL_ofAlg7 A]
      exact hXL
    · rw [← AnnR_ofAlg7 A]
      exact hYR
  · rintro ⟨h2, X1, X0, Y1, Y0, hX, hY, hXL, hYR, hX1, hY1⟩
    refine ⟨?_, X1, X0, Y1, Y0, hX, hY, ?_, ?_, hX1, hY1⟩
    · rw [A2_ofAlg7 A]
      exact h2
    · rw [AnnL_ofAlg7 A]
      exact hXL
    · rw [AnnR_ofAlg7 A]
      exact hYR

lemma isIso_ofAlg7_of_isIso {A B : Alg7 K} (h : Zpd.Dim7.IsIso A B) :
    IsIso (Alg7Gen.ofAlg7 A) (Alg7Gen.ofAlg7 B) := by
  rcases h with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x y
  change e (A.mul x y) = B.mul (e x) (e y)
  exact he x y

lemma isIso_of_isIso_ofAlg7 {A B : Alg7 K}
    (h : IsIso (Alg7Gen.ofAlg7 A) (Alg7Gen.ofAlg7 B)) :
    Zpd.Dim7.IsIso A B := by
  rcases h with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x y
  have hxy := he x y
  rw [Alg7Gen.ofAlg7_mul, Alg7Gen.ofAlg7_mul] at hxy
  exact hxy

lemma isIso_ofAlg7_iff {A B : Alg7 K} :
    IsIso (Alg7Gen.ofAlg7 A) (Alg7Gen.ofAlg7 B) ↔ Zpd.Dim7.IsIso A B :=
  ⟨isIso_of_isIso_ofAlg7, isIso_ofAlg7_of_isIso⟩

/-- The intrinsic rank-avoidance number is definitionally compatible with the
original matrix-coordinate definition on cast natural tables. -/
lemma mAlg_ofAlg7 (A : Alg7 K) :
    mAlg (Alg7Gen.ofAlg7 A) = Zpd.Dim7.mAlg A := rfl

lemma mAlgGen_ofAlg7 (A : Alg7 K) :
    mAlgGen (Alg7Gen.ofAlg7 A) = Zpd.Dim7.mAlg A := by
  rw [mAlgGen, mAlg_ofAlg7]

end Zpd.Dim7Gen
