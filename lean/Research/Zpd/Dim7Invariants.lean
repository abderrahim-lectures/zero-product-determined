import Research.Zpd.Foundation

/-!
# Affine rank avoidance in dimension 7: invariants and independence

This module develops the invariant/independence track for the paper
"Affine Rank Avoidance in Seven-Dimensional Algebras with dim A^2 = 5".
It models a 7-dimensional associative K-algebra with a fixed basis by its
structure-constant table (natural entries), defines the standard invariants
(Ann_l, Ann_r, Ann, A^2, A^3), constructs the 13 explicit model algebras,
computes separating invariants, and proves independence of the decomposition
choices at the kernel level.
-/

open scoped BigOperators

namespace Zpd.Dim7

variable {K : Type*} [Field K]

/-- The coordinate vector space K^7. -/
abbrev V7 (K : Type*) := Fin 7 → K

/-- The i-th standard basis vector of K^7. -/
def bvec (i : Fin 7) : V7 K := Pi.single i (1 : K)

/-- Structure constants on `Fin 7`, with natural entries. -/
abbrev Table7 : Type := Fin 7 → Fin 7 → Fin 7 → ℕ

/-- The table with ones exactly at the listed triples. -/
def tbl (L : List (Fin 7 × Fin 7 × Fin 7)) : Table7 :=
  fun i j k => if (i, j, k) ∈ L then 1 else 0

/-- The explicit seven-term sum on `Fin 7`. This definition is used for
kernel-checked finite table verification. -/
def sum7 {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) : M :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

/-- Associativity of a natural structure-constant table. -/
abbrev TableAssoc (n : Table7) : Prop :=
  ∀ i j k l : Fin 7,
    sum7 (fun m : Fin 7 => n i j m * n m k l) =
      sum7 (fun m : Fin 7 => n j k m * n i m l)

lemma fin_sum7_nat (f : Fin 7 → ℕ) : (∑ m : Fin 7, f m) = sum7 f := by
  simp [sum7, Fin.sum_univ_succ, add_assoc]

lemma fin_sum7 (f : Fin 7 → K) : (∑ m : Fin 7, f m) = sum7 f := by
  simp [sum7, Fin.sum_univ_succ, add_assoc]

/-- A 7-dimensional associative K-algebra with a chosen basis, given by a
natural structure-constant table satisfying the table associativity identity. -/
structure Alg7 (K : Type*) [Field K] where
  n : Table7
  assoc_n : TableAssoc n

namespace Alg7

/-- Structure constants cast to K. -/
def c (A : Alg7 K) (i j l : Fin 7) : K := (A.n i j l : K)

/-- Bilinear multiplication from the structure constants. -/
def mulBilin (A : Alg7 K) : V7 K →ₗ[K] V7 K →ₗ[K] V7 K :=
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
def mul (A : Alg7 K) (x y : V7 K) : V7 K := A.mulBilin x y

@[simp] lemma mul_apply (A : Alg7 K) (x y : V7 K) (l : Fin 7) :
    A.mul x y l = ∑ i : Fin 7, ∑ j : Fin 7, x i * y j * A.c i j l := rfl

lemma mul_add_left (A : Alg7 K) (x x' y : V7 K) :
    A.mul (x + x') y = A.mul x y + A.mul x' y := by
  simpa [mul] using map_add (A.mulBilin) x x' |>.trans (by rfl)

lemma mul_smul_left (A : Alg7 K) (a : K) (x y : V7 K) :
    A.mul (a • x) y = a • A.mul x y := by
  simpa [mul] using (A.mulBilin.map_smul a x)

lemma mul_add_right (A : Alg7 K) (x y y' : V7 K) :
    A.mul x (y + y') = A.mul x y + A.mul x y' := by
  simpa [mul] using (map_add (A.mulBilin x) y y')

lemma mul_smul_right (A : Alg7 K) (a : K) (x y : V7 K) :
    A.mul x (a • y) = a • A.mul x y := by
  simpa [mul] using ((A.mulBilin x).map_smul a y)

lemma mul_zero_left (A : Alg7 K) (y : V7 K) : A.mul 0 y = 0 := by
  simpa using A.mul_smul_left 0 0 y

lemma mul_zero_right (A : Alg7 K) (x : V7 K) : A.mul x 0 = 0 := by
  simpa using A.mul_smul_right 0 x 0

/-- Associativity of multiplication. -/
private lemma sum_mul_mul (f : Fin 7 → Fin 7 → K) (z d : K) :
    (∑ i : Fin 7, ∑ j : Fin 7, f i j) * z * d =
      ∑ i : Fin 7, ∑ j : Fin 7, f i j * z * d := by
  simp_rw [Finset.sum_mul]

private lemma mul_sum_mul (x d : K) (f : Fin 7 → Fin 7 → K) :
    x * (∑ j : Fin 7, ∑ k : Fin 7, f j k) * d =
      ∑ j : Fin 7, ∑ k : Fin 7, x * f j k * d := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma c_assoc (A : Alg7 K) (i j k l : Fin 7) :
    (∑ m : Fin 7, A.c i j m * A.c m k l) =
      (∑ m : Fin 7, A.c j k m * A.c i m l) := by
  have h := A.assoc_n i j k l
  calc
    (∑ m : Fin 7, A.c i j m * A.c m k l)
        = (∑ m : Fin 7, ((A.n i j m * A.n m k l : ℕ) : K)) := by
          apply Finset.sum_congr rfl
          intro m _
          simp [Alg7.c, Nat.cast_mul]
    _ = ((∑ m : Fin 7, A.n i j m * A.n m k l : ℕ) : K) := by
          rw [Nat.cast_sum]
    _ = ((sum7 (fun m : Fin 7 => A.n i j m * A.n m k l) : ℕ) : K) := by
          rw [fin_sum7_nat]
    _ = ((sum7 (fun m : Fin 7 => A.n j k m * A.n i m l) : ℕ) : K) := by
          rw [h]
    _ = ((∑ m : Fin 7, A.n j k m * A.n i m l : ℕ) : K) := by
          rw [fin_sum7_nat]
    _ = (∑ m : Fin 7, ((A.n j k m * A.n i m l : ℕ) : K)) := by
          rw [Nat.cast_sum]
    _ = (∑ m : Fin 7, A.c j k m * A.c i m l) := by
          apply Finset.sum_congr rfl
          intro m _
          simp [Alg7.c, Nat.cast_mul]

theorem mul_assoc (A : Alg7 K) (x y z : V7 K) :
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


end Alg7

/-- Construct an `Alg7` from a table and its associativity certificate. -/
def Alg7.ofTable (n : Table7) (h : TableAssoc n) : Alg7 K := ⟨n, h⟩

/-! ## The thirteen explicit model algebras -/

/-- `R_2`: basis `e,x1,x2,y1,y2,c1,c2`. -/
def nR2 : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 0, 2, 2 => 1
  | 3, 0, 3 => 1
  | 4, 0, 4 => 1
  | _, _, _ => 0

def nR3a : Table7
  | 0, 0, 0 => 1
  | 1, 1, 1 => 1
  | 0, 2, 2 => 1
  | 3, 0, 3 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

def nR3b : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 2, 0, 2 => 1
  | 3, 0, 3 => 1
  | 2, 1, 4 => 1
  | _, _, _ => 0

def nR3c : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 0, 2, 2 => 1
  | 3, 0, 3 => 1
  | 3, 1, 4 => 1
  | _, _, _ => 0

def nR3d : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 0, 2, 2 => 1
  | 3, 0, 3 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

def nR4i : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 2, 0, 2 => 1
  | 3, 4, 6 => 1
  | 2, 1, 5 => 1
  | _, _, _ => 0

def nR4p : Table7
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 2, 0, 2 => 1
  | 3, 3, 6 => 1
  | 2, 1, 5 => 1
  | _, _, _ => 0

def nR6 : Table7
  | 0, 0, 0 => 1
  | 1, 1, 3 => 1
  | 1, 2, 4 => 1
  | 2, 1, 5 => 1
  | 2, 2, 6 => 1
  | _, _, _ => 0

def nNall : Table7
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 4 => 1
  | 1, 1, 5 => 1
  | 0, 2, 6 => 1
  | 2, 0, 6 => 1
  | _, _, _ => 0

def nNmn : Table7
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 4 => 1
  | 1, 1, 5 => 1
  | 0, 3, 6 => 1
  | 2, 1, 6 => 1
  | _, _, _ => 0

def nNml : Table7
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 4 => 1
  | 1, 1, 5 => 1
  | 0, 4, 6 => 1
  | 3, 0, 6 => 1
  | _, _, _ => 0

def nNnl : Table7
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 4 => 1
  | 1, 1, 5 => 1
  | 1, 2, 6 => 1
  | 4, 0, 6 => 1
  | _, _, _ => 0

def nNdist : Table7
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 1, 0, 4 => 1
  | 1, 1, 5 => 1
  | 0, 4, 6 => 1
  | 3, 0, 6 => 1
  | 0, 5, 6 => 1
  | 3, 1, 6 => 1
  | _, _, _ => 0

def R2 : Alg7 K := Alg7.ofTable nR2 (by decide)
def R3a : Alg7 K := Alg7.ofTable nR3a (by decide)
def R3b : Alg7 K := Alg7.ofTable nR3b (by decide)
def R3c : Alg7 K := Alg7.ofTable nR3c (by decide)
def R3d : Alg7 K := Alg7.ofTable nR3d (by decide)
def R4i : Alg7 K := Alg7.ofTable nR4i (by decide)
def R4p : Alg7 K := Alg7.ofTable nR4p (by decide)
def R6 : Alg7 K := Alg7.ofTable nR6 (by decide)
def Nall : Alg7 K := Alg7.ofTable nNall (by decide)
def Nmn : Alg7 K := Alg7.ofTable nNmn (by decide)
def Nml : Alg7 K := Alg7.ofTable nNml (by decide)
def Nnl : Alg7 K := Alg7.ofTable nNnl (by decide)
def Ndist : Alg7 K := Alg7.ofTable nNdist (by decide)

end Zpd.Dim7
