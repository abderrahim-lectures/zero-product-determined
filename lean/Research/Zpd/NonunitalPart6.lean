import Mathlib
import Research.Zpd.NonunitalPart5

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZpdPapers

section ZeroProductBalancedMatrix

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]
variable {n : ℕ}

abbrev Mat (K : Type*) (A : Type*) [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) :=
  Matrix (Fin n) (Fin n) A

noncomputable def matF (X Y Z : Mat K A n) : Mat K A n ⊗[K] Mat K A n :=
  (X * Y) ⊗ₜ[K] Z - X ⊗ₜ[K] (Y * Z)

lemma matF_zero_left (Y Z : Mat K A n) : matF (K := K) (A := A) 0 Y Z = 0 := by
  simp [matF]

lemma matF_add_left (X₁ X₂ Y Z : Mat K A n) :
    matF (K := K) (A := A) (X₁ + X₂) Y Z =
      matF (K := K) (A := A) X₁ Y Z + matF (K := K) (A := A) X₂ Y Z := by
  simp [matF, Matrix.add_mul, TensorProduct.add_tmul, sub_eq_add_neg]
  abel

lemma matF_add_mid (X Y₁ Y₂ Z : Mat K A n) :
    matF (K := K) (A := A) X (Y₁ + Y₂) Z =
      matF (K := K) (A := A) X Y₁ Z + matF (K := K) (A := A) X Y₂ Z := by
  simp [matF, Matrix.mul_add, Matrix.add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    sub_eq_add_neg]
  abel

lemma matF_add_right (X Y Z₁ Z₂ : Mat K A n) :
    matF (K := K) (A := A) X Y (Z₁ + Z₂) =
      matF (K := K) (A := A) X Y Z₁ + matF (K := K) (A := A) X Y Z₂ := by
  simp [matF, Matrix.mul_add, Matrix.add_mul, TensorProduct.tmul_add, sub_eq_add_neg]
  abel

lemma matF_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat K A n) (Y Z : Mat K A n) :
    matF (K := K) (A := A) (∑ i ∈ s, f i) Y Z =
      ∑ i ∈ s, matF (K := K) (A := A) (f i) Y Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matF_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, matF_add_left, ih]

lemma matF_sum_mid {ι : Type*} (s : Finset ι) (f : ι → Mat K A n) (X Z : Mat K A n) :
    matF (K := K) (A := A) X (∑ i ∈ s, f i) Z =
      ∑ i ∈ s, matF (K := K) (A := A) X (f i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matF]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, matF_add_mid, ih]

lemma matF_sum_right {ι : Type*} (s : Finset ι) (f : ι → Mat K A n) (X Y : Mat K A n) :
    matF (K := K) (A := A) X Y (∑ i ∈ s, f i) =
      ∑ i ∈ s, matF (K := K) (A := A) X Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matF]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, matF_add_right, ih]

lemma gt38_link1 (i l q r : Fin n) (a b c : A) (hrl : r ≠ l) :
    Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single l q c -
      Matrix.single i r a ⊗ₜ[K] Matrix.single r q (b * c) ∈
      Z2Algebra (K := K) (A := Mat K A n) := by
  let P : Mat K A n := Matrix.single i l (a * b) + Matrix.single i r a
  let Q : Mat K A n := Matrix.single l q c - Matrix.single r q (b * c)
  have hPQ : P * Q = 0 := by
    simp [P, Q, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hrl, Ne.symm hrl, mul_assoc]
  have hZPQ : P ⊗ₜ[K] Q ∈ Z2Algebra (K := K) (A := Mat K A n) :=
    tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n)) (by simpa [mulBilin] using hPQ)
  let T1 := Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single l q c
  let Z1 := Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single r q (b * c)
  let Z2 := Matrix.single i r a ⊗ₜ[K] Matrix.single l q c
  let W := Matrix.single i r a ⊗ₜ[K] Matrix.single r q (b * c)
  have hExp : P ⊗ₜ[K] Q = T1 - Z1 + Z2 - W := by
    simp only [P, Q, TensorProduct.add_tmul, TensorProduct.tmul_sub]
    abel
  have hZ1 : Z1 ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    apply tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n))
    have hp : Matrix.single i l (a * b) * Matrix.single r q (b * c) = 0 :=
      Matrix.single_mul_single_of_ne (a * b) i l r (Ne.symm hrl) (b * c)
    simpa [mulBilin] using hp
  have hZ2 : Z2 ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    apply tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n))
    have hp : Matrix.single i r a * Matrix.single l q c = 0 :=
      Matrix.single_mul_single_of_ne a i r l hrl c
    simpa [mulBilin] using hp
  have hT1W : T1 - W ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    have heq : T1 - W = (P ⊗ₜ[K] Q) + Z1 - Z2 := by rw [hExp]; abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hZPQ hZ1) hZ2
  simpa [T1, W] using hT1W

lemma gt38_link2 (i j q r : Fin n) (a b c : A) (hrj : r ≠ j) :
    Matrix.single i j a ⊗ₜ[K] Matrix.single j q (b * c) -
      Matrix.single i r a ⊗ₜ[K] Matrix.single r q (b * c) ∈
      Z2Algebra (K := K) (A := Mat K A n) := by
  let P : Mat K A n := Matrix.single i j a + Matrix.single i r a
  let Q : Mat K A n := Matrix.single j q (b * c) - Matrix.single r q (b * c)
  have hPQ : P * Q = 0 := by
    simp [P, Q, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hrj, Ne.symm hrj]
  have hZPQ : P ⊗ₜ[K] Q ∈ Z2Algebra (K := K) (A := Mat K A n) :=
    tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n)) (by simpa [mulBilin] using hPQ)
  let T := Matrix.single i j a ⊗ₜ[K] Matrix.single j q (b * c)
  let Z1 := Matrix.single i j a ⊗ₜ[K] Matrix.single r q (b * c)
  let Z2 := Matrix.single i r a ⊗ₜ[K] Matrix.single j q (b * c)
  let W := Matrix.single i r a ⊗ₜ[K] Matrix.single r q (b * c)
  have hExp : P ⊗ₜ[K] Q = T - Z1 + Z2 - W := by
    simp only [P, Q, TensorProduct.add_tmul, TensorProduct.tmul_sub]
    abel
  have hZ1 : Z1 ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    apply tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n))
    have hp : Matrix.single i j a * Matrix.single r q (b * c) = 0 :=
      Matrix.single_mul_single_of_ne a i j r (Ne.symm hrj) (b * c)
    simpa [mulBilin] using hp
  have hZ2 : Z2 ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    apply tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n))
    have hp : Matrix.single i r a * Matrix.single j q (b * c) = 0 :=
      Matrix.single_mul_single_of_ne a i r j hrj (b * c)
    simpa [mulBilin] using hp
  have hTW : T - W ∈ Z2Algebra (K := K) (A := Mat K A n) := by
    have heq : T - W = (P ⊗ₜ[K] Q) + Z1 - Z2 := by rw [hExp]; abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hZPQ hZ1) hZ2
  simpa [T, W] using hTW

lemma gt38_elementary (hn : 2 ≤ n) (i j k l p q : Fin n) (a b c : A) :
    matF (K := K) (A := A) (Matrix.single i j a) (Matrix.single k l b)
      (Matrix.single p q c) ∈ Z2Algebra (K := K) (A := Mat K A n) := by
  by_cases hjk : j = k
  · subst k
    by_cases hlp : l = p
    · subst p
      have hcard : 1 < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        exact lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hn
      obtain ⟨r, hrl⟩ := Fintype.exists_ne_of_one_lt_card hcard l
      let T1 := Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single l q c
      let T2 := Matrix.single i j a ⊗ₜ[K] Matrix.single j q (b * c)
      let W := Matrix.single i r a ⊗ₜ[K] Matrix.single r q (b * c)
      have h1 : T1 - W ∈ Z2Algebra (K := K) (A := Mat K A n) :=
        gt38_link1 (K := K) (A := A) i l q r a b c hrl
      have hmat : matF (K := K) (A := A) (Matrix.single i j a)
          (Matrix.single j l b) (Matrix.single l q c) = T1 - T2 := by
        simp [matF, T1, T2, Matrix.single_mul_single_same]
      rw [hmat]
      by_cases hrj : r = j
      · subst r
        simpa [T1, T2, W] using h1
      · have h2 : T2 - W ∈ Z2Algebra (K := K) (A := Mat K A n) :=
          gt38_link2 (K := K) (A := A) i j q r a b c hrj
        have hsub := Submodule.sub_mem _ h1 h2
        have heq : T1 - T2 = (T1 - W) - (T2 - W) := by abel
        rwa [heq]
    · have hprod : Matrix.single i l (a * b) * Matrix.single p q c = 0 :=
        Matrix.single_mul_single_of_ne (a * b) i l p hlp c
      have hmem : Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single p q c ∈
          Z2Algebra (K := K) (A := Mat K A n) :=
        tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n)) (by simpa [mulBilin] using hprod)
      have hmat : matF (K := K) (A := A) (Matrix.single i j a)
          (Matrix.single j l b) (Matrix.single p q c) =
          Matrix.single i l (a * b) ⊗ₜ[K] Matrix.single p q c := by
        simp [matF, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hlp]
      rwa [hmat]
  · by_cases hlp : l = p
    · subst p
      have hprod : Matrix.single i j a * Matrix.single k q (b * c) = 0 :=
        Matrix.single_mul_single_of_ne a i j k hjk (b * c)
      have hmem : Matrix.single i j a ⊗ₜ[K] Matrix.single k q (b * c) ∈
          Z2Algebra (K := K) (A := Mat K A n) :=
        tmul_mem_Z2 (μ := mulBilin (K := K) (A := Mat K A n)) (by simpa [mulBilin] using hprod)
      have hmat : matF (K := K) (A := A) (Matrix.single i j a)
          (Matrix.single k l b) (Matrix.single l q c) =
          - (Matrix.single i j a ⊗ₜ[K] Matrix.single k q (b * c)) := by
        simp [matF, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hjk]
      rw [hmat]
      exact Submodule.neg_mem _ hmem
    · have hmat : matF (K := K) (A := A) (Matrix.single i j a)
          (Matrix.single k l b) (Matrix.single p q c) = 0 := by
        simp [matF, Matrix.single_mul_single_of_ne, hjk, hlp]
      rw [hmat]
      exact Submodule.zero_mem _

lemma matF_expand_left (X Y Z : Mat K A n) :
    matF (K := K) (A := A) X Y Z =
      ∑ i : Fin n, ∑ j : Fin n,
        matF (K := K) (A := A) (Matrix.single i j (X i j)) Y Z := by
  calc matF (K := K) (A := A) X Y Z
      = matF (K := K) (A := A)
          (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (X i j)) Y Z := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    _ = ∑ i : Fin n,
          matF (K := K) (A := A)
            (∑ j : Fin n, Matrix.single i j (X i j)) Y Z := by
          simpa using matF_sum_left (K := K) (A := A) (s := Finset.univ)
            (f := fun i : Fin n => ∑ j : Fin n, Matrix.single i j (X i j)) Y Z
    _ = ∑ i : Fin n, ∑ j : Fin n,
          matF (K := K) (A := A) (Matrix.single i j (X i j)) Y Z := by
          apply Finset.sum_congr rfl
          intro i _
          simpa using matF_sum_left (K := K) (A := A) (s := Finset.univ)
            (f := fun j : Fin n => Matrix.single i j (X i j)) Y Z

lemma matF_expand_mid (X Y Z : Mat K A n) :
    matF (K := K) (A := A) X Y Z =
      ∑ k : Fin n, ∑ l : Fin n,
        matF (K := K) (A := A) X (Matrix.single k l (Y k l)) Z := by
  calc matF (K := K) (A := A) X Y Z
      = matF (K := K) (A := A) X
          (∑ k : Fin n, ∑ l : Fin n, Matrix.single k l (Y k l)) Z := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    _ = ∑ k : Fin n,
          matF (K := K) (A := A) X
            (∑ l : Fin n, Matrix.single k l (Y k l)) Z := by
          simpa using matF_sum_mid (K := K) (A := A) (s := Finset.univ)
            (f := fun k : Fin n => ∑ l : Fin n, Matrix.single k l (Y k l)) X Z
    _ = ∑ k : Fin n, ∑ l : Fin n,
          matF (K := K) (A := A) X (Matrix.single k l (Y k l)) Z := by
          apply Finset.sum_congr rfl
          intro k _
          simpa using matF_sum_mid (K := K) (A := A) (s := Finset.univ)
            (f := fun l : Fin n => Matrix.single k l (Y k l)) X Z

lemma matF_expand_right (X Y Z : Mat K A n) :
    matF (K := K) (A := A) X Y Z =
      ∑ p : Fin n, ∑ q : Fin n,
        matF (K := K) (A := A) X Y (Matrix.single p q (Z p q)) := by
  calc matF (K := K) (A := A) X Y Z
      = matF (K := K) (A := A) X Y
          (∑ p : Fin n, ∑ q : Fin n, Matrix.single p q (Z p q)) := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    _ = ∑ p : Fin n,
          matF (K := K) (A := A) X Y
            (∑ q : Fin n, Matrix.single p q (Z p q)) := by
          simpa using matF_sum_right (K := K) (A := A) (s := Finset.univ)
            (f := fun p : Fin n => ∑ q : Fin n, Matrix.single p q (Z p q)) X Y
    _ = ∑ p : Fin n, ∑ q : Fin n,
          matF (K := K) (A := A) X Y (Matrix.single p q (Z p q)) := by
          apply Finset.sum_congr rfl
          intro p _
          simpa using matF_sum_right (K := K) (A := A) (s := Finset.univ)
            (f := fun q : Fin n => Matrix.single p q (Z p q)) X Y

/-- Theorem `thm:gt38` of the first paper: matrix algebras are zero-product balanced. -/
theorem thm_gt38 (n : ℕ) (hn : 2 ≤ n) :
    IsZeroProductBalanced (K := K) (A := Mat K A n) := by
  intro X Y Z
  change matF (K := K) (A := A) X Y Z ∈ Z2Algebra (K := K) (A := Mat K A n)
  have hEq : matF (K := K) (A := A) X Y Z =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ p : Fin n, ∑ q : Fin n,
          matF (K := K) (A := A) (Matrix.single i j (X i j))
            (Matrix.single k l (Y k l)) (Matrix.single p q (Z p q)) := by
    calc matF (K := K) (A := A) X Y Z
        = ∑ i : Fin n, ∑ j : Fin n,
            matF (K := K) (A := A) (Matrix.single i j (X i j)) Y Z :=
            matF_expand_left X Y Z
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            matF (K := K) (A := A) (Matrix.single i j (X i j))
              (Matrix.single k l (Y k l)) Z := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact matF_expand_mid _ Y Z
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ∑ p : Fin n, ∑ q : Fin n,
              matF (K := K) (A := A) (Matrix.single i j (X i j))
                (Matrix.single k l (Y k l)) (Matrix.single p q (Z p q)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro l _
            exact matF_expand_right _ _ Z
  rw [hEq]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro j _
  apply Submodule.sum_mem; intro k _
  apply Submodule.sum_mem; intro l _
  apply Submodule.sum_mem; intro p _
  apply Submodule.sum_mem; intro q _
  exact gt38_elementary (K := K) (A := A) hn i j k l p q _ _ _

end ZeroProductBalancedMatrix

end ZpdPapers
