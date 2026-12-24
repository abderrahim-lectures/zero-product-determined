import Mathlib
import Research.Zpd.NonunitalPart3

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false

namespace ZpdPapers

section CounterExample

variable (K : Type*) [Field K]

@[simp] lemma basisElem_zero_snd (d : ℕ) (i : Fin d) :
    (basisElem K d i).2 = 0 := rfl

lemma sum_basisElem_mul_self (n : ℕ) :
    (∑ j : Fin n,
        basisElem K (n + 1) (Fin.castSucc j) *
          basisElem K (n + 1) (Fin.castSucc j)) =
      (0, - Submodule.Quotient.mk (p := K0Submodule K (n + 1))
        (outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
          (Pi.single (Fin.last n) (1 : K)))) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp [basisElem_mul_basisElem]
  · rw [Prod.snd_sum]
    have hterm : ∀ j : Fin n,
        (basisElem K (n + 1) (Fin.castSucc j) *
          basisElem K (n + 1) (Fin.castSucc j)).2 =
        Submodule.mkQ (K0Submodule K (n + 1))
          (outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
            (Pi.single (Fin.castSucc j) (1 : K))) := by
      intro j
      rw [basisElem_mul_basisElem, outer_basisElem]
      rfl
    calc (∑ j : Fin n,
          (basisElem K (n + 1) (Fin.castSucc j) *
            basisElem K (n + 1) (Fin.castSucc j)).2)
        = ∑ j : Fin n,
            Submodule.mkQ (K0Submodule K (n + 1))
              (outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
                (Pi.single (Fin.castSucc j) (1 : K))) := by
            exact Finset.sum_congr rfl (fun j _ => hterm j)
      _ = Submodule.mkQ (K0Submodule K (n + 1))
            (∑ j : Fin n,
              outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
                (Pi.single (Fin.castSucc j) (1 : K))) := by
            exact (map_sum (Submodule.mkQ (K0Submodule K (n + 1)))
              (fun j : Fin n => outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
                (Pi.single (Fin.castSucc j) (1 : K))) Finset.univ).symm
      _ = - Submodule.Quotient.mk (p := K0Submodule K (n + 1))
            (outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
              (Pi.single (Fin.last n) (1 : K))) :=
            mk_sum_castSucc_eq_neg_last K n

lemma neg_basisElem_last_mul_self (n : ℕ) :
    (- basisElem K (n + 1) (Fin.last n)) * basisElem K (n + 1) (Fin.last n) =
      (0, - Submodule.Quotient.mk (p := K0Submodule K (n + 1))
        (outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
          (Pi.single (Fin.last n) (1 : K)))) := by
  have hneg : (- basisElem K (n + 1) (Fin.last n)).1 =
      - (Pi.single (Fin.last n) (1 : K)) := rfl
  rw [counter_mul_apply, hneg]
  congr 1
  have hbasis : (basisElem K (n + 1) (Fin.last n)).1 =
      Pi.single (Fin.last n) (1 : K) := rfl
  have houter : outerMatrix K (n + 1)
      (- (Pi.single (Fin.last n) (1 : K))) (Pi.single (Fin.last n) (1 : K)) =
      - outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
        (Pi.single (Fin.last n) (1 : K)) := by
    ext i j
    simp [outerMatrix, neg_mul]
  rw [hbasis, houter, Submodule.Quotient.mk_neg]

/-- First row matrix `X` from the proof of Theorem `thm:counterexample`. -/
noncomputable def testX (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) :=
  Matrix.of fun i j =>
    if i = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) then basisElem K (n + 1) (Fin.castSucc j) else 0

/-- First column matrix `Y` from the proof of Theorem `thm:counterexample`. -/
noncomputable def testY (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) :=
  Matrix.of fun i j =>
    if j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) then basisElem K (n + 1) (Fin.castSucc i) else 0

/-- The matrix `X'` supported at `(1,1)` with value `-e_d`. -/
noncomputable def testX' (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) :=
  Matrix.of fun i j =>
    if i = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) ∧ j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) then
      - basisElem K (n + 1) (Fin.last n)
    else 0

/-- The matrix `Y'` supported at `(1,1)` with value `e_d`. -/
noncomputable def testY' (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) :=
  Matrix.of fun i j =>
    if i = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) ∧ j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) then
      basisElem K (n + 1) (Fin.last n)
    else 0

lemma testX_mul_testY_eq (n : ℕ) (hn : 2 ≤ n) :
    testX K n hn * testY K n hn = testX' K n hn * testY' K n hn := by
  let i0 : Fin n := ⟨0, by exact nat_pos_of_two_le hn⟩
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i = i0
  · subst i
    by_cases hk : k = i0
    · subst k
      calc (∑ j : Fin n, testX K n hn i0 j * testY K n hn j i0)
          = ∑ j : Fin n,
              basisElem K (n + 1) (Fin.castSucc j) *
                basisElem K (n + 1) (Fin.castSucc j) := by
              apply Finset.sum_congr rfl
              intro j _
              have hx : testX K n hn i0 j =
                  basisElem K (n + 1) (Fin.castSucc j) := by simp [testX, i0]
              have hy : testY K n hn j i0 =
                  basisElem K (n + 1) (Fin.castSucc j) := by simp [testY, i0]
              rw [hx, hy]
        _ = (0, - Submodule.Quotient.mk (p := K0Submodule K (n + 1))
              (outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
                (Pi.single (Fin.last n) (1 : K)))) := sum_basisElem_mul_self K n
        _ = ∑ j : Fin n, testX' K n hn i0 j * testY' K n hn j i0 := by
              rw [Finset.sum_eq_single i0]
              · have hx : testX' K n hn i0 i0 =
                    - basisElem K (n + 1) (Fin.last n) := by simp [testX', i0]
                have hy : testY' K n hn i0 i0 =
                    basisElem K (n + 1) (Fin.last n) := by simp [testY', i0]
                rw [hx, hy]
                exact (neg_basisElem_last_mul_self K n).symm
              · intro j _ hj
                have hx : testX' K n hn i0 j = 0 := by
                  have hc : ¬ (i0 = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) ∧
                      j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n)) := by
                    intro h; exact hj h.2
                  simp [testX', hc]
                rw [hx, zero_mul]
              · intro h; exact absurd (Finset.mem_univ i0) h
    · calc (∑ j : Fin n, testX K n hn i0 j * testY K n hn j k)
          = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have hy : testY K n hn j k = 0 := by
              have hc : ¬ (k = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n)) := by
                intro h; exact hk h
              simp [testY, hc]
            rw [hy, mul_zero]
        _ = ∑ j : Fin n, testX' K n hn i0 j * testY' K n hn j k := by
            symm
            apply Finset.sum_eq_zero
            intro j _
            have hy : testY' K n hn j k = 0 := by
              have hc : ¬ (j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) ∧
                  k = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n)) := by
                intro h; exact hk h.2
              simp [testY', hc]
            rw [hy, mul_zero]
  · calc (∑ j : Fin n, testX K n hn i j * testY K n hn j k)
        = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hx : testX K n hn i j = 0 := by
            have hc : ¬ (i = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n)) := by
              intro h; exact hi h
            simp [testX, hc]
          rw [hx, zero_mul]
      _ = ∑ j : Fin n, testX' K n hn i j * testY' K n hn j k := by
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hx : testX' K n hn i j = 0 := by
            have hc : ¬ (i = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n) ∧
                j = (⟨0, by exact nat_pos_of_two_le hn⟩ : Fin n)) := by
              intro h; exact hi h.1
            simp [testX', hc]
          rw [hx, zero_mul]

lemma counterPhi_testXY (n : ℕ) (hn : 2 ≤ n) :
    counterPhi K n hn (testX K n hn) (testY K n hn) = 1 := by
  let i0 : Fin n := ⟨0, by exact nat_pos_of_two_le hn⟩
  let i00 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  rw [counterPhi_apply]
  have hterm : ∀ j : Fin n,
      (testX K n hn ⟨0, by exact nat_pos_of_two_le hn⟩ j).1 ⟨0, Nat.succ_pos n⟩ *
        (testY K n hn j ⟨0, by exact nat_pos_of_two_le hn⟩).1 ⟨0, Nat.succ_pos n⟩ =
      if j = i0 then (1 : K) else 0 := by
    intro j
    have hX : testX K n hn ⟨0, by exact nat_pos_of_two_le hn⟩ j =
        basisElem K (n + 1) (Fin.castSucc j) := by simp [testX, i0]
    have hY : testY K n hn j ⟨0, by exact nat_pos_of_two_le hn⟩ =
        basisElem K (n + 1) (Fin.castSucc j) := by simp [testY, i0]
    have hα : (basisElem K (n + 1) (Fin.castSucc j)).1 ⟨0, Nat.succ_pos n⟩ =
        if j = i0 then (1 : K) else 0 := by
      change alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩
        (basisElem K (n + 1) (Fin.castSucc j)) = _
      rw [alphaAt_basisElem]
      by_cases hj : j = i0
      · subst j
        rw [if_pos]
        · simp [i00, i0]
        · apply Fin.ext
          simp [i00, i0]
      · rw [if_neg]
        · simp [hj]
        · intro h
          apply hj
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp [i00] at hv
          simpa [i0] using hv
    rw [hX, hY, hα]
    by_cases hj : j = i0 <;> simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [Fintype.sum_eq_single i0]
  · rw [if_pos rfl]
  · intro j hj
    simp [hj]

lemma counterPhi_testX'Y' (n : ℕ) (hn : 2 ≤ n) :
    counterPhi K n hn (testX' K n hn) (testY' K n hn) = 0 := by
  let i0 : Fin n := ⟨0, by exact nat_pos_of_two_le hn⟩
  let i00 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  rw [counterPhi_apply]
  have hterm : ∀ j : Fin n,
      (testX' K n hn ⟨0, by exact nat_pos_of_two_le hn⟩ j).1 ⟨0, Nat.succ_pos n⟩ *
        (testY' K n hn j ⟨0, by exact nat_pos_of_two_le hn⟩).1 ⟨0, Nat.succ_pos n⟩ = 0 := by
    intro j
    by_cases hj : j = i0
    · subst j
      have hlast_ne : Fin.last n ≠ i00 := by
        intro h
        have hv := congrArg Fin.val h
        simp [i00] at hv
        exact absurd hv (Nat.ne_of_gt (nat_pos_of_two_le hn))
      have hX' : testX' K n hn ⟨0, by exact nat_pos_of_two_le hn⟩ i0 =
          - basisElem K (n + 1) (Fin.last n) := by simp [testX', i0]
      have hY' : testY' K n hn i0 ⟨0, by exact nat_pos_of_two_le hn⟩ =
          basisElem K (n + 1) (Fin.last n) := by simp [testY', i0]
      have hα0 : alphaAt K (n + 1) i00 (basisElem K (n + 1) (Fin.last n)) = 0 := by
        change alphaAt K (n + 1) i00 (basisElem K (n + 1) (Fin.last n)) = 0
        rw [alphaAt_basisElem, if_neg]
        exact hlast_ne
      rw [hX', hY']
      change alphaAt K (n + 1) i00 (- basisElem K (n + 1) (Fin.last n)) *
          alphaAt K (n + 1) i00 (basisElem K (n + 1) (Fin.last n)) = 0
      rw [map_neg, hα0, neg_zero, zero_mul]
    · have hX' : testX' K n hn ⟨0, by exact nat_pos_of_two_le hn⟩ j = 0 := by
        simp [testX', i0, hj]
      rw [hX']
      change alphaAt K (n + 1) i00 (0 : CounterAlgebra K (n + 1)) *
          alphaAt K (n + 1) i00 (testY' K n hn j ⟨0, by exact nat_pos_of_two_le hn⟩) = 0
      rw [map_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp only [Finset.sum_const_zero]

/-- Theorem `thm:counterexample` of the first paper: `M_n(A)` is not zpd. -/
theorem thm_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsZPDAlgebra (K := K)
      (A := Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1))) := by
  intro hz
  let i0 : Fin n := ⟨0, by exact nat_pos_of_two_le hn⟩
  obtain ⟨tau, htau⟩ := hz (counterPhi K n hn)
    (fun X Y hXY => counterPhi_eq_zero_of_mul_eq_zero K n hn hXY)
  have h1 := htau (testX K n hn) (testY K n hn)
  have h2 := htau (testX' K n hn) (testY' K n hn)
  change counterPhi K n hn (testX K n hn) (testY K n hn) =
      tau (testX K n hn * testY K n hn) at h1
  change counterPhi K n hn (testX' K n hn) (testY' K n hn) =
      tau (testX' K n hn * testY' K n hn) at h2
  have hmul := testX_mul_testY_eq K n hn
  have hphi1 := counterPhi_testXY K n hn
  have hphi2 := counterPhi_testX'Y' K n hn
  rw [hphi1] at h1
  rw [hphi2] at h2
  rw [hmul] at h1
  rw [← h1] at h2
  norm_num at h2

end CounterExample

end ZpdPapers
