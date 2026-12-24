import Mathlib
import Research.Zpd.NonunitalPart2

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false

namespace ZpdPapers

section CounterFunctional

variable (K : Type*) [Field K]

/-- Coordinate functional on `CounterAlgebra K d` extracting the `i`-th coordinate of `w`. -/
def alphaAt (d : ℕ) (i : Fin d) : CounterAlgebra K d →ₗ[K] K where
  toFun x := x.1 i
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

@[simp] lemma alphaAt_apply (d : ℕ) (i : Fin d) (x : CounterAlgebra K d) :
    alphaAt K d i x = x.1 i := rfl

/-- Standard basis vector in the `W` component, regarded as an element of `A`. -/
def basisElem (d : ℕ) (i : Fin d) : CounterAlgebra K d :=
  (Pi.single i (1 : K), 0)

@[simp] lemma basisElem_fst (d : ℕ) (i : Fin d) :
    (basisElem K d i).1 = Pi.single i (1 : K) := rfl

lemma alphaAt_basisElem (d : ℕ) (i j : Fin d) :
    alphaAt K d i (basisElem K d j) = if j = i then (1 : K) else 0 := by
  simp [alphaAt, basisElem, Pi.single_apply, eq_comm]

lemma outer_basisElem (d : ℕ) (i j : Fin d) :
    outerMatrix K d (Pi.single i (1 : K)) (Pi.single j (1 : K)) =
      Matrix.single i j (1 : K) := by
  ext a b
  by_cases h1 : a = i <;> by_cases h2 : b = j
  · subst a; subst b; simp [outerMatrix]
  · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h2]
  · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1]
  · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]

lemma basisElem_mul_basisElem (d : ℕ) (i j : Fin d) :
    basisElem K d i * basisElem K d j =
      (0, Submodule.Quotient.mk (p := K0Submodule K d) (Matrix.single i j (1 : K))) := by
  simp [basisElem, counter_mul_apply, outer_basisElem]

/-- Sum of the first `n` diagonal matrix units plus the last one is the identity. -/
lemma sum_castSucc_outer_add_last (n : ℕ) :
    (∑ j : Fin n,
        outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
          (Pi.single (Fin.castSucc j) (1 : K))) +
      outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
        (Pi.single (Fin.last n) (1 : K)) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
  ext i k
  rw [Matrix.add_apply, Matrix.sum_apply]
  have hterm : ∀ j : Fin n,
      outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
        (Pi.single (Fin.castSucc j) (1 : K)) i k =
      if i = Fin.castSucc j ∧ k = Fin.castSucc j then (1 : K) else 0 := by
    intro j
    by_cases h1 : i = Fin.castSucc j <;> by_cases h2 : k = Fin.castSucc j
    · subst i; subst k; simp [outerMatrix]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h2]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]
  have hlast : outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
      (Pi.single (Fin.last n) (1 : K)) i k =
      if i = Fin.last n ∧ k = Fin.last n then (1 : K) else 0 := by
    by_cases h1 : i = Fin.last n <;> by_cases h2 : k = Fin.last n
    · subst i; subst k; simp [outerMatrix]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h2]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1]
    · simp [outerMatrix, Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), hlast, Matrix.one_apply]
  by_cases hik : i = k
  · subst k
    rw [if_pos rfl]
    refine Fin.lastCases ?_ ?_ i
    · have hsum : (∑ j : Fin n,
          (if Fin.last n = Fin.castSucc j ∧ Fin.last n = Fin.castSucc j then
            (1 : K) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro hcon
        exact Fin.castSucc_ne_last j hcon.1.symm
      have hl : (if Fin.last n = Fin.last n ∧ Fin.last n = Fin.last n then
          (1 : K) else 0) = 1 := by rw [if_pos ⟨rfl, rfl⟩]
      rw [hsum, hl, zero_add]
    · intro j0
      have hsum : (∑ j : Fin n,
          (if Fin.castSucc j0 = Fin.castSucc j ∧ Fin.castSucc j0 = Fin.castSucc j then
            (1 : K) else 0)) = 1 := by
        rw [Fintype.sum_eq_single j0]
        · rw [if_pos ⟨rfl, rfl⟩]
        · intro j hj
          have hne : Fin.castSucc j0 ≠ Fin.castSucc j := by
            intro h
            have h' : j0 = j := Fin.castSucc_injective n h
            exact hj h'.symm
          simp [hne]
      have hl : (if Fin.castSucc j0 = Fin.last n ∧ Fin.castSucc j0 = Fin.last n then
          (1 : K) else 0) = 0 := by
        rw [if_neg]
        intro hcon; exact Fin.castSucc_ne_last j0 hcon.1
      rw [hsum, hl, add_zero]
  · rw [if_neg hik]
    have hsum0 : (∑ j : Fin n,
        (if i = Fin.castSucc j ∧ k = Fin.castSucc j then (1 : K) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hcon
      exact hik (hcon.1.trans hcon.2.symm)
    have hlast0 : (if i = Fin.last n ∧ k = Fin.last n then (1 : K) else 0) = 0 := by
      rw [if_neg]
      intro hcon
      exact hik (hcon.1.trans hcon.2.symm)
    rw [hsum0, hlast0, zero_add]

/-- The quotient identity `∑_{j<n} e_j e_jᵀ = - e_n e_nᵀ` in `P = M_d/K_0`. -/
lemma mk_sum_castSucc_eq_neg_last (n : ℕ) :
    Submodule.Quotient.mk (p := K0Submodule K (n + 1))
        (∑ j : Fin n,
          outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
            (Pi.single (Fin.castSucc j) (1 : K))) =
      - Submodule.Quotient.mk (p := K0Submodule K (n + 1))
          (outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
            (Pi.single (Fin.last n) (1 : K))) := by
  have hsplit := sum_castSucc_outer_add_last K n
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    outerMatrix K (n + 1) (Pi.single (Fin.last n) (1 : K))
      (Pi.single (Fin.last n) (1 : K))
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    ∑ j : Fin n,
      outerMatrix K (n + 1) (Pi.single (Fin.castSucc j) (1 : K))
        (Pi.single (Fin.castSucc j) (1 : K))
  have hsum_eq : S = 1 - L := by
    exact eq_sub_iff_add_eq.mpr (by simpa [S, L] using hsplit)
  have h1mem : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ∈ K0Submodule K (n + 1) := by
    refine ⟨1, 0, ?_, ?_⟩
    · intro i j h; simp
    · simp only [one_smul, add_zero]
  have hmk1 : Submodule.Quotient.mk (p := K0Submodule K (n + 1))
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 0 :=
    (Submodule.Quotient.mk_eq_zero (K0Submodule K (n + 1))).mpr h1mem
  calc
    Submodule.Quotient.mk (p := K0Submodule K (n + 1)) S
        = Submodule.Quotient.mk (p := K0Submodule K (n + 1)) (1 - L) := by rw [hsum_eq]
    _ = Submodule.Quotient.mk (p := K0Submodule K (n + 1))
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) -
        Submodule.Quotient.mk (p := K0Submodule K (n + 1)) L := by
          change (Submodule.mkQ (K0Submodule K (n + 1))) (1 - L) = _ 
          rw [map_sub]
          rfl
    _ = - Submodule.Quotient.mk (p := K0Submodule K (n + 1)) L := by
          rw [hmk1, zero_sub]

/-- The bilinear functional `φ` of Theorem `thm:counterexample`. -/
noncomputable def counterPhi (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) →ₗ[K]
      Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun X Y => ∑ j : Fin n,
      alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
      alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩))
    (by
      intro X X' Y
      rw [show (∑ j : Fin n,
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ ((X + X') ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) =
          (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) +
          (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X' ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) by
        simp only [Matrix.add_apply, map_add, add_mul]
        rw [Finset.sum_add_distrib]])
    (by
      intro c X Y
      rw [show (∑ j : Fin n,
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ ((c • X) ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) =
          c * (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) by
        simp only [Matrix.smul_apply, map_smul, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => mul_assoc c _ _)]
      simp [smul_eq_mul])
    (by
      intro X Y Y'
      rw [show (∑ j : Fin n,
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ ((Y + Y') j ⟨0, by exact nat_pos_of_two_le hn⟩)) =
          (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) +
          (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y' j ⟨0, by exact nat_pos_of_two_le hn⟩)) by
        simp only [Matrix.add_apply, map_add, mul_add]
        rw [Finset.sum_add_distrib]])
    (by
      intro c X Y
      rw [show (∑ j : Fin n,
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
          alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ ((c • Y) j ⟨0, by exact nat_pos_of_two_le hn⟩)) =
          c * (∑ j : Fin n,
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (X ⟨0, by exact nat_pos_of_two_le hn⟩ j) *
            alphaAt K (n + 1) ⟨0, Nat.succ_pos n⟩ (Y j ⟨0, by exact nat_pos_of_two_le hn⟩)) by
        simp only [Matrix.smul_apply, map_smul, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring]
      simp [smul_eq_mul])

@[simp] lemma counterPhi_apply (n : ℕ) (hn : 2 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1))) :
    counterPhi K n hn X Y = ∑ j : Fin n,
      (X ⟨0, by exact nat_pos_of_two_le hn⟩ j).1 ⟨0, Nat.succ_pos n⟩ *
      (Y j ⟨0, by exact nat_pos_of_two_le hn⟩).1 ⟨0, Nat.succ_pos n⟩ := rfl

lemma counterPhi_eq_zero_of_mul_eq_zero (n : ℕ) (hn : 2 ≤ n)
    {X Y : Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1))}
    (hXY : X * Y = 0) : counterPhi K n hn X Y = 0 := by
  let i0 : Fin n := ⟨0, by exact nat_pos_of_two_le hn⟩
  let d := n + 1
  let i00 : Fin d := ⟨0, Nat.succ_pos n⟩
  have hentry : (X * Y) i0 i0 = 0 := by simp [hXY]
  rw [Matrix.mul_apply] at hentry
  let w : Fin n → Fin d → K := fun j => (X i0 j).1
  let v : Fin n → Fin d → K := fun j => (Y j i0).1
  let T : Matrix (Fin d) (Fin d) K := ∑ j : Fin n, outerMatrix K d (w j) (v j)
  have hTmem : T ∈ K0Submodule K d := by
    have hsecond : (∑ j : Fin n, X i0 j * Y j i0).2 = 0 := by
      have h := congrArg Prod.snd hentry
      simpa using h
    rw [Prod.snd_sum] at hsecond
    have hsum_mk : (∑ j : Fin n, (X i0 j * Y j i0).2) =
        Submodule.Quotient.mk (p := K0Submodule K d) T := by
      have hterm : ∀ j : Fin n, (X i0 j * Y j i0).2 =
          Submodule.mkQ (K0Submodule K d) (outerMatrix K d (w j) (v j)) := by
        intro j; rfl
      calc (∑ j : Fin n, (X i0 j * Y j i0).2)
          = ∑ j : Fin n,
              Submodule.mkQ (K0Submodule K d) (outerMatrix K d (w j) (v j)) := by
              exact Finset.sum_congr rfl (fun j _ => hterm j)
        _ = Submodule.mkQ (K0Submodule K d) T := by
              change (∑ j : Fin n,
                Submodule.mkQ (K0Submodule K d) (outerMatrix K d (w j) (v j))) =
                Submodule.mkQ (K0Submodule K d)
                  (∑ j : Fin n, outerMatrix K d (w j) (v j))
              exact (map_sum (Submodule.mkQ (K0Submodule K d))
                (fun j : Fin n => outerMatrix K d (w j) (v j)) Finset.univ).symm
        _ = Submodule.Quotient.mk (p := K0Submodule K d) T := rfl
    rw [hsum_mk] at hsecond
    exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mp hsecond
  have hrankT : T.rank ≤ d - 1 := by
    have hr := rank_sum_outer_le K d n w v
    have hd : d - 1 = n := by simp [d]
    simpa [T, hd] using hr
  have hTupper := lemma_rank K d hTmem hrankT
  have hT00 : T i00 i00 = 0 := hTupper i00 i00 le_rfl
  have hTeq : T i00 i00 = counterPhi K n hn X Y := by
    simp [T, counterPhi_apply, Matrix.sum_apply, outerMatrix, w, v, i0, i00]
  rw [← hTeq]
  exact hT00

end CounterFunctional

end ZpdPapers
