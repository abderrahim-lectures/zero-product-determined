import Research.Zpd.Dim7Alg
import Research.Zpd.Dim7Exact

/-!
# From an algebra decomposition to the 3×3 kernel slice

Let `A` be a seven-dimensional associative `K`-algebra, and let
`bX, bY : K⁷ ≃ K⁷` be two linear equivalences such that the images of the
last four standard basis vectors lie in `Ann_l(A)` (for `bX`) and in
`Ann_r(A)` (for `bY`).  Interpreting `bX` and `bY` as the bases of the two
factors of `A ⊗ A` adapted to a decomposition `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀`
as in (1.1), multiplication factors through the top-left 3×3 block.  This
module proves the coordinate formula

`μ_A(M) = β(topLeft (Φ M))`

and deduces `mAlg A = ZpdDim7Exact.mA (ker β)` (equation (4.3) of the paper).
-/

open scoped TensorProduct
open Matrix

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdDim7Bridge

open ZpdPaper
open Zpd.Dim7

variable {K : Type*} [Field K]

/-- The standard basis vector `e_i` of `K⁷` for `i < 3`, viewed as a vector
in `K⁷`. -/
def topVec (i : Fin 3) : V7 K :=
  bvec (Fin.castLE (by norm_num : 3 ≤ 7) i)

/-- The bilinear multiplication map `K³ ⊗ K³ → A` in the bases `bX, bY`,
encoded as a linear map on `3 × 3` matrices: `M ↦ ∑ M_{ij} bX(eᵢ) bY(eⱼ)`. -/
noncomputable def betaMat (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K) :
    Mat3 K →ₗ[K] V7 K where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • A.mul (bX (topVec (K := K) i)) (bY (topVec (K := K) j))
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The value of `betaMat` on a matrix unit. -/
lemma betaMat_single (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (u v : Fin 3) (a : K) :
    betaMat A bX bY (Matrix.single u v a) =
      a • A.mul (bX (topVec (K := K) u)) (bY (topVec (K := K) v)) := by
  change ∑ i : Fin 3, ∑ j : Fin 3,
      Matrix.single u v a i j • A.mul (bX (topVec (K := K) i)) (bY (topVec (K := K) j)) = _
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp only [Matrix.single_apply, and_self, ite_true]
    · intro j _ hj
      have hvj : v ≠ j := Ne.symm hj
      simp [Matrix.single_apply, hvj]
    · intro hv
      simp at hv
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    have hui : u ≠ i := Ne.symm hi
    simp [Matrix.single_apply, hui]
  · intro hu
    simp at hu

/-- `topLeft` of a matrix unit supported inside the top-left `3 × 3` block. -/
lemma topLeft_single_top (i j : Fin 7) (hi : i.val < 3) (hj : j.val < 3) :
    topLeft (K := K) (Matrix.single i j (1 : K)) =
      Matrix.single (⟨i.val, hi⟩ : Fin 3) (⟨j.val, hj⟩ : Fin 3) (1 : K) := by
  ext u v
  simp only [topLeft_apply, Matrix.single_apply]
  have hcu : (i = Fin.castLE (by norm_num : 3 ≤ 7) u) ↔
      (⟨i.val, hi⟩ : Fin 3) = u := by
    constructor
    · intro h
      apply Fin.ext
      simpa using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa using congrArg Fin.val h
  have hcv : (j = Fin.castLE (by norm_num : 3 ≤ 7) v) ↔
      (⟨j.val, hj⟩ : Fin 3) = v := by
    constructor
    · intro h
      apply Fin.ext
      simpa using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa using congrArg Fin.val h
  have hc : (i = Fin.castLE (by norm_num : 3 ≤ 7) u ∧
      j = Fin.castLE (by norm_num : 3 ≤ 7) v) ↔
      ((⟨i.val, hi⟩ : Fin 3) = u ∧ (⟨j.val, hj⟩ : Fin 3) = v) :=
    and_congr hcu hcv
  by_cases H : i = Fin.castLE (by norm_num : 3 ≤ 7) u ∧
      j = Fin.castLE (by norm_num : 3 ≤ 7) v
  · have HR := hc.mp H
    simp [H, HR]
  · have HR : ¬ ((⟨i.val, hi⟩ : Fin 3) = u ∧ (⟨j.val, hj⟩ : Fin 3) = v) :=
      fun hr => H (hc.mpr hr)
    simp [H, HR]

/-- A vector in the image of the last four basis vectors under `bX` is
annihilated on the left. -/
lemma mul_left_eq_zero_of_bottom (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A) {i : Fin 7}
    (hi : 3 ≤ i.val) (y : V7 K) :
    A.mul (bX (bvec i)) y = 0 :=
  mul_eq_zero_of_mem_AnnL (hX0 i hi) y

/-- A vector in the image of the last four basis vectors under `bY` is
annihilated on the right. -/
lemma mul_right_eq_zero_of_bottom (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hY0 : ∀ j : Fin 7, 3 ≤ j.val → bY (bvec j) ∈ AnnR A) {j : Fin 7}
    (hj : 3 ≤ j.val) (x : V7 K) :
    A.mul x (bY (bvec j)) = 0 :=
  mul_eq_zero_of_mem_AnnR (hY0 j hj) x

/-- Coordinate formula for the multiplication on a standard matrix unit. -/
lemma mulTensorMap_congr_single (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ j : Fin 7, 3 ≤ j.val → bY (bvec j) ∈ AnnR A)
    (i j : Fin 7) :
    mulTensorMap A (TensorProduct.congr bX bY
        ((matTensorEquiv (K := K)).symm (Matrix.single i j (1 : K)))) =
      betaMat A bX bY (topLeft (K := K) (Matrix.single i j (1 : K))) := by
  rw [matTensorEquiv_symm_single, one_smul, TensorProduct.congr_tmul,
    mulTensorMap_tmul]
  by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · rw [topLeft_single_top i j hi hj, betaMat_single]
      have hi' : bvec i = topVec (K := K) (⟨i.val, hi⟩ : Fin 3) := by
        simp [topVec, bvec]
      have hj' : bvec j = topVec (K := K) (⟨j.val, hj⟩ : Fin 3) := by
        simp [topVec, bvec]
      rw [hi', hj']
      simp only [one_smul]
    · have hn : ¬(i.val < 3 ∧ j.val < 3) := fun h => hj h.2
      rw [topLeft_single_of_border i j hn, map_zero]
      exact mul_right_eq_zero_of_bottom A bX bY hY0 (Nat.le_of_not_lt hj) _
  · have hn : ¬(i.val < 3 ∧ j.val < 3) := fun h => hi h.1
    rw [topLeft_single_of_border i j hn, map_zero]
    exact mul_left_eq_zero_of_bottom A bX bY hX0 (Nat.le_of_not_lt hi) _

/-- `TensorProduct.congr` cancels against its inverse. -/
lemma congr_cancel (e f : V7 K ≃ₗ[K] V7 K) (z : V7 K ⊗[K] V7 K) :
    TensorProduct.congr e f (TensorProduct.congr e.symm f.symm z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- Coordinate formula `μ_A(M) = β(topLeft M)` for all matrices `M`, after
changing the two tensor factors by `bX` and `bY`. -/
lemma mulTensorMap_congr_mat (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ j : Fin 7, 3 ≤ j.val → bY (bvec j) ∈ AnnR A)
    (M : ZpdPaper.Mat7 K) :
    mulTensorMap A (TensorProduct.congr bX bY
        ((matTensorEquiv (K := K)).symm M)) =
      betaMat A bX bY (topLeft (K := K) M) := by
  let L : ZpdPaper.Mat7 K →ₗ[K] V7 K :=
    (mulTensorMap A).comp ((TensorProduct.congr bX bY).toLinearMap.comp
      ((matTensorEquiv (K := K)).symm).toLinearMap)
  let R : ZpdPaper.Mat7 K →ₗ[K] V7 K :=
    (betaMat A bX bY).comp (topLeft (K := K))
  have hLR : L = R := by
    apply LinearMap.ext
    intro N
    calc L N = L (∑ i : Fin 7, ∑ j : Fin 7, N i j • Matrix.single i j (1 : K)) :=
          congrArg L (mat_eq_sum_single N)
      _ = ∑ i : Fin 7, ∑ j : Fin 7, N i j • L (Matrix.single i j (1 : K)) := by
          simp only [map_sum, map_smul]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, N i j • R (Matrix.single i j (1 : K)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [show L (Matrix.single i j (1 : K)) = R (Matrix.single i j (1 : K)) from
            mulTensorMap_congr_single A bX bY hX0 hY0 i j]
      _ = R (∑ i : Fin 7, ∑ j : Fin 7, N i j • Matrix.single i j (1 : K)) := by
          simp only [map_sum, map_smul]
      _ = R N := (congrArg R (mat_eq_sum_single N).symm)
  have hM := congrArg (fun f : ZpdPaper.Mat7 K →ₗ[K] V7 K => f M) hLR
  change mulTensorMap A (TensorProduct.congr bX bY
      ((matTensorEquiv (K := K)).symm M)) =
    betaMat A bX bY (topLeft (K := K) M)
  exact hM

/-- The mixed-basis coordinate linear equivalence on matrices:
standard coordinates of `A ⊗ A` to coordinates in the bases `bX, bY`. -/
noncomputable def mixedEquiv (bX bY : V7 K ≃ₗ[K] V7 K) :
    ZpdPaper.Mat7 K ≃ₗ[K] ZpdPaper.Mat7 K :=
  (matTensorEquiv (K := K)).symm.trans
    ((TensorProduct.congr bX.symm bY.symm).trans (matTensorEquiv (K := K)))

/-- Multiplication in the original coordinates equals `betaMat` applied to the
top-left block in mixed coordinates. -/
lemma mulMatrixMap_eq_betaMat_mixed (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ j : Fin 7, 3 ≤ j.val → bY (bvec j) ∈ AnnR A)
    (M : ZpdPaper.Mat7 K) :
    mulMatrixMap A M =
      betaMat A bX bY (topLeft (K := K) (mixedEquiv bX bY M)) := by
  change mulTensorMap A ((matTensorEquiv (K := K)).symm M) = _
  have hΦ : (matTensorEquiv (K := K)).symm (mixedEquiv bX bY M) =
      TensorProduct.congr bX.symm bY.symm ((matTensorEquiv (K := K)).symm M) := by
    simp [mixedEquiv]
  have hid := mulTensorMap_congr_mat A bX bY hX0 hY0 (mixedEquiv bX bY M)
  rw [← hid, hΦ, congr_cancel]

/-- Matrix rank is preserved by the mixed-basis equivalence. -/
lemma mixedEquiv_rank (bX bY : V7 K ≃ₗ[K] V7 K) (M : ZpdPaper.Mat7 K) :
    Matrix.rank (mixedEquiv bX bY M) = Matrix.rank M := by
  change Matrix.rank (matTensorEquiv (K := K)
    (TensorProduct.congr bX.symm bY.symm ((matTensorEquiv (K := K)).symm M))) =
      Matrix.rank M
  exact matTensorEquiv_congr2_rank bX.symm bY.symm M

/-- **Bridge theorem** (paper (4.2)–(4.3)): the intrinsic invariant `mAlg A`
equals `ZpdDim7Exact.mA (ker β)` for the 3×3 kernel `ker β` of multiplication
in the mixed bases `bX, bY`, when the last four basis vectors map into the
left and right annihilators respectively. -/
theorem mAlg_eq_mA_betaMat (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ j : Fin 7, 3 ≤ j.val → bY (bvec j) ∈ AnnR A) :
    mAlg A = ZpdDim7Exact.mA (LinearMap.ker (betaMat A bX bY)) := by
  let Φ := mixedEquiv bX bY
  have hμ : ∀ M : ZpdPaper.Mat7 K,
      mulMatrixMap A M = betaMat A bX bY (topLeft (K := K) (Φ M)) :=
    fun M => mulMatrixMap_eq_betaMat_mixed A bX bY hX0 hY0 M
  have hker : ∀ M : ZpdPaper.Mat7 K,
      M ∈ LinearMap.ker (mulMatrixMap A) ↔
        Φ M ∈ ZpdPaper.VK (LinearMap.ker (betaMat A bX bY)) := by
    intro M
    rw [LinearMap.mem_ker]
    change mulMatrixMap A M = 0 ↔
      topLeft (K := K) (Φ M) ∈ LinearMap.ker (betaMat A bX bY)
    rw [LinearMap.mem_ker, hμ M]
  apply le_antisymm
  · -- Map an avoiding flat of `A` to an avoiding flat in `V_𝒦`.
    apply mAlg_le_of_forall (A := A)
    intro v W ⟨hW, hv, hav⟩
    have hAvoid : ZpdDim7Exact.AvoidsV (LinearMap.ker (betaMat A bX bY))
        (Φ v) (W.map Φ.toLinearMap) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        exact (hker w₀).mp (hW hw₀)
      · exact (hker v).mp hv
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        have hz : Φ v + Φ w₀ = Φ (v + w₀) := (map_add Φ v w₀).symm
        show 3 ≤ Matrix.rank (Φ v + Φ w₀)
        rw [hz, mixedEquiv_rank]
        exact hav w₀ hw₀
    have hdim : Module.finrank K (W.map Φ.toLinearMap) = Module.finrank K W :=
      LinearEquiv.finrank_map_eq Φ W
    rw [← hdim]
    exact ZpdDim7Exact.le_mA hAvoid
  · -- Map an avoiding flat in `V_𝒦` back to an avoiding flat of `A`.
    apply ZpdDim7Exact.mA_le_of_forall (𝒦 := LinearMap.ker (betaMat A bX bY))
      (D := mAlg A)
    intro v W ⟨hW, hv, hav⟩
    let Ψ := Φ.symm
    have hker' : ∀ N : ZpdPaper.Mat7 K,
        N ∈ LinearMap.ker (mulMatrixMap A) ↔
          Φ N ∈ ZpdPaper.VK (LinearMap.ker (betaMat A bX bY)) := hker
    have hAvoid : AvoidsAlg A (Ψ v) (W.map Ψ.toLinearMap) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        rw [hker']
        change Φ (Ψ w₀) ∈ ZpdPaper.VK (LinearMap.ker (betaMat A bX bY))
        have hΦΨ : Φ (Ψ w₀) = w₀ := by simp [Φ, Ψ]
        rw [hΦΨ]
        exact hW hw₀
      · rw [hker']
        change Φ (Ψ v) ∈ ZpdPaper.VK (LinearMap.ker (betaMat A bX bY))
        have hΦΨ : Φ (Ψ v) = v := by simp [Φ, Ψ]
        rw [hΦΨ]
        exact hv
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        have hz : Ψ v + Ψ w₀ = Ψ (v + w₀) := (map_add Ψ v w₀).symm
        have hΦΨ : Φ (Ψ (v + w₀)) = v + w₀ := by simp [Φ, Ψ]
        have hrank : Matrix.rank (Ψ (v + w₀)) = Matrix.rank (v + w₀) := by
          have hmix := mixedEquiv_rank bX bY (Ψ (v + w₀))
          rw [hΦΨ] at hmix
          exact hmix.symm
        show 3 ≤ Matrix.rank (Ψ v + Ψ w₀)
        rw [hz, hrank]
        exact hav w₀ hw₀
    have hdim : Module.finrank K (W.map Ψ.toLinearMap) = Module.finrank K W :=
      LinearEquiv.finrank_map_eq Ψ W
    rw [← hdim]
    exact le_mAlg hAvoid

end ZpdDim7Bridge
