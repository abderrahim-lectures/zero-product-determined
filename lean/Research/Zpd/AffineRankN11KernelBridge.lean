import Research.Zpd.AffineRankN11NoS1

/-!
# Audit of the `N_11` structure constants and the kernel bridge

Two statement-level defects are audited here.

1. `n11CZ` in `AffineRankN11.lean` has the product `p₃ p₄ = p₅`
   (`(3,4,5) ↦ 1`) instead of `p₃² = p₅` (`(3,3,5) ↦ 1`).
   With the literal table of the paper (and of `n11CZ`), the multiplication
   is not associative, and its kernel block is *not* the `KOrig` of
   `AffineRankN11.lean`.  The corrected table `n11CZFixed` below is
   associative (checked over `ℤ`; the exact kernel computation is
   formalized) and its kernel block is exactly `KOrig`.
   We also record an explicit associativity failure of the literal table
   and an explicit matrix in the literal kernel but not in `KOrig`.

2. The normal-form bridge from the actual multiplication kernel to `VNF`
   was missing.  Right multiplication by `diag(Rᵀ, 1)` is a rank-preserving
   linear equivalence mapping `(ker μ_{N_11})` (for the corrected table,
   identified with `topLeft ∈ KOrig`) onto `VNF`.  We prove the resulting
   equality of `mValue`s, so `mF2N11` is literally the paper's
   `m_{F₂}(N_11)`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## Corrected structure constants -/

/-- The structure constants of `N_11` with the intended product `p₃² = p₅`.
All other entries agree with the paper table (except the corrected
`p₃ p₄ = 0`). -/
def n11CZFixed (i j k : Fin 7) : ℤ :=
  match (i.val, j.val, k.val) with
  | (0,0,2) => 1
  | (1,1,3) => 1
  | (1,3,4) => 1
  | (1,4,5) => 1
  | (3,1,4) => 1
  | (3,3,5) => 1
  | (4,1,5) => 1
  | (0,0,6) | (0,1,6) | (0,2,6) | (1,0,6) | (1,1,6)
  | (1,3,6) | (1,4,6) | (1,5,6) | (2,0,6) | (3,1,6)
  | (3,3,6) | (3,4,6) | (4,1,6) | (4,3,6) | (5,1,6) => -1
  | (_, _, _) => 0

/-- The corrected algebra `N_11` over an arbitrary field. -/
def n11StructFixed (K : Type*) [Field K] : StructAlgebra K 7 :=
  ⟨fun i j k => (n11CZFixed i j k : K)⟩

/-- Explicit associativity failure of the literal `n11CZ`: at
`(i,j,k,l) = (1,1,4,5)` the two sides differ (`1 ≠ 0` in `F₂`). -/
theorem n11Struct_not_associative_at :
    (∑ d : Fin 7, (n11CZ 1 1 d : F2) * (n11CZ d 4 5 : F2)) ≠
    (∑ d : Fin 7, (n11CZ 1 4 d : F2) * (n11CZ 1 d 5 : F2)) := by
  simp [n11CZ, Fin.sum_univ_castSucc, Fin.sum_univ_six]

/-- An explicit matrix in the literal kernel block of `n11Struct` but not in
`KOrig`: the two `1`s at `(1,4)` and `(3,4)`. -/
def badMatrix : Mat7 F2 :=
  fun i j => if (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) then 1 else 0

lemma badMatrix_mem_kernelStandard :
    badMatrix ∈ n11KernelStandard F2 := by
  rw [n11KernelStandard, StructAlgebra.mem_kerMuMat]
  intro k
  fin_cases k <;>
    simp [badMatrix, n11Struct, n11CZ, Fin.sum_univ_castSucc, Fin.sum_univ_six,
      f2_add_self]

lemma badMatrix_not_mem_KOrig :
    topLeftLinear F2 badMatrix ∉ KOrig F2 := by
  rw [mem_KOrig]
  intro h
  have h4 : topLeftLinear F2 badMatrix 1 4 = 1 := by
    simp [topLeftLinear, Matrix.submatrix, Fin.castLE, badMatrix]
  have h33 : topLeftLinear F2 badMatrix 3 3 = 0 := by
    simp [topLeftLinear, Matrix.submatrix, Fin.castLE, badMatrix]
  have h41 : topLeftLinear F2 badMatrix 4 1 = 0 := by
    simp [topLeftLinear, Matrix.submatrix, Fin.castLE, badMatrix]
  have := h.2.2.2.1
  rw [h4, h33, h41] at this
  norm_num at this

/-! ## Kernel equations for the corrected table -/

lemma n11CZFixed_last_right (i k : Fin 7) :
    n11CZFixed i (Fin.last 6) k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

lemma n11CZFixed_last_left (j k : Fin 7) :
    n11CZFixed (Fin.last 6) j k = 0 := by
  fin_cases j <;> fin_cases k <;> rfl

lemma n11CZFixed_six_right (i k : Fin 7) :
    n11CZFixed i (6 : Fin 7) k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

lemma n11CZFixed_six_left (j k : Fin 7) :
    n11CZFixed (6 : Fin 7) j k = 0 := by
  fin_cases j <;> fin_cases k <;> rfl

lemma topLeft_apply_eq_castSucc (M : Mat7 F2) (i j : Fin 6) :
    topLeftLinear F2 M i j = M (Fin.castSucc i) (Fin.castSucc j) := by
  change M (Fin.castLE sixLEseven i) (Fin.castLE sixLEseven j) =
    M (Fin.castSucc i) (Fin.castSucc j)
  have h1 : (Fin.castLE sixLEseven i : Fin 7) = Fin.castSucc i := Fin.ext rfl
  have h2 : (Fin.castLE sixLEseven j : Fin 7) = Fin.castSucc j := Fin.ext rfl
  rw [h1, h2]

lemma castSucc_ne_six (k : Fin 6) : (Fin.castSucc k : Fin 7) ≠ 6 := by
  intro h
  have hv := congrArg Fin.val h
  change k.val = 6 at hv
  exact (Nat.ne_of_lt k.isLt) hv

lemma sum7_7_eq_sum6_fixed (M : Mat7 F2) (k : Fin 7) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * (n11CZFixed i j k : F2)) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        topLeftLinear F2 M i j *
          (n11CZFixed (Fin.castSucc i) (Fin.castSucc j) k : F2) := by
  have hsplit7 : ∀ (g : Fin 7 → F2),
      (∑ i : Fin 7, g i) = (∑ i : Fin 6, g (Fin.castSucc i)) + g (Fin.last 6) :=
    fun g => Fin.sum_univ_castSucc g
  rw [hsplit7 (fun i : Fin 7 =>
    ∑ j : Fin 7, M i j * (n11CZFixed i j k : F2))]
  have hlast_i : (∑ j : Fin 7,
      M (Fin.last 6) j * (n11CZFixed (Fin.last 6) j k : F2)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [n11CZFixed_last_left, Int.cast_zero, mul_zero]
  rw [hlast_i, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsplit7 (fun j : Fin 7 =>
    M (Fin.castSucc i) j * (n11CZFixed (Fin.castSucc i) j k : F2))]
  have hlast_j : M (Fin.castSucc i) (Fin.last 6) *
      (n11CZFixed (Fin.castSucc i) (Fin.last 6) k : F2) = 0 := by
    rw [n11CZFixed_last_right, Int.cast_zero, mul_zero]
  rw [hlast_j, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [topLeft_apply_eq_castSucc]

lemma sum6_eval_fixed (A : Mat6 F2) (k : Fin 7) :
    (∑ i : Fin 6, ∑ j : Fin 6, A i j *
        (n11CZFixed (Fin.castSucc i) (Fin.castSucc j) k : F2)) =
      match k.val with
      | 0 => 0
      | 1 => 0
      | 2 => A 0 0
      | 3 => A 1 1
      | 4 => A 1 3 + A 3 1
      | 5 => A 1 4 + A 3 3 + A 4 1
      | _ => A 0 0 + A 0 1 + A 0 2 + A 1 0 + A 1 1 + A 1 3 + A 1 4 + A 1 5
             + A 2 0 + A 3 1 + A 3 3 + A 3 4 + A 4 1 + A 4 3 + A 5 1 := by
  have hneg : ((-1 : ℤ) : F2) = 1 := by
    have h := ZMod.neg_eq_self_mod_two (1 : F2)
    simpa using h
  fin_cases k <;>
    simp [Fin.sum_univ_six, n11CZFixed, hneg, Fin.val_castSucc]
  all_goals try ring

/-- For the corrected table, the standard multiplication kernel is exactly the
space of `7 × 7` matrices whose top-left `6 × 6` block lies in `KOrig`. -/
theorem mem_kernelFixed_iff (M : Mat7 F2) :
    M ∈ (n11StructFixed F2).kerMuMat ↔ topLeftLinear F2 M ∈ KOrig F2 := by
  set A := topLeftLinear F2 M
  rw [StructAlgebra.mem_kerMuMat, mem_KOrig]
  have hsum : ∀ k : Fin 7,
      (∑ i : Fin 7, ∑ j : Fin 7, M i j * (n11StructFixed F2).c i j k) =
        (∑ i : Fin 6, ∑ j : Fin 6, A i j *
          (n11CZFixed (Fin.castSucc i) (Fin.castSucc j) k : F2)) := by
    intro k
    simpa [n11StructFixed, A] using sum7_7_eq_sum6_fixed M k
  constructor
  · intro h
    have h2 : A 0 0 = 0 := by
      have hk := h 2
      rw [hsum 2, sum6_eval_fixed] at hk
      simpa using hk
    have h3 : A 1 1 = 0 := by
      have hk := h 3
      rw [hsum 3, sum6_eval_fixed] at hk
      simpa using hk
    have h4 : A 1 3 + A 3 1 = 0 := by
      have hk := h 4
      rw [hsum 4, sum6_eval_fixed] at hk
      simpa using hk
    have h5 : A 1 4 + A 3 3 + A 4 1 = 0 := by
      have hk := h 5
      rw [hsum 5, sum6_eval_fixed] at hk
      simpa using hk
    have h6 : A 0 0 + A 0 1 + A 0 2 + A 1 0 + A 1 1 + A 1 3 + A 1 4 + A 1 5
        + A 2 0 + A 3 1 + A 3 3 + A 3 4 + A 4 1 + A 4 3 + A 5 1 = 0 := by
      have hk := h 6
      rw [hsum 6, sum6_eval_fixed] at hk
      simpa using hk
    have hsplit : A 0 0 + A 0 1 + A 0 2 + A 1 0 + A 1 1 + A 1 3 + A 1 4 + A 1 5
        + A 2 0 + A 3 1 + A 3 3 + A 3 4 + A 4 1 + A 4 3 + A 5 1 =
        (A 0 1 + A 0 2 + A 1 0 + A 1 5 + A 2 0 + A 3 4 + A 4 3 + A 5 1)
          + A 0 0 + A 1 1 + (A 1 3 + A 3 1) + (A 1 4 + A 3 3 + A 4 1) := by
      abel
    rw [hsplit, h2, h3, h4, h5] at h6
    have h6' : A 0 1 + A 0 2 + A 1 0 + A 1 5 + A 2 0 + A 3 4 + A 4 3 + A 5 1 = 0 := by
      simpa using h6
    exact ⟨h2, h3, h4, h5, h6'⟩
  · intro h k
    rcases h with ⟨h2, h3, h4, h5, h6⟩
    have hsplit : A 0 0 + A 0 1 + A 0 2 + A 1 0 + A 1 1 + A 1 3 + A 1 4 + A 1 5
        + A 2 0 + A 3 1 + A 3 3 + A 3 4 + A 4 1 + A 4 3 + A 5 1 =
        (A 0 1 + A 0 2 + A 1 0 + A 1 5 + A 2 0 + A 3 4 + A 4 3 + A 5 1)
          + A 0 0 + A 1 1 + (A 1 3 + A 3 1) + (A 1 4 + A 3 3 + A 4 1) := by
      abel
    have hbig : A 0 0 + A 0 1 + A 0 2 + A 1 0 + A 1 1 + A 1 3 + A 1 4 + A 1 5
        + A 2 0 + A 3 1 + A 3 3 + A 3 4 + A 4 1 + A 4 3 + A 5 1 = 0 := by
      rw [hsplit, h6, h2, h3, h4, h5]
      simp only [zero_add, add_zero]
    rw [hsum k]
    fin_cases k
    · simp [sum6_eval_fixed]
    · simp [sum6_eval_fixed]
    · simpa [sum6_eval_fixed] using h2
    · simpa [sum6_eval_fixed] using h3
    · simpa [sum6_eval_fixed] using h4
    · simpa [sum6_eval_fixed] using h5
    · simpa [sum6_eval_fixed] using hbig

/-! ## Right multiplication by `diag(Rᵀ, 1)` -/

/-- The `7 × 7` block-diagonal matrix `diag(Rᵀ, 1)` over `F₂`. -/
def Dmat : Mat7 F2 :=
  fun i j =>
    (if hi : i.val < 6 then
      if hj : j.val < 6 then (Rmat F2)ᵀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0) +
    (if i = 6 ∧ j = 6 then 1 else 0)

/-- Its inverse `diag((R⁻¹)ᵀ, 1)`. -/
def Dinv : Mat7 F2 :=
  fun i j =>
    (if hi : i.val < 6 then
      if hj : j.val < 6 then (RinvK F2)ᵀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0) +
    (if i = 6 ∧ j = 6 then 1 else 0)

lemma Dmat_mul_Dinv : Dmat * Dinv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  fin_cases i <;> fin_cases j <;>
    simp [Dmat, Dinv, Rmat, RinvK, Rint, RinvInt, Fin.sum_univ_six, f2_add_self]
  all_goals try norm_num

lemma Dinv_mul_Dmat : Dinv * Dmat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  fin_cases i <;> fin_cases j <;>
    simp [Dmat, Dinv, Rmat, RinvK, Rint, RinvInt, Fin.sum_univ_six, f2_add_self]
  all_goals try norm_num

/-- Right multiplication by `diag(Rᵀ, 1)` as a linear equivalence of `M₇(F₂)`. -/
def mulD : Mat7 F2 ≃ₗ[F2] Mat7 F2 where
  toFun M := M * Dmat
  map_add' M N := by rw [Matrix.add_mul]
  map_smul' a M := by simp [Matrix.smul_mul]
  invFun M := M * Dinv
  left_inv M := by
    calc M * Dmat * Dinv = M * (Dmat * Dinv) := by rw [Matrix.mul_assoc]
      _ = M := by rw [Dmat_mul_Dinv, Matrix.mul_one]
  right_inv M := by
    calc M * Dinv * Dmat = M * (Dinv * Dmat) := by rw [Matrix.mul_assoc]
      _ = M := by rw [Dinv_mul_Dmat, Matrix.mul_one]

lemma Dmat_castSucc_castSucc (k j : Fin 6) :
    Dmat (Fin.castSucc k) (Fin.castSucc j) = (Rmat F2)ᵀ k j := by
  simp [Dmat, castSucc_ne_six]

lemma Dmat_last_castSucc (j : Fin 6) :
    Dmat (Fin.last 6) (Fin.castSucc j) = 0 := by
  have h := castSucc_ne_six j
  simp [Dmat, h]

lemma topLeft_mul_Dmat (M : Mat7 F2) :
    topLeftLinear F2 (M * Dmat) = topLeftLinear F2 M * (Rmat F2)ᵀ := by
  ext i j
  calc topLeftLinear F2 (M * Dmat) i j
      = ∑ k : Fin 7, M (Fin.castSucc i) k * Dmat k (Fin.castSucc j) := by
          rw [topLeft_apply_eq_castSucc, Matrix.mul_apply]
    _ = (∑ k : Fin 6,
          M (Fin.castSucc i) (Fin.castSucc k) *
            Dmat (Fin.castSucc k) (Fin.castSucc j)) +
        M (Fin.castSucc i) (Fin.last 6) * Dmat (Fin.last 6) (Fin.castSucc j) := by
          rw [Fin.sum_univ_castSucc]
    _ = ∑ k : Fin 6, M (Fin.castSucc i) (Fin.castSucc k) * (Rmat F2)ᵀ k j := by
          rw [Dmat_last_castSucc, mul_zero, add_zero]
          apply Finset.sum_congr rfl
          intro k _
          rw [Dmat_castSucc_castSucc]
    _ = (topLeftLinear F2 M * (Rmat F2)ᵀ) i j := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          rw [topLeft_apply_eq_castSucc]

lemma mul_RT_RinvT_eq (A : Mat6 F2) :
    (A * (Rmat F2)ᵀ) * (RinvK F2)ᵀ = A := by
  calc (A * (Rmat F2)ᵀ) * (RinvK F2)ᵀ
      = A * ((Rmat F2)ᵀ * (RinvK F2)ᵀ) := by rw [Matrix.mul_assoc]
    _ = A * ((RinvK F2 * Rmat F2)ᵀ) := by rw [Matrix.transpose_mul]
    _ = A := by rw [Rinv_mul_Rmat, Matrix.transpose_one, Matrix.mul_one]

/-- `mulD` maps the corrected multiplication kernel onto `VNF`. -/
theorem mem_kernelFixed_iff_mem_VNF (M : Mat7 F2) :
    M ∈ (n11StructFixed F2).kerMuMat ↔ mulD M ∈ VNF F2 := by
  rw [mem_kernelFixed_iff]
  rw [mem_VNF]
  change topLeftLinear F2 M ∈ KOrig F2 ↔
    topLeftLinear F2 (mulD M) ∈ KNf F2
  change topLeftLinear F2 M ∈ KOrig F2 ↔
    topLeftLinear F2 (M * Dmat) ∈ KNf F2
  rw [topLeft_mul_Dmat]
  constructor
  · exact mem_KNf_of_mem_KOrig_mul_RT
  · intro h
    have h' := mem_KOrig_of_mem_KNf h
    rwa [mul_RT_RinvT_eq] at h'

lemma Dmat_det_ne_zero : Dmat.det ≠ 0 := by
  intro h0
  have hmul := congrArg Matrix.det Dmat_mul_Dinv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hmul
  exact zero_ne_one hmul

lemma rank_mulD (M : Mat7 F2) : (mulD M).rank = M.rank := by
  change (M * Dmat).rank = M.rank
  exact Matrix.rank_mul_eq_left_of_det_ne_zero Dmat M Dmat_det_ne_zero

/-! ## Invariance of `mValue` under a rank-preserving linear equivalence -/

lemma mValue_le_of_rankPreservingEquiv
    (e : Mat7 F2 ≃ₗ[F2] Mat7 F2)
    (hr : ∀ M : Mat7 F2, (e M).rank = M.rank)
    (V W : Submodule F2 (Mat7 F2))
    (hVW : ∀ M : Mat7 F2, M ∈ V ↔ e M ∈ W) :
    mValue V ≤ mValue W := by
  unfold mValue
  let s : Set ℕ := {d : ℕ | ∃ S : AffineSubspace F2 (Mat7 F2),
    (↑S : Set (Mat7 F2)) ⊆ ↑V ∧
      (↑S : Set (Mat7 F2)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank F2 S.direction = d}
  let t : Set ℕ := {d : ℕ | ∃ S : AffineSubspace F2 (Mat7 F2),
    (↑S : Set (Mat7 F2)) ⊆ ↑W ∧
      (↑S : Set (Mat7 F2)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank F2 S.direction = d}
  change sSup s ≤ sSup t
  let f : Mat7 F2 →ᵃ[F2] Mat7 F2 :=
    (e : Mat7 F2 →ₗ[F2] Mat7 F2).toAffineMap
  have hf_apply : ∀ M : Mat7 F2, f M = e M := by
    intro M
    rfl
  have hf_lin : f.linear = (e : Mat7 F2 →ₗ[F2] Mat7 F2) :=
    LinearMap.toAffineMap_linear _
  have hmap : ∀ d ∈ s, d ∈ t := by
    rintro d ⟨S, hSV, hSne, hSavo, hSdir⟩
    refine ⟨S.map f, ?_, ?_, ?_, ?_⟩
    · intro y hy
      change y ∈ f '' (S : Set (Mat7 F2)) at hy
      rcases hy with ⟨x, hx, rfl⟩
      change f x ∈ W
      rw [hf_apply]
      exact (hVW x).mp (hSV hx)
    · rcases hSne with ⟨x, hx⟩
      exact ⟨f x, Set.mem_image_of_mem f hx⟩
    · intro y hy
      change y ∈ f '' (S : Set (Mat7 F2)) at hy
      rcases hy with ⟨x, hx, rfl⟩
      change 3 ≤ (f x).rank
      rw [hf_apply, hr x]
      exact hSavo x hx
    · rw [AffineSubspace.map_direction, hf_lin]
      rw [LinearEquiv.finrank_map_eq e S.direction, hSdir]
  by_cases hne : s.Nonempty
  · have htne : t.Nonempty := by
      rcases hne with ⟨d, hd⟩
      exact ⟨d, hmap d hd⟩
    have hbdd : BddAbove t := by
      refine ⟨49, ?_⟩
      rintro d ⟨S, hSW, hSne, hSavo, hSdir⟩
      rw [← hSdir]
      have hdirle : S.direction ≤ W := direction_le_of_subset hSW hSne
      calc Module.finrank F2 S.direction
          ≤ Module.finrank F2 W := Submodule.finrank_mono hdirle
        _ ≤ Module.finrank F2 (Mat7 F2) := by
            have htop := Submodule.finrank_mono
              (show W ≤ (⊤ : Submodule F2 (Mat7 F2)) from le_top)
            simpa using htop
        _ = 49 := finrank_mat7
    exact csSup_le_csSup hbdd hne hmap
  · have hs0 : sSup s = 0 := by
      have hEmpty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hEmpty]
      exact sSup_empty
    rw [hs0]
    exact Nat.zero_le _

/-- The paper's `m_{F₂}(N_11)` (computed from the genuine multiplication
kernel of the corrected `N_11`) equals the normal-form quantity `mF2N11`. -/
theorem mValue_kernelFixed_eq_mF2N11 :
    mValue ((n11StructFixed F2).kerMuMat) = mF2N11 := by
  have h1 : mValue ((n11StructFixed F2).kerMuMat) ≤ mValue (VNF F2) := by
    apply mValue_le_of_rankPreservingEquiv mulD rank_mulD
      ((n11StructFixed F2).kerMuMat) (VNF F2)
    intro M
    exact mem_kernelFixed_iff_mem_VNF M
  have h2 : mValue (VNF F2) ≤ mValue ((n11StructFixed F2).kerMuMat) := by
    apply mValue_le_of_rankPreservingEquiv mulD.symm
    · intro M
      have h := rank_mulD (mulD.symm M)
      simpa using h.symm
    · intro M
      have h := mem_kernelFixed_iff_mem_VNF (mulD.symm M)
      have hsymm : mulD (mulD.symm M) = M := mulD.apply_symm_apply M
      rw [hsymm] at h
      exact h.symm
  exact le_antisymm h1 h2

end

end N11
end ZpdAffineRank
