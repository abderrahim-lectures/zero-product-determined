import Research.Zpd.AffineRankMonomialCompressionF2

/-!
# The `s = 2` stratum exclusion over `F₂`

This module proves `prop:monomial-s2` of
`papers/zpd-affine-rank-monomial.tex` in the actual `Vmon F2`/`borderU F2`
model, using the spanning certificate of `S2Cert` and the compression lemma of
`CompressionF2`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank.MonomialS2

open ZpdAffineRank.Monomial

lemma fin7_sub5_lt2 {j : Fin 7} (h : 5 ≤ j.val) : j.val - 5 < 2 :=
  (Nat.sub_lt_iff_lt_add' h).mpr (by simpa only [show (5 : Nat) + 2 = 7 from rfl] using j.isLt)

lemma fin7_ge5 {j : Fin 7} (h : ¬ j.val < 5) : 5 ≤ j.val :=
  Nat.le_of_not_gt h

lemma fin7_not_ge5 {j : Fin 7} (h : j.val < 5) : ¬ 5 ≤ j.val :=
  not_le.mpr h

/-! ## Linear maps between `KSpace`, `borderU`, and `Vmon` -/

/-- Embedding of `K_S` into `V_K = Vmon F2` with zero border. -/
noncomputable def kspaceInVmon : KSpace F2 →ₗ[F2] Vmon F2 :=
  LinearMap.codRestrict (Vmon F2)
    ((emb5Linear F2).comp (KSpace F2).subtype)
    (fun C => by
      change emb5 F2 C.1 ∈ Vmon F2
      rw [emb5_mem_Vmon_iff]
      exact C.2)

/-- Embedding of the border space `U` into `V_K`. -/
noncomputable def borderInVmon : borderU F2 →ₗ[F2] Vmon F2 :=
  Submodule.inclusion borderU_le_Vmon

@[simp] lemma kspaceInVmon_apply_val (C : KSpace F2) :
    (kspaceInVmon C).1 = emb5 F2 C.1 := rfl

@[simp] lemma borderInVmon_apply_val (B : borderU F2) :
    (borderInVmon B).1 = B.1 := rfl

/-- The `7 × 7` matrix with a prescribed `5 × 2` top-right block and zero
elsewhere. -/
def topRightMat (M : Mat52 F2) : Mat7 F2 :=
  fun i j =>
    if h : i.val < 5 ∧ 5 ≤ j.val then
      M ⟨i.val, h.1⟩ ⟨j.val - 5, fin7_sub5_lt2 h.2⟩
    else 0

lemma topRightMat_mem_borderU (M : Mat52 F2) : topRightMat M ∈ borderU F2 := by
  rw [mem_borderU]
  intro i j
  unfold topRightMat
  have hnot : ¬ ((fin5to7 i).val < 5 ∧ 5 ≤ (fin5to7 j).val) := by
    intro h
    have hj : (fin5to7 j).val < 5 := by
      simpa only [fin5to7_val] using j.isLt
    exact fin7_not_ge5 hj h.2
  rw [dif_neg hnot]

/-- Linear map `M_{5×2} → U` placing `M` in the top-right border block. -/
noncomputable def topRightBorderLin : Mat52 F2 →ₗ[F2] borderU F2 where
  toFun M := ⟨topRightMat M, topRightMat_mem_borderU M⟩
  map_add' M N := by
    apply Subtype.ext
    funext i j
    change topRightMat (M + N) i j = topRightMat M i j + topRightMat N i j
    unfold topRightMat
    by_cases h : i.val < 5 ∧ 5 ≤ j.val
    · rw [dif_pos h, dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' a M := by
    apply Subtype.ext
    funext i j
    change topRightMat (a • M) i j = a • topRightMat M i j
    unfold topRightMat
    by_cases h : i.val < 5 ∧ 5 ≤ j.val
    · rw [dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, smul_zero]

@[simp] lemma topRightBorderLin_apply (M : Mat52 F2) :
    (topRightBorderLin M).1 = topRightMat M := rfl

lemma topRightMat_eval (M : Mat52 F2) (i : Fin 5) (j : Fin 2) :
    topRightMat M (fin5to7 i) (fin2to7 j) = M i j := by
  unfold topRightMat
  have h : (fin5to7 i).val < 5 ∧ 5 ≤ (fin2to7 j).val := by
    simp only [fin5to7_val, fin2to7_val]
    exact ⟨i.isLt, Nat.le_add_left 5 j.val⟩
  rw [dif_pos h]
  have hi : (⟨(fin5to7 i).val, h.1⟩ : Fin 5) = i := Fin.ext rfl
  have hj : (⟨(fin2to7 j).val - 5, fin7_sub5_lt2 (by simp only [fin2to7_val]; exact Nat.le_add_left 5 j.val)⟩ : Fin 2) = j := by
    apply Fin.ext
    simp only [fin2to7_val]
    exact Nat.add_sub_cancel j.val 5
  rw [hi, hj]

/-! ## Representing functionals on `M_{5×2}` as matrices -/

/-- The matrix representing a linear functional `α` on `M_{5×2}(F₂)` in the
matrix-unit basis. -/
def dualMat (α : Mat52 F2 →ₗ[F2] F2) : Mat52 F2 :=
  fun i j => α (Matrix.single i j (1 : F2))

lemma dualMat_eval (α : Mat52 F2 →ₗ[F2] F2) (M : Mat52 F2) :
    α M = ∑ i : Fin 5, ∑ j : Fin 2, M i j * dualMat α i j := by
  have hM : M = ∑ i : Fin 5, ∑ j : Fin 2,
      M i j • Matrix.single i j (1 : F2) := by
    funext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ite_true, mul_one]
      · intro j' _ hjj
        rw [if_neg (fun h => hjj h.2), mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hii
      apply Finset.sum_eq_zero
      intro j' _
      rw [if_neg (fun h => hii h.1), mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  calc
    α M = α (∑ i : Fin 5, ∑ j : Fin 2,
        M i j • Matrix.single i j (1 : F2)) := congrArg α hM
    _ = ∑ i : Fin 5, ∑ j : Fin 2,
        α (M i j • Matrix.single i j (1 : F2)) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_sum]
    _ = ∑ i : Fin 5, ∑ j : Fin 2, M i j * dualMat α i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, smul_eq_mul]
          rfl

lemma dualMat_eval_mul_transpose (α : Mat52 F2 →ₗ[F2] F2)
    (U : Mat52 F2) (Y : Mat2 F2) :
    α (U * Yᵀ) =
      ∑ j : Fin 2, ∑ k : Fin 2,
        Y j k * (∑ i : Fin 5, U i k * dualMat α i j) := by
  rw [dualMat_eval]
  calc
    (∑ i : Fin 5, ∑ j : Fin 2, (U * Yᵀ) i j * dualMat α i j)
        = ∑ i : Fin 5, ∑ j : Fin 2,
            (∑ k : Fin 2, U i k * Y j k) * dualMat α i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [Matrix.mul_apply]
          congr 1
    _ = ∑ i : Fin 5, ∑ j : Fin 2, ∑ k : Fin 2,
            (U i k * Y j k) * dualMat α i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
    _ = ∑ i : Fin 5, ∑ j : Fin 2, ∑ k : Fin 2,
            Y j k * (U i k * dualMat α i j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∑ j : Fin 2, ∑ k : Fin 2, ∑ i : Fin 5,
            Y j k * (U i k * dualMat α i j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
    _ = ∑ j : Fin 2, ∑ k : Fin 2,
            Y j k * (∑ i : Fin 5, U i k * dualMat α i j) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]

lemma sum2_single_mul (j k : Fin 2) (S : Fin 2 → Fin 2 → F2) :
    (∑ j' : Fin 2, ∑ k' : Fin 2,
      (Matrix.single j k (1 : F2) : Mat2 F2) j' k' * S j' k') = S j k := by
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩, one_mul]
    · intro k' _ hk'
      rw [Matrix.single_apply, if_neg (fun h => hk' h.2.symm), zero_mul]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  · intro j' _ hj'
    apply Finset.sum_eq_zero
    intro k' _
    rw [Matrix.single_apply, if_neg (fun h => hj' h.1.symm), zero_mul]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

lemma forall_mul_transpose_eval_zero_iff (α : Mat52 F2 →ₗ[F2] F2)
    (U : Mat52 F2) :
    (∀ Y : Mat2 F2, α (U * Yᵀ) = 0) ↔
      ∀ k : Fin 2, ∀ j : Fin 2,
        ∑ i : Fin 5, U i k * dualMat α i j = 0 := by
  constructor
  · intro h k j
    let Y : Mat2 F2 := Matrix.single j k (1 : F2)
    have hY := h Y
    rw [dualMat_eval_mul_transpose] at hY
    have hsingle := sum2_single_mul j k
      (fun j' k' : Fin 2 => ∑ i : Fin 5, U i k' * dualMat α i j')
    rw [hsingle] at hY
    exact hY
  · intro h Y
    rw [dualMat_eval_mul_transpose]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [h k j, mul_zero]

/-! ## Rank-factorization of rank-two elements of `KSpace F2` -/

lemma finrank_colPlane_eq_rank (C : KSpace F2) :
    Module.finrank F2 (colPlane C) = C.1.rank := by
  have hcolvec : (fun j : Fin 5 => fun i : Fin 5 => C.1 i j) = C.1.col := by
    funext j i
    simp only [Matrix.col, Matrix.transpose_apply]
  unfold colPlane
  rw [hcolvec, Matrix.finrank_span_range_col]

lemma factor_rank_two (C : KSpace F2) (hrank : C.1.rank = 2) :
    ∃ U V : Mat52 F2,
      C.1 = U * Vᵀ ∧
      Submodule.span F2 (Set.range U.col) = colPlane C := by
  let L := colPlane C
  have hLfin : Module.finrank F2 L = 2 := by
    rw [finrank_colPlane_eq_rank, hrank]
  let eL : L ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq L (Fin 2 → F2) (by
      rw [hLfin, Module.finrank_fin_fun])
  let l0 : L := eL.symm (Pi.single 0 (1 : F2))
  let l1 : L := eL.symm (Pi.single 1 (1 : F2))
  let U : Mat52 F2 := fun i k =>
    if k.val = 0 then (l0 : V5) i else (l1 : V5) i
  let V : Mat52 F2 := fun j k =>
    (eL ⟨C.1.col j, by
      change (fun i : Fin 5 => C.1 i j) ∈ colPlane C
      exact Submodule.subset_span (Set.mem_range_self j)⟩) k
  refine ⟨U, V, ?_, ?_⟩
  · funext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hmem : (fun r : Fin 5 => C.1 r j) ∈ colPlane C :=
      Submodule.subset_span (Set.mem_range_self j)
    let v : Fin 2 → F2 := eL ⟨C.1.col j, hmem⟩
    have hsymm : (eL.symm v : L) = ⟨C.1.col j, hmem⟩ :=
      eL.symm_apply_apply ⟨C.1.col j, hmem⟩
    have hdecomp := linearEquiv_symm_fin2 eL v
    have hfun := congrArg Subtype.val hdecomp
    have hi := congrFun hfun i
    rw [show (eL.symm v : L).val = C.1.col j from congrArg Subtype.val hsymm] at hi
    change C.1 i j = (v 0 • (l0 : V5) + v 1 • (l1 : V5)) i at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    change C.1 i j = (l0 : V5) i * v 0 + (l1 : V5) i * v 1
    rw [hi]
    ring
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨k, rfl⟩
      fin_cases k
      · exact l0.2
      · exact l1.2
    · intro z hz
      have hdecomp := linearEquiv_symm_fin2 eL (eL ⟨z, hz⟩)
      have hval := congrArg Subtype.val hdecomp
      have hzval : z = (eL ⟨z, hz⟩) 0 • (l0 : V5) +
          (eL ⟨z, hz⟩) 1 • (l1 : V5) := by
        have h2 := congrArg Subtype.val (eL.symm_apply_apply ⟨z, hz⟩)
        rw [hval] at h2
        simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2.symm
      rw [hzval]
      apply (Submodule.span F2 (Set.range U.col)).add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨0, ?_⟩
        ext i
        change U i 0 = (l0 : V5) i
        simp only [U, Fin.val_zero, ite_true]
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨1, ?_⟩
        ext i
        change U i 1 = (l1 : V5) i
        simp only [U, Fin.val_one, Nat.one_ne_zero, ite_false]

/-! ## Rank-at-most-two completions -/

/-- The linear map `Y ↦ U Yᵀ` used in the `X = 0` completion family. -/
noncomputable def rightMulTransposeLin (U : Mat52 F2) :
    Mat2 F2 →ₗ[F2] Mat52 F2 where
  toFun Y := U * Yᵀ
  map_add' Y1 Y2 := by
    rw [Matrix.transpose_add, Matrix.mul_add]
  map_smul' a Y := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply]

/-- The `7 × 7` matrix obtained from `C` by adding a top-right border block. -/
def topRightCompletion (C : Mat5 F2) (M : Mat52 F2) : Mat7 F2 :=
  emb5 F2 C + topRightMat M

lemma topRightCompletion_rank_le_two (U V : Mat52 F2) (Y : Mat2 F2) :
    (topRightCompletion (U * Vᵀ) (U * Yᵀ)).rank ≤ 2 := by
  let P : Matrix (Fin 7) (Fin 2) F2 := fun i k =>
    if h : i.val < 5 then U ⟨i.val, h⟩ k else 0
  let Q : Matrix (Fin 2) (Fin 7) F2 := fun k j =>
    if h : j.val < 5 then V ⟨j.val, h⟩ k
    else Y ⟨j.val - 5, fin7_sub5_lt2 (fin7_ge5 h)⟩ k
  have hZ : topRightCompletion (U * Vᵀ) (U * Yᵀ) = P * Q := by
    funext i j
    rw [Matrix.mul_apply]
    unfold topRightCompletion
    rw [Matrix.add_apply]
    by_cases hi : i.val < 5
    · by_cases hj : j.val < 5
      · have hP : ∀ k : Fin 2, P i k = U ⟨i.val, hi⟩ k := by
          intro k; simp only [P, dif_pos hi]
        have hQ : ∀ k : Fin 2, Q k j = V ⟨j.val, hj⟩ k := by
          intro k; simp only [Q, dif_pos hj]
        have hemb : i.val < 5 ∧ j.val < 5 := ⟨hi, hj⟩
        have hnot : ¬ (i.val < 5 ∧ 5 ≤ j.val) := fun h => fin7_not_ge5 hj h.2
        rw [emb5, topRightMat, dif_pos hemb, dif_neg hnot, add_zero]
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.transpose_apply, hP k, hQ k]
      · have hjge : 5 ≤ j.val := fin7_ge5 hj
        have hP : ∀ k : Fin 2, P i k = U ⟨i.val, hi⟩ k := by
          intro k; simp only [P, dif_pos hi]
        have hQ : ∀ k : Fin 2, Q k j =
            Y ⟨j.val - 5, fin7_sub5_lt2 (fin7_ge5 hj)⟩ k := by
          intro k; simp only [Q, dif_neg hj]
        have hemb : ¬ (i.val < 5 ∧ j.val < 5) := fun h => hj h.2
        have htr : i.val < 5 ∧ 5 ≤ j.val := ⟨hi, hjge⟩
        rw [emb5, topRightMat, dif_neg hemb, dif_pos htr, zero_add]
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.transpose_apply, hP k, hQ k]
    · have hP0 : ∀ k : Fin 2, P i k = 0 := by
        intro k; simp only [P, dif_neg hi]
      have hemb : ¬ (i.val < 5 ∧ j.val < 5) := fun h => hi h.1
      have htr : ¬ (i.val < 5 ∧ 5 ≤ j.val) := fun h => hi h.1
      rw [emb5, topRightMat, dif_neg hemb, dif_neg htr, add_zero]
      rw [Finset.sum_eq_zero]
      intro k _
      rw [hP0 k, zero_mul]
  rw [hZ]
  exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_width P)

/-! ## Top-right block functionals and injectivity from rank two -/

/-- Coordinate projection `F₂^2 → F₂`. -/
def coordLin (k : Fin 2) : (Fin 2 → F2) →ₗ[F2] F2 where
  toFun v := v k
  map_add' v w := rfl
  map_smul' a v := rfl

/-- The `k`-th component of `η` on the top-right border block. -/
noncomputable def topRightFunctional (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (k : Fin 2) : Mat52 F2 →ₗ[F2] F2 :=
  (coordLin k).comp (η.comp topRightBorderLin)

/-- The subspace of `M_{5×2}(F₂)` representing the top-right block components of
`η`. -/
noncomputable def topRightDual (η : borderU F2 →ₗ[F2] (Fin 2 → F2)) :
    Submodule F2 (Mat52 F2) :=
  Submodule.span F2
    {dualMat (topRightFunctional η 0), dualMat (topRightFunctional η 1)}

lemma coordLin_comp_topRight_apply (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (k : Fin 2) (M : Mat52 F2) :
    topRightFunctional η k M = (η (topRightBorderLin M)) k := rfl

lemma linearMap_fin2_apply (f : (Fin 2 → F2) →ₗ[F2] F2) (v : Fin 2 → F2) :
    f v = v 0 * f (Pi.single 0 (1 : F2)) + v 1 * f (Pi.single 1 (1 : F2)) := by
  have hv : v = ∑ k : Fin 2, v k • Pi.single k (1 : F2) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one]
    · intro k _ hkj
      rw [if_neg (Ne.symm hkj), mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  calc
    f v = f (∑ k : Fin 2, v k • Pi.single k (1 : F2)) := congrArg f hv
    _ = ∑ k : Fin 2, v k • f (Pi.single k (1 : F2)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
    _ = v 0 * f (Pi.single 0 (1 : F2)) +
        v 1 * f (Pi.single 1 (1 : F2)) := by
      rw [Fin.sum_univ_two]
      rfl

lemma dualMat_eq_zero_iff (α : Mat52 F2 →ₗ[F2] F2) :
    dualMat α = 0 ↔ α = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro M
    rw [dualMat_eval]
    simp only [h, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      LinearMap.zero_apply]
  · intro h
    funext i j
    simp only [dualMat, h, LinearMap.zero_apply, Matrix.zero_apply]

lemma dualMat_add (α β : Mat52 F2 →ₗ[F2] F2) :
    dualMat (α + β) = dualMat α + dualMat β := by
  funext i j
  simp only [dualMat, LinearMap.add_apply, Matrix.add_apply]

lemma dualMat_smul (a : F2) (α : Mat52 F2 →ₗ[F2] F2) :
    dualMat (a • α) = a • dualMat α := by
  funext i j
  simp only [dualMat, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]

lemma dualMat_comp_topRight_formula (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (f : (Fin 2 → F2) →ₗ[F2] F2) :
    dualMat (f.comp (η.comp topRightBorderLin)) =
      f (Pi.single 0 (1 : F2)) • dualMat (topRightFunctional η 0) +
      f (Pi.single 1 (1 : F2)) • dualMat (topRightFunctional η 1) := by
  funext i j
  simp only [dualMat, topRightFunctional, coordLin, LinearMap.comp_apply]
  have hv := linearMap_fin2_apply f (η (topRightBorderLin (Matrix.single i j 1)))
  rw [hv]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change η (topRightBorderLin (Matrix.single i j 1)) 0 * f (Pi.single 0 (1 : F2)) +
      η (topRightBorderLin (Matrix.single i j 1)) 1 * f (Pi.single 1 (1 : F2)) =
    f (Pi.single 0 (1 : F2)) *
        (η (topRightBorderLin (Matrix.single i j 1)) 0) +
      f (Pi.single 1 (1 : F2)) *
        (η (topRightBorderLin (Matrix.single i j 1)) 1)
  rw [mul_comm (η (topRightBorderLin (Matrix.single i j 1)) 0),
    mul_comm (η (topRightBorderLin (Matrix.single i j 1)) 1)]

lemma pair_independent_of_finrank_span_two {M : Type*} [AddCommGroup M]
    [Module F2 M] {w0 w1 : M}
    (h : Module.finrank F2 (Submodule.span F2 ({w0, w1} : Set M)) = 2) :
    ∀ (c0 c1 : F2), c0 • w0 + c1 • w1 = 0 → c0 = 0 ∧ c1 = 0 := by
  let f : Fin 2 → M := fun i => if i.val = 0 then w0 else w1
  have hrange : Set.range f = ({w0, w1} : Set M) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · simp only [f, Fin.val_zero, if_true]; exact Set.mem_insert _ _
      · simp only [f, Fin.val_one, Nat.one_ne_zero, if_false]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        simp only [f, Fin.val_zero, if_true]; exact hz.symm
      · rw [Set.mem_singleton_iff] at hz
        subst z
        refine ⟨1, ?_⟩
        simp only [f, Fin.val_one, Nat.one_ne_zero, if_false]
  have hcard : Fintype.card (Fin 2) =
      Module.finrank F2 (Submodule.span F2 (Set.range f)) := by
    rw [hrange, h]
    simp only [Fintype.card_fin]
  have hli : LinearIndependent F2 f :=
    (linearIndependent_iff_card_eq_finrank_span).mpr hcard
  intro c0 c1 hcomb
  let c : Fin 2 → F2 := fun i => if i.val = 0 then c0 else c1
  have hsum : ∑ i : Fin 2, c i • f i = 0 := by
    rw [Fin.sum_univ_two]
    simpa only [c, f, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      if_true, if_false] using hcomb
  have hzero := (Fintype.linearIndependent_iff.mp hli) c hsum
  constructor
  · exact hzero 0
  · exact hzero 1

lemma topRightDual_comp_nonzero (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (hη : Module.finrank F2 (topRightDual η) = 2)
    (f : (Fin 2 → F2) →ₗ[F2] F2) (hf : f ≠ 0) :
    f.comp (η.comp topRightBorderLin) ≠ 0 := by
  intro hzero
  have hd := dualMat_comp_topRight_formula η f
  rw [hzero] at hd
  have hdual0 : dualMat (0 : Mat52 F2 →ₗ[F2] F2) = 0 :=
    (dualMat_eq_zero_iff 0).mpr rfl
  rw [hdual0] at hd
  have hc := pair_independent_of_finrank_span_two
    (w0 := dualMat (topRightFunctional η 0))
    (w1 := dualMat (topRightFunctional η 1)) hη
    (f (Pi.single 0 (1 : F2))) (f (Pi.single 1 (1 : F2))) hd.symm
  apply hf
  apply LinearMap.ext
  intro v
  rw [linearMap_fin2_apply]
  rw [hc.1, hc.2]
  simp only [mul_zero, add_zero, LinearMap.zero_apply]

lemma colPlane_mem_BVec_of_topRight_not_surj
    (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (hη : Module.finrank F2 (topRightDual η) = 2)
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ)
    (hspanU : Submodule.span F2 (Set.range U.col) = colPlane C)
    (VA : Submodule F2 V5)
    (hcomp : BMat (topRightDual η) ⊆ BVec VA)
    (hnot : ¬ Function.Surjective
      (η.comp (topRightBorderLin.comp (rightMulTransposeLin U)))) :
    colPlane C ∈ BVec VA := by
  let T : Mat2 F2 →ₗ[F2] (Fin 2 → F2) :=
    η.comp (topRightBorderLin.comp (rightMulTransposeLin U))
  have hTlt : LinearMap.range T < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hnot
    rw [LinearMap.range_eq_top] at htop
    exact htop
  obtain ⟨f, hfne, hfmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (p := LinearMap.range T) hTlt
      (inferInstance : Module.Projective F2
        ((Fin 2 → F2) ⧸ LinearMap.range T))
  let α : Mat52 F2 →ₗ[F2] F2 := f.comp (η.comp topRightBorderLin)
  have hαne : α ≠ 0 := topRightDual_comp_nonzero η hη f hfne
  have hαzero : ∀ Y : Mat2 F2, α (U * Yᵀ) = 0 := by
    intro Y
    have hmem : f (T Y) ∈ (LinearMap.range T).map f :=
      Submodule.mem_map.mpr ⟨T Y, ⟨Y, rfl⟩, rfl⟩
    rw [hfmap] at hmem
    exact hmem
  have hcols := (forall_mul_transpose_eval_zero_iff α U).mp hαzero
  let w : Mat52 F2 := dualMat α
  have hwne : w ≠ 0 := by
    intro h0
    exact hαne ((dualMat_eq_zero_iff α).mp h0)
  have hwmem : w ∈ topRightDual η := by
    rw [topRightDual]
    have hd := dualMat_comp_topRight_formula η f
    have hw_eq : w = dualMat (f.comp (η.comp topRightBorderLin)) := rfl
    rw [hw_eq, hd]
    have h0mem : dualMat (topRightFunctional η 0) ∈
        ({dualMat (topRightFunctional η 0),
          dualMat (topRightFunctional η 1)} : Set (Mat52 F2)) :=
      Set.mem_insert _ _
    have h1mem : dualMat (topRightFunctional η 1) ∈
        ({dualMat (topRightFunctional η 0),
          dualMat (topRightFunctional η 1)} : Set (Mat52 F2)) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1mem))
  have horth_gen : ∀ k : Fin 2, orthCol w (U.col k) := by
    intro k j
    change ∑ i : Fin 5, U i k * w i j = 0
    exact hcols k j
  have horth_span : ∀ l ∈ Submodule.span F2 (Set.range U.col),
      orthCol w l := by
    intro l hl
    induction hl using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        exact horth_gen k
    | zero =>
        intro j
        change (∑ i : Fin 5, (0 : V5) i * w i j) = 0
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    | add x y hx hy ihx ihy =>
        intro j
        change (∑ i : Fin 5, (x + y) i * w i j) = 0
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
          ihx j, ihy j, add_zero]
    | smul a x hx ih =>
        intro j
        change (∑ i : Fin 5, (a • x) i * w i j) = 0
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, ih j, mul_zero]
  have hLorth : ∀ l ∈ colPlane C, orthCol w l := by
    rw [← hspanU]
    exact horth_span
  have hLplane : IsPlane2 (colPlane C) := by
    unfold IsPlane2
    rw [finrank_colPlane_eq_rank, hCrank]
  have hmemB : colPlane C ∈ BMat (topRightDual η) := by
    unfold BMat
    exact ⟨hLplane, w, hwmem, hwne, hLorth⟩
  exact hcomp hmemB

/-- The `s = 2` exclusion under the non-degeneracy hypothesis that the
top-right block components of `η` span a two-dimensional space. -/
theorem monomial_s2_of_topRightDual_finrank_two
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (q : (Fin 3 → F2) →ₗ[F2] F2)
    (η : borderU F2 →ₗ[F2] (Fin 2 → F2))
    (hqW : ∀ w ∈ LinearMap.range (φ.comp borderInVmon), q w = 0)
    (hqker : LinearMap.ker q = LinearMap.range (φ.comp borderInVmon))
    (hqb : q b = 1)
    (hηker : LinearMap.ker η = LinearMap.ker (φ.comp borderInVmon))
    (hηrank : Module.finrank F2 (topRightDual η) = 2)
    (hnonempty : ∃ z : Vmon F2, φ z = b) :
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2 := by
  let φU : borderU F2 →ₗ[F2] (Fin 3 → F2) := φ.comp borderInVmon
  let W : Submodule F2 (Fin 3 → F2) := LinearMap.range φU
  let ψ : KSpace F2 →ₗ[F2] F2 := q.comp (φ.comp kspaceInVmon)
  let α0 : Mat52 F2 →ₗ[F2] F2 := topRightFunctional η 0
  let α1 : Mat52 F2 →ₗ[F2] F2 := topRightFunctional η 1
  obtain ⟨VA, hVAplane, hcompA⟩ := compression_BMat_pair (dualMat α0) (dualMat α1)
  have hVAspanTop : Submodule.span F2
      {C : KSpace F2 | C.1.rank = 2 ∧ colPlane C ∉ BVec VA} = ⊤ :=
    span_colGood_of_isPlane2 hVAplane
  by_contra hno
  have hzeroGen : ∀ C : KSpace F2,
      C.1.rank = 2 → colPlane C ∉ BVec VA → ψ C = 0 := by
    intro C hCrank hCnot
    by_contra hψne
    have hψ1 : ψ C = 1 := by
      rcases f2_eq_zero_or_one (ψ C) with h0 | h1
      · exact absurd h0 hψne
      · exact h1
    rcases factor_rank_two C hCrank with ⟨U, V, hCfac, hspanU⟩
    let T : Mat2 F2 →ₗ[F2] (Fin 2 → F2) :=
      η.comp (topRightBorderLin.comp (rightMulTransposeLin U))
    have hTsurj : Function.Surjective T := by
      by_contra hTnot
      have hmemB := colPlane_mem_BVec_of_topRight_not_surj η hηrank U V C
        hCrank hCfac hspanU VA hcompA hTnot
      exact hCnot hmemB
    let zC : Vmon F2 := kspaceInVmon C
    let d : Fin 3 → F2 := b - φ zC
    have hqd : q d = 0 := by
      change q (b - φ zC) = 0
      rw [map_sub, hqb]
      have hψc : q (φ zC) = 1 := hψ1
      rw [hψc, sub_self]
    have hdW : d ∈ W := by
      change d ∈ LinearMap.range (φ.comp borderInVmon)
      rw [← hqker, LinearMap.mem_ker]
      exact hqd
    rcases LinearMap.mem_range.mp hdW with ⟨Bd, hBd⟩
    rcases hTsurj (η Bd) with ⟨Y, hY⟩
    let BY : borderU F2 := topRightBorderLin (U * Yᵀ)
    have hBYeta : η BY = η Bd := hY
    have hkerdiff : BY - Bd ∈ LinearMap.ker η := by
      rw [LinearMap.mem_ker, map_sub, hBYeta, sub_self]
    have hφeq : φU BY = φU Bd := by
      have hmem : BY - Bd ∈ LinearMap.ker φU := by
        rwa [← hηker]
      have h0 : φU (BY - Bd) = 0 := hmem
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let z : Vmon F2 := zC + borderInVmon BY
    have hφz : φ z = b := by
      change φ (zC + borderInVmon BY) = b
      rw [map_add]
      change φ zC + φU BY = b
      rw [hφeq, hBd]
      change φ zC + (b - φ zC) = b
      abel
    have hzrank : z.1.rank ≤ 2 := by
      change (emb5 F2 C.1 + topRightMat (U * Yᵀ)).rank ≤ 2
      rw [hCfac]
      exact topRightCompletion_rank_le_two U V Y
    exact hno ⟨z, hφz, hzrank⟩
  have hψzero : ψ = 0 := by
    apply LinearMap.ext
    intro C
    have hCmem : C ∈ Submodule.span F2
        {D : KSpace F2 | D.1.rank = 2 ∧ colPlane D ∉ BVec VA} := by
      rw [hVAspanTop]
      trivial
    have hzeroSpan : ∀ D ∈ Submodule.span F2
        {C : KSpace F2 | C.1.rank = 2 ∧ colPlane C ∉ BVec VA}, ψ D = 0 := by
      intro D hD
      induction hD using Submodule.span_induction with
      | mem x hx => exact hzeroGen x hx.1 hx.2
      | zero => exact map_zero ψ
      | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, add_zero]
      | smul a x hx ih => rw [map_smul, ih, smul_zero]
    rw [hzeroSpan C hCmem, LinearMap.zero_apply]
  rcases hnonempty with ⟨z0, hz0⟩
  let C0 : KSpace F2 := ⟨topLeftLin F2 z0.1, (mem_Vmon_iff z0.1).mp z0.2⟩
  let B0 : borderU F2 :=
    ⟨z0.1 - emb5 F2 C0.1, by
      show topLeftLin F2 (z0.1 - emb5 F2 C0.1) = 0
      rw [map_sub, topLeft_emb5]
      exact sub_self _⟩
  have hdecomp : z0 = kspaceInVmon C0 + borderInVmon B0 := by
    apply Subtype.ext
    change z0.1 = emb5 F2 C0.1 + (z0.1 - emb5 F2 C0.1)
    abel
  have hqφ_zero : q (φ z0) = 0 := by
    rw [hdecomp, map_add, map_add]
    change ψ C0 + q (φU B0) = 0
    have hψC0 : ψ C0 = 0 := by
      have := congrArg (fun f : KSpace F2 →ₗ[F2] F2 => f C0) hψzero
      exact this
    have hqB0 : q (φU B0) = 0 := hqW (φU B0) ⟨B0, rfl⟩
    rw [hψC0, hqB0, add_zero]
  have hqφ_one : q (φ z0) = 1 := by
    rw [hz0]
    exact hqb
  have h10 : (1 : F2) = 0 := by
    rw [← hqφ_one]
    exact hqφ_zero
  exact f2_zero_ne_one h10.symm

lemma exists_functional_for_hyperplane
    (W : Submodule F2 (Fin 3 → F2)) (b : Fin 3 → F2)
    (hWdim : Module.finrank F2 W = 2) (hb : b ∉ W) :
    ∃ q : (Fin 3 → F2) →ₗ[F2] F2,
      q b = 1 ∧ (∀ w ∈ W, q w = 0) ∧ LinearMap.ker q = W := by
  obtain ⟨q, hqb_ne, hqmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := W) hb
      (inferInstance : Module.Projective F2 ((Fin 3 → F2) ⧸ W))
  have hqW : ∀ w ∈ W, q w = 0 := by
    intro w hw
    have hmem : q w ∈ W.map q := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    rw [hqmap] at hmem
    exact hmem
  have hqb : q b = 1 := by
    rcases f2_eq_zero_or_one (q b) with h0 | h1
    · exact absurd h0 hqb_ne
    · exact h1
  have hWle : W ≤ LinearMap.ker q := by
    intro w hw
    rw [LinearMap.mem_ker]
    exact hqW w hw
  have hrangeq : LinearMap.range q = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rcases f2_eq_zero_or_one x with rfl | rfl
    · exact (LinearMap.range q).zero_mem
    · exact ⟨b, hqb⟩
  have hkerdim : Module.finrank F2 (LinearMap.ker q) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker q
    rw [hrangeq, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrn
    -- hrn : 1 + finrank ker = 3
    have hrn' : 1 + Module.finrank F2 (LinearMap.ker q) = 1 + 2 := by
      rw [hrn]
    exact Nat.add_left_cancel hrn'
  have hkerq : LinearMap.ker q = W := by
    refine (Submodule.eq_of_le_of_finrank_eq hWle ?_).symm
    rw [hWdim, hkerdim]
  exact ⟨q, hqb, hqW, hkerq⟩

theorem monomial_s2_of_exists_topRightDual_two
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hWdim : Module.finrank F2
      (LinearMap.range (φ.comp borderInVmon)) = 2)
    (hb : b ∉ LinearMap.range (φ.comp borderInVmon))
    (hnonempty : ∃ z : Vmon F2, φ z = b)
    (hηexists : ∃ η : borderU F2 →ₗ[F2] (Fin 2 → F2),
      LinearMap.ker η = LinearMap.ker (φ.comp borderInVmon) ∧
      Module.finrank F2 (topRightDual η) = 2) :
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2 := by
  rcases exists_functional_for_hyperplane
      (LinearMap.range (φ.comp borderInVmon)) b hWdim hb with
    ⟨q, hqb, hqW, hqker⟩
  rcases hηexists with ⟨η, hηker, hηrank⟩
  exact monomial_s2_of_topRightDual_finrank_two φ b q η hqW hqker hqb
    hηker hηrank hnonempty

end ZpdAffineRank.MonomialS2
