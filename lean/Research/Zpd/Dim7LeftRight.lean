import Research.Zpd.Dim7Exact

/-!
# Left-right invariance of the affine rank-avoidance number `mA`

This module formalizes the left-right invariance part of Lemma
`lem:left-right` in `papers/zpd-affine-rank-dim7.tex` for the corrected
affine-avoidance invariant `ZpdDim7Exact.mA`.

The main objects are:

* `lrEquiv3`, `lrSub`: the left-right action
  `𝒦 ↦ P 𝒦 Q = {P * M * Q | M ∈ 𝒦}` on subspaces of `M₃(K)` by
  invertible matrices `P, Q ∈ GL₃(K)`;
* `embMat7`, `lrEquiv7`: the induced block-diagonal action
  `M ↦ diag(P, I₄) * M * diag(Q, I₄)` on `M₇(K)`, with the key
  compatibility `topLeft (embMat7 P * M * embMat7 Q) = P * topLeft M * Q`;
* `rank_embMat7_mul`: invariance of matrix rank under this action;
* `mA_lrSub`, `mA_lrMap`, `mA_of_leftRight_raw`, `mA_of_leftRightEquiv`:
  the resulting invariance of `mA` under left-right equivalence, in
  unit-matrix, raw-matrix (nonzero determinant) and
  `ZpdDim7.LeftRightEquiv` interfaces.

The transpose half of `lem:left-right` is already available as
`ZpdDim7Exact.mA_transpose`; the combined transpose statement is recorded
at the end as `mA_transpose_lrSub`.
-/

open Matrix
open scoped Matrix

namespace ZpdDim7Exact
open ZpdPaper

variable {K : Type*} [Field K]

/-! ## The induced 7×7 block action -/

abbrev Mat4 (K : Type*) := Matrix (Fin 4) (Fin 4) K
abbrev Mat34 (K : Type*) := Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) K

/-- The canonical equivalence `Fin 3 ⊕ Fin 4 ≃ Fin 7`. -/
def sumEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7 := finSumFinEquiv

/-- Pad a `3 × 3` matrix by a `4 × 4` identity block. -/
noncomputable def blockFromMat3 (P : Mat3 K) : Mat34 K :=
  Matrix.fromBlocks P 0 0 (1 : Mat4 K)

/-- Embed `M₃(K)` into `M₇(K)` as the top-left block using `sumEquiv`. -/
noncomputable def embMat7 (P : Mat3 K) : Mat7 K :=
  (Matrix.reindexAlgEquiv K K sumEquiv) (blockFromMat3 P)

lemma blockFromMat3_mul (P Q : Mat3 K) :
    blockFromMat3 P * blockFromMat3 Q = blockFromMat3 (P * Q) := by
  unfold blockFromMat3
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

lemma blockFromMat3_one : blockFromMat3 (K := K) 1 = 1 := by
  unfold blockFromMat3
  ext i j
  rcases i with ⟨⟩ <;> rcases j with ⟨⟩ <;> simp [Matrix.fromBlocks, Matrix.one_apply]

lemma blockFromMat3_injective : Function.Injective (blockFromMat3 (K := K)) := by
  intro P Q h
  have h11 := congrArg Matrix.toBlocks₁₁ h
  simpa [blockFromMat3] using h11

lemma embMat7_mul (P Q : Mat3 K) :
    embMat7 P * embMat7 Q = embMat7 (P * Q) := by
  unfold embMat7
  rw [← map_mul]
  congr 1
  exact blockFromMat3_mul P Q

lemma embMat7_one : embMat7 (K := K) 1 = 1 := by
  unfold embMat7
  rw [blockFromMat3_one, map_one]

lemma embMat7_injective : Function.Injective (embMat7 (K := K)) := by
  intro P Q h
  unfold embMat7 at h
  exact blockFromMat3_injective ((Matrix.reindexAlgEquiv K K sumEquiv).injective h)

/-- The image of a unit `P ∈ GL₃(K)` in `GL₇(K)` as a block-diagonal unit. -/
noncomputable def embUnit (P : GL (Fin 3) K) : GL (Fin 7) K :=
  { val := embMat7 (P : Mat3 K)
    inv := embMat7 (((P⁻¹ : GL (Fin 3) K) : Mat3 K))
    val_inv := by
      rw [embMat7_mul]
      have hP : (P : Mat3 K) * ((P⁻¹ : GL (Fin 3) K) : Mat3 K) = 1 := P.val_inv
      rw [hP, embMat7_one]
    inv_val := by
      rw [embMat7_mul]
      have hP : ((P⁻¹ : GL (Fin 3) K) : Mat3 K) * (P : Mat3 K) = 1 := P.inv_val
      rw [hP, embMat7_one] }

lemma embUnit_coe (P : GL (Fin 3) K) :
    (embUnit P : Mat7 K) = embMat7 (P : Mat3 K) := rfl

/-! ## Relating the `Fin 7` top-left block with the `3 ⊕ 4` block form -/

lemma sumEquiv_apply_inl (i : Fin 3) :
    sumEquiv (Sum.inl i) = Fin.castLE (by norm_num : 3 ≤ 7) i := by
  have h : (finSumFinEquiv (m := 3) (n := 4) (Sum.inl i)) = Fin.castAdd 4 i :=
    finSumFinEquiv_apply_left i
  change (finSumFinEquiv (m := 3) (n := 4) (Sum.inl i)) =
    Fin.castLE (by norm_num : 3 ≤ 7) i
  rw [h]
  ext
  rfl

lemma sumEquiv_symm_castLE (i : Fin 3) :
    sumEquiv.symm (Fin.castLE (by norm_num : 3 ≤ 7) i) = Sum.inl i := by
  rw [← sumEquiv_apply_inl i, Equiv.symm_apply_apply]

/-- Reindex `M₇(K)` as a block matrix indexed by `Fin 3 ⊕ Fin 4`. -/
noncomputable def reindex7to34 : Mat7 K ≃ₗ[K] Mat34 K :=
  (Matrix.reindexAlgEquiv K K sumEquiv.symm).toLinearEquiv

lemma topLeft_eq_toBlocks11 (M : Mat7 K) :
    topLeft M = (reindex7to34 (K := K) M).toBlocks₁₁ := by
  ext i j
  change topLeft M i j =
    (Matrix.reindexAlgEquiv K K sumEquiv.symm) M (Sum.inl i) (Sum.inl j)
  rw [topLeft_apply]
  change M (Fin.castLE (by norm_num : 3 ≤ 7) i)
      (Fin.castLE (by norm_num : 3 ≤ 7) j) =
    M (sumEquiv (Sum.inl i)) (sumEquiv (Sum.inl j))
  rw [sumEquiv_apply_inl i, sumEquiv_apply_inl j]

lemma reindex7to34_embMat7 (P : Mat3 K) :
    reindex7to34 (embMat7 P) = blockFromMat3 P := by
  have hsym : (Matrix.reindexAlgEquiv K K sumEquiv).symm =
      Matrix.reindexAlgEquiv K K sumEquiv.symm :=
    Matrix.symm_reindexAlgEquiv (R := K) (A := K) (e := sumEquiv)
  change (Matrix.reindexAlgEquiv K K sumEquiv.symm)
    ((Matrix.reindexAlgEquiv K K sumEquiv) (blockFromMat3 P)) = blockFromMat3 P
  rw [← hsym]
  exact (Matrix.reindexAlgEquiv K K sumEquiv).symm_apply_apply (blockFromMat3 P)

lemma reindex7to34_mul (P : Mat3 K) (M : Mat7 K) :
    reindex7to34 (embMat7 P * M) = blockFromMat3 P * reindex7to34 M := by
  change (Matrix.reindexAlgEquiv K K sumEquiv.symm) (embMat7 P * M) =
    blockFromMat3 P * (Matrix.reindexAlgEquiv K K sumEquiv.symm) M
  rw [map_mul]
  congr 1
  exact reindex7to34_embMat7 P

lemma toBlocks11_block_mul (P : Mat3 K) (N : Mat34 K) :
    (blockFromMat3 P * N).toBlocks₁₁ = P * N.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
  unfold blockFromMat3
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero]
  rfl

lemma topLeft_embMat7_mul (P : Mat3 K) (M : Mat7 K) :
    topLeft (embMat7 P * M) = P * topLeft M := by
  rw [topLeft_eq_toBlocks11, reindex7to34_mul, toBlocks11_block_mul,
    ← topLeft_eq_toBlocks11]

lemma topLeft_mul_embMat7 (Q : Mat3 K) (M : Mat7 K) :
    topLeft (M * embMat7 Q) = topLeft M * Q := by
  have h2 : reindex7to34 (M * embMat7 Q) = reindex7to34 M * blockFromMat3 Q := by
    change (Matrix.reindexAlgEquiv K K sumEquiv.symm) (M * embMat7 Q) =
      (Matrix.reindexAlgEquiv K K sumEquiv.symm) M * blockFromMat3 Q
    rw [map_mul]
    congr 1
    exact reindex7to34_embMat7 Q
  rw [topLeft_eq_toBlocks11, h2]
  have h3 : (reindex7to34 M * blockFromMat3 Q).toBlocks₁₁ =
      (reindex7to34 M).toBlocks₁₁ * Q := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (reindex7to34 M)]
    unfold blockFromMat3
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero]
    rfl
  rw [h3, ← topLeft_eq_toBlocks11]

lemma topLeft_embMat7_mul_embMat7 (P Q : Mat3 K) (M : Mat7 K) :
    topLeft (embMat7 P * M * embMat7 Q) = P * topLeft M * Q := by
  rw [Matrix.mul_assoc, topLeft_embMat7_mul, topLeft_mul_embMat7]
  exact (Matrix.mul_assoc P (topLeft M) Q).symm

/-! ## Rank invariance under the 7×7 block action -/

lemma embMat7_isUnit_det (P : GL (Fin 3) K) :
    IsUnit (embMat7 (P : Mat3 K)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨embUnit P, embUnit_coe P⟩

lemma rank_embMat7_mul (P Q : GL (Fin 3) K) (M : Mat7 K) :
    (embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K)).rank = M.rank := by
  have hP : IsUnit (embMat7 (P : Mat3 K)).det := embMat7_isUnit_det P
  have hQ : IsUnit (embMat7 (Q : Mat3 K)).det := embMat7_isUnit_det Q
  calc
    (embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K)).rank
        = (embMat7 (P : Mat3 K) * M).rank := by
          exact Matrix.rank_mul_eq_left_of_isUnit_det
            (embMat7 (Q : Mat3 K)) (embMat7 (P : Mat3 K) * M) hQ
    _ = M.rank := by
          exact Matrix.rank_mul_eq_right_of_isUnit_det
            (embMat7 (P : Mat3 K)) M hP

/-! ## The 3×3 left-right action on subspaces -/

/-- Left-right action `M ↦ P * M * Q` as a linear equivalence of `M₃(K)`. -/
noncomputable def lrEquiv3 (P Q : GL (Fin 3) K) : Mat3 K ≃ₗ[K] Mat3 K :=
  (Units.mulLeftLinearEquiv K (A := Mat3 K) P).trans
    (Units.mulRightLinearEquiv K (A := Mat3 K) Q)

lemma lrEquiv3_apply (P Q : GL (Fin 3) K) (M : Mat3 K) :
    lrEquiv3 P Q M = (P : Mat3 K) * M * (Q : Mat3 K) := rfl

lemma lrEquiv3_symm_apply (P Q : GL (Fin 3) K) (M : Mat3 K) :
    (lrEquiv3 P Q).symm M =
      ((P⁻¹ : GL (Fin 3) K) : Mat3 K) * M * ((Q⁻¹ : GL (Fin 3) K) : Mat3 K) := by
  change ((P⁻¹ : GL (Fin 3) K) : Mat3 K) *
    (M * ((Q⁻¹ : GL (Fin 3) K) : Mat3 K)) = _
  rw [Matrix.mul_assoc]

/-- The left-right translate `P 𝒦 Q` of a subspace `𝒦 ≤ M₃(K)`. -/
noncomputable def lrSub (P Q : GL (Fin 3) K)
    (𝒦 : Submodule K (Mat3 K)) : Submodule K (Mat3 K) :=
  𝒦.map (lrEquiv3 P Q).toLinearMap

lemma mem_lrSub_iff (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K))
    (N : Mat3 K) : N ∈ lrSub P Q 𝒦 ↔ (lrEquiv3 P Q).symm N ∈ 𝒦 := by
  constructor
  · intro h
    rcases h with ⟨A, hA, rfl⟩
    change (lrEquiv3 P Q).symm ((lrEquiv3 P Q) A) ∈ 𝒦
    rw [LinearEquiv.symm_apply_apply]
    exact hA
  · intro h
    refine ⟨(lrEquiv3 P Q).symm N, h, ?_⟩
    change (lrEquiv3 P Q) ((lrEquiv3 P Q).symm N) = N
    exact (lrEquiv3 P Q).apply_symm_apply N

lemma mem_lrSub_iff_image (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K))
    (N : Mat3 K) :
    N ∈ lrSub P Q 𝒦 ↔ ∃ A ∈ 𝒦, (P : Mat3 K) * A * (Q : Mat3 K) = N := by
  constructor
  · intro h
    rcases h with ⟨A, hA, hAN⟩
    refine ⟨A, hA, ?_⟩
    change (lrEquiv3 P Q) A = N at hAN
    rw [lrEquiv3_apply] at hAN
    exact hAN
  · rintro ⟨A, hA, hAN⟩
    refine ⟨A, hA, ?_⟩
    change (lrEquiv3 P Q) A = N
    rw [lrEquiv3_apply]
    exact hAN

/-- The induced 7×7 linear equivalence `M ↦ diag(P,I₄) M diag(Q,I₄)`. -/
noncomputable def lrEquiv7 (P Q : GL (Fin 3) K) : Mat7 K ≃ₗ[K] Mat7 K :=
  (Units.mulLeftLinearEquiv K (A := Mat7 K) (embUnit P)).trans
    (Units.mulRightLinearEquiv K (A := Mat7 K) (embUnit Q))

lemma lrEquiv7_apply (P Q : GL (Fin 3) K) (M : Mat7 K) :
    lrEquiv7 P Q M = embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K) := by
  change ((embUnit P : Mat7 K) * M) * (embUnit Q : Mat7 K) =
    embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K)
  rw [embUnit_coe P, embUnit_coe Q]

lemma E7_mem_VK_lrSub_iff (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K))
    (M : Mat7 K) :
    embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K) ∈ VK (lrSub P Q 𝒦) ↔
      M ∈ VK 𝒦 := by
  rw [mem_VK, mem_VK, topLeft_embMat7_mul_embMat7]
  have h : (P : Mat3 K) * topLeft M * (Q : Mat3 K) = lrEquiv3 P Q (topLeft M) :=
    (lrEquiv3_apply P Q (topLeft M)).symm
  rw [h, mem_lrSub_iff, LinearEquiv.symm_apply_apply]

lemma E7inv_mem_VK_iff (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K))
    (M : Mat7 K) :
    embMat7 ((P⁻¹ : GL (Fin 3) K) : Mat3 K) * M *
      embMat7 ((Q⁻¹ : GL (Fin 3) K) : Mat3 K) ∈ VK 𝒦 ↔
      M ∈ VK (lrSub P Q 𝒦) := by
  rw [mem_VK, mem_VK, topLeft_embMat7_mul_embMat7]
  have h : ((P⁻¹ : GL (Fin 3) K) : Mat3 K) * topLeft M *
      ((Q⁻¹ : GL (Fin 3) K) : Mat3 K) = (lrEquiv3 P Q).symm (topLeft M) :=
    (lrEquiv3_symm_apply P Q (topLeft M)).symm
  rw [h, mem_lrSub_iff]

/-! ## Transport of affine rank avoiding subspaces -/

lemma mA_le_of_lr7_map {𝒦₁ 𝒦₂ : Submodule K (Mat3 K)} {P Q : GL (Fin 3) K}
    (hmem : ∀ M : Mat7 K,
      M ∈ VK 𝒦₁ ↔ embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K) ∈ VK 𝒦₂) :
    mA 𝒦₁ ≤ mA 𝒦₂ := by
  apply mA_le_of_forall
  intro v W hAW
  rcases hAW with ⟨hW, hv, hrank⟩
  let E : Mat7 K ≃ₗ[K] Mat7 K := lrEquiv7 P Q
  have hE : ∀ M : Mat7 K,
      E M = embMat7 (P : Mat3 K) * M * embMat7 (Q : Mat3 K) :=
    fun M => lrEquiv7_apply P Q M
  let W' : Submodule K (Mat7 K) := W.map E.toLinearMap
  have hW' : W' ≤ VK 𝒦₂ := by
    intro M hM
    rcases hM with ⟨N, hN, rfl⟩
    have hNmem : N ∈ VK 𝒦₁ := hW hN
    change E N ∈ VK 𝒦₂
    rw [hE N]
    exact (hmem N).mp hNmem
  have hv' : E v ∈ VK 𝒦₂ := by
    rw [hE v]
    exact (hmem v).mp hv
  have hrank' : ∀ w ∈ W', RankAtLeast3 (E v + w) := by
    intro w hw
    rcases hw with ⟨u, hu, rfl⟩
    change RankAtLeast3 (E v + E u)
    have hsum : E v + E u = E (v + u) := (map_add E v u).symm
    rw [hsum, hE (v + u)]
    change 3 ≤ (embMat7 (P : Mat3 K) * (v + u) * embMat7 (Q : Mat3 K)).rank
    rw [rank_embMat7_mul P Q (v + u)]
    exact hrank u hu
  have hfr : Module.finrank K W' = Module.finrank K W :=
    LinearEquiv.finrank_map_eq E W
  rw [← hfr]
  exact le_mA ⟨hW', hv', hrank'⟩

/-- `mA` is invariant under the left-right action `𝒦 ↦ P 𝒦 Q`
for invertible matrices `P, Q ∈ GL₃(K)`. -/
theorem mA_lrSub (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K)) :
    mA (lrSub P Q 𝒦) = mA 𝒦 := by
  have h1 : mA 𝒦 ≤ mA (lrSub P Q 𝒦) := by
    apply mA_le_of_lr7_map (𝒦₁ := 𝒦) (𝒦₂ := lrSub P Q 𝒦) (P := P) (Q := Q)
    intro M
    exact (E7_mem_VK_lrSub_iff P Q 𝒦 M).symm
  have h2 : mA (lrSub P Q 𝒦) ≤ mA 𝒦 := by
    apply mA_le_of_lr7_map (𝒦₁ := lrSub P Q 𝒦) (𝒦₂ := 𝒦)
      (P := (P⁻¹ : GL (Fin 3) K)) (Q := (Q⁻¹ : GL (Fin 3) K))
    intro M
    exact (E7inv_mem_VK_iff P Q 𝒦 M).symm
  exact le_antisymm h2 h1

/-! ## Raw matrices with nonzero determinant -/

/-- Build an element of `GL₃(K)` from a matrix with nonzero determinant. -/
noncomputable def glOfDet (P : Mat3 K) (hP : P.det ≠ 0) : GL (Fin 3) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero P hP

lemma glOfDet_coe (P : Mat3 K) (hP : P.det ≠ 0) :
    ((glOfDet P hP : GL (Fin 3) K) : Mat3 K) = P := by
  rfl

/-- The concrete subspace `{P * M * Q | M ∈ 𝒦}` of `M₃(K)`. -/
noncomputable def lrSubMat (P Q : Mat3 K) (𝒦 : Submodule K (Mat3 K)) :
    Submodule K (Mat3 K) :=
  𝒦.map (ZpdDim7.lrMap (K := K) P Q)

lemma mem_lrSubMat_iff (P Q : Mat3 K) (𝒦 : Submodule K (Mat3 K)) (N : Mat3 K) :
    N ∈ lrSubMat P Q 𝒦 ↔ ∃ A ∈ 𝒦, P * A * Q = N := by
  constructor
  · intro h
    rcases h with ⟨A, hA, hAN⟩
    exact ⟨A, hA, hAN⟩
  · rintro ⟨A, hA, hAN⟩
    exact ⟨A, hA, hAN⟩

lemma lrSubMat_eq_lrSub (P Q : Mat3 K) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (𝒦 : Submodule K (Mat3 K)) :
    lrSubMat P Q 𝒦 = lrSub (glOfDet P hP) (glOfDet Q hQ) 𝒦 := by
  ext N
  rw [mem_lrSubMat_iff, mem_lrSub_iff_image]
  simp only [glOfDet_coe]

/-- Left-right invariance of `mA` for raw matrices with nonzero determinant:
`mA {P M Q | M ∈ 𝒦} = mA 𝒦`. -/
theorem mA_lrSubMat (P Q : Mat3 K) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (𝒦 : Submodule K (Mat3 K)) :
    mA (lrSubMat P Q 𝒦) = mA 𝒦 := by
  rw [lrSubMat_eq_lrSub P Q hP hQ]
  exact mA_lrSub (glOfDet P hP) (glOfDet Q hQ) 𝒦

lemma gl_mul_inv_coe (u : GL (Fin 3) K) :
    (u : Mat3 K) * ((u⁻¹ : GL (Fin 3) K) : Mat3 K) = 1 :=
  u.val_inv

lemma gl_inv_mul_coe (u : GL (Fin 3) K) :
    ((u⁻¹ : GL (Fin 3) K) : Mat3 K) * (u : Mat3 K) = 1 :=
  u.inv_val

/-- One inequality of left-right invariance for raw matrices, avoiding any
explicit construction of a subspace map. -/
lemma mA_le_of_leftRight_raw {𝒦 L : Submodule K (Mat3 K)} {P Q : Mat3 K}
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (hmem : ∀ M : Mat3 K, M ∈ L ↔ P * M * Q ∈ 𝒦) :
    mA L ≤ mA 𝒦 := by
  let uP := glOfDet P hP
  let uQ := glOfDet Q hQ
  apply mA_le_of_lr7_map (𝒦₁ := L) (𝒦₂ := 𝒦) (P := uP) (Q := uQ)
  intro M
  rw [mem_VK, mem_VK, topLeft_embMat7_mul_embMat7]
  have hPc : (uP : Mat3 K) = P := glOfDet_coe P hP
  have hQc : (uQ : Mat3 K) = Q := glOfDet_coe Q hQ
  rw [hPc, hQc]
  exact hmem (topLeft M)

lemma mA_ge_of_leftRight_raw {𝒦 L : Submodule K (Mat3 K)} {P Q : Mat3 K}
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (hmem : ∀ M : Mat3 K, M ∈ L ↔ P * M * Q ∈ 𝒦) :
    mA 𝒦 ≤ mA L := by
  let uP := glOfDet P hP
  let uQ := glOfDet Q hQ
  apply mA_le_of_lr7_map (𝒦₁ := 𝒦) (𝒦₂ := L)
    (P := (uP⁻¹ : GL (Fin 3) K)) (Q := (uQ⁻¹ : GL (Fin 3) K))
  intro M
  rw [mem_VK, mem_VK, topLeft_embMat7_mul_embMat7]
  let A := topLeft M
  have hmem' : ((uP⁻¹ : GL (Fin 3) K) : Mat3 K) * A *
      ((uQ⁻¹ : GL (Fin 3) K) : Mat3 K) ∈ L ↔
      P * (((uP⁻¹ : GL (Fin 3) K) : Mat3 K) * A *
        ((uQ⁻¹ : GL (Fin 3) K) : Mat3 K)) * Q ∈ 𝒦 := by
    apply hmem
  rw [hmem']
  have hPc : (uP : Mat3 K) = P := glOfDet_coe P hP
  have hQc : (uQ : Mat3 K) = Q := glOfDet_coe Q hQ
  have hc : P * (((uP⁻¹ : GL (Fin 3) K) : Mat3 K) * A *
      ((uQ⁻¹ : GL (Fin 3) K) : Mat3 K)) * Q = A := by
    rw [← hPc, ← hQc]
    have hPmul : (uP : Mat3 K) * ((uP⁻¹ : GL (Fin 3) K) : Mat3 K) = 1 :=
      gl_mul_inv_coe uP
    have hQmul : ((uQ⁻¹ : GL (Fin 3) K) : Mat3 K) * (uQ : Mat3 K) = 1 :=
      gl_inv_mul_coe uQ
    calc
      (uP : Mat3 K) * (((uP⁻¹ : GL (Fin 3) K) : Mat3 K) * A *
          ((uQ⁻¹ : GL (Fin 3) K) : Mat3 K)) * (uQ : Mat3 K)
          = ((uP : Mat3 K) * ((uP⁻¹ : GL (Fin 3) K) : Mat3 K)) *
              (A * (((uQ⁻¹ : GL (Fin 3) K) : Mat3 K) * (uQ : Mat3 K))) := by
            simp only [Matrix.mul_assoc]
      _ = A := by
            rw [hPmul, hQmul]
            simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hc]

/-- Left-right invariance of `mA` stated in terms of the pointwise
membership condition of `ZpdDim7.LeftRightEquiv`, for raw invertible matrices. -/
theorem mA_of_leftRight_raw {𝒦 L : Submodule K (Mat3 K)} {P Q : Mat3 K}
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (hmem : ∀ M : Mat3 K, M ∈ L ↔ P * M * Q ∈ 𝒦) :
    mA 𝒦 = mA L :=
  le_antisymm (mA_ge_of_leftRight_raw hP hQ hmem)
    (mA_le_of_leftRight_raw hP hQ hmem)

/-- `mA` is constant on `ZpdDim7.LeftRightEquiv` classes. -/
theorem mA_of_leftRightEquiv {𝒦 L : Submodule K (Mat3 K)}
    (h : ZpdDim7.LeftRightEquiv (K := K) 𝒦 L) : mA 𝒦 = mA L := by
  rcases h with ⟨P, Q, hP, hQ, hmem⟩
  exact mA_of_leftRight_raw hP hQ hmem

/-- Combined left-right and transpose invariance (the full content of
`lem:left-right` for `mA`). -/
theorem mA_transpose_lrSub (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K)) :
    mA (transposeSub (lrSub P Q 𝒦)) = mA 𝒦 := by
  rw [mA_transpose (lrSub P Q 𝒦), mA_lrSub P Q 𝒦]

/-! ## Composition and interface lemmas -/

lemma lrSub_eq_map_lrMap (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K)) :
    lrSub P Q 𝒦 = 𝒦.map (ZpdDim7.lrMap (K := K) P Q) := by
  ext N
  rw [mem_lrSub_iff_image]
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, h⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, h⟩

/-- Left-right invariance of `mA` in the `ZpdDim7.lrMap` notation. -/
theorem mA_lrMap (P Q : Mat3 K) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (𝒦 : Submodule K (Mat3 K)) :
    mA (𝒦.map (ZpdDim7.lrMap (K := K) P Q)) = mA 𝒦 :=
  mA_lrSubMat P Q hP hQ 𝒦

lemma lrSub_one (𝒦 : Submodule K (Mat3 K)) :
    lrSub (1 : GL (Fin 3) K) (1 : GL (Fin 3) K) 𝒦 = 𝒦 := by
  ext N
  rw [mem_lrSub_iff_image]
  constructor
  · rintro ⟨A, hA, h⟩
    have h' : A = N := by
      simpa only [Units.val_one, Matrix.one_mul, Matrix.mul_one] using h
    rw [← h']
    exact hA
  · intro hN
    refine ⟨N, hN, ?_⟩
    simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]

lemma lrSub_lrSub (P Q R S : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K)) :
    lrSub P Q (lrSub R S 𝒦) = lrSub (P * R) (S * Q) 𝒦 := by
  ext N
  rw [mem_lrSub_iff_image]
  constructor
  · rintro ⟨B, hB, hBN⟩
    rw [mem_lrSub_iff_image] at hB
    rcases hB with ⟨A, hA, rfl⟩
    rw [mem_lrSub_iff_image]
    refine ⟨A, hA, ?_⟩
    rw [← hBN]
    simp only [Units.val_mul, Matrix.mul_assoc]
  · intro hAN
    rw [mem_lrSub_iff_image] at hAN
    rcases hAN with ⟨A, hA, hANeq⟩
    refine ⟨(R : Mat3 K) * A * (S : Mat3 K), ?_, ?_⟩
    · rw [mem_lrSub_iff_image]
      exact ⟨A, hA, rfl⟩
    · rw [← hANeq]
      simp only [Units.val_mul, Matrix.mul_assoc]

lemma lrSub_inv (P Q : GL (Fin 3) K) (𝒦 : Submodule K (Mat3 K)) :
    lrSub (P⁻¹ : GL (Fin 3) K) (Q⁻¹ : GL (Fin 3) K) (lrSub P Q 𝒦) = 𝒦 := by
  have h := lrSub_lrSub (P := (P⁻¹ : GL (Fin 3) K))
    (Q := (Q⁻¹ : GL (Fin 3) K)) (R := P) (S := Q) 𝒦
  rw [h]
  have hP : (P⁻¹ : GL (Fin 3) K) * P = 1 := inv_mul_cancel P
  have hQ : Q * (Q⁻¹ : GL (Fin 3) K) = 1 := mul_inv_cancel Q
  rw [hP, hQ]
  exact lrSub_one 𝒦


/-! ## Applications to the explicit model kernels -/

section KernelApplications

/-- The kernel `R₂` has the same `mA` value as the normal form `K_A`. -/
theorem mA_ker_betaR2 :
    mA (LinearMap.ker (ZpdDim7.betaR2 (K := K))) = mA (KA (K := K)) := by
  rw [ZpdDim7.ker_betaR2_eq_KA]
  exact congrArg mA KA_eq_paper

/-- The kernel `R_{3b}` has the same `mA` value as the normal form `K_{A'}`. -/
theorem mA_ker_betaR3b :
    mA (LinearMap.ker (ZpdDim7.betaR3b (K := K))) = mA (KAp (K := K)) := by
  rw [ZpdDim7.ker_betaR3b_eq_KAp]
  exact congrArg mA KAp_eq_paper

/-- The kernel `R_{3c}` has the same `mA` value as the normal form `K_{A''}`. -/
theorem mA_ker_betaR3c :
    mA (LinearMap.ker (ZpdDim7.betaR3c (K := K))) = mA (KApp (K := K)) := by
  rw [ZpdDim7.ker_betaR3c_eq_KApp]
  exact congrArg mA KApp_eq_paper

/-- The kernel `R₆` has the same `mA` value as the normal form `K_B`. -/
theorem mA_ker_betaR6 :
    mA (LinearMap.ker (ZpdDim7.betaR6 (K := K))) = mA (KB (K := K)) := by
  rw [ZpdDim7.ker_betaR6_eq_KB]
  exact congrArg mA KB_eq_paper

/-- The kernel `R_{3a}` has the same `mA` value as the normal form `K_B`. -/
theorem mA_ker_betaR3a :
    mA (LinearMap.ker (ZpdDim7.betaR3a (K := K))) = mA (KB (K := K)) := by
  have h : mA (ZpdDim7.KB (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaR3a (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaR3a_lr_KB (K := K))
  rw [KB_eq_paper] at h
  exact h.symm

/-- The kernel shared by `R_{4i}` and `R_{4p}` has the same `mA` value as `K_B`. -/
theorem mA_ker_betaR4 :
    mA (LinearMap.ker (ZpdDim7.betaR4 (K := K))) = mA (KB (K := K)) := by
  have h : mA (ZpdDim7.KB (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaR4 (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaR4_lr_KB (K := K))
  rw [KB_eq_paper] at h
  exact h.symm

/-- The kernel `R_{3d}` has the same `mA` value as the normal form `K_C`. -/
theorem mA_ker_betaR3d :
    mA (LinearMap.ker (ZpdDim7.betaR3d (K := K))) = mA (KC (K := K)) := by
  have h : mA (ZpdDim7.KC (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaR3d (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaR3d_lr_KC (K := K))
  rw [KC_eq_paper] at h
  exact h.symm

/-- The kernel `N_all` has the same `mA` value as the normal form `K_C`. -/
theorem mA_ker_betaN1 :
    mA (LinearMap.ker (ZpdDim7.betaN1 (K := K))) = mA (KC (K := K)) := by
  have h : mA (ZpdDim7.KC (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaN1 (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaN1_lr_KC (K := K))
  rw [KC_eq_paper] at h
  exact h.symm

/-- The kernel `N_mn` has the same `mA` value as the normal form `K_C`. -/
theorem mA_ker_betaN2 :
    mA (LinearMap.ker (ZpdDim7.betaN2 (K := K))) = mA (KC (K := K)) := by
  have h : mA (ZpdDim7.KC (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaN2 (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaN2_lr_KC (K := K))
  rw [KC_eq_paper] at h
  exact h.symm

/-- The kernel `N_dist` has the same `mA` value as the normal form `K_C`. -/
theorem mA_ker_betaN3 :
    mA (LinearMap.ker (ZpdDim7.betaN3 (K := K))) = mA (KC (K := K)) := by
  have h : mA (ZpdDim7.KC (K := K)) =
      mA (LinearMap.ker (ZpdDim7.betaN3 (K := K))) :=
    mA_of_leftRightEquiv (K := K) (ZpdDim7.ker_betaN3_lr_KC (K := K))
  rw [KC_eq_paper] at h
  exact h.symm

/-- The canonical type C kernel `betaC` has kernel `K_C`. -/
theorem mA_ker_betaC :
    mA (LinearMap.ker (ZpdDim7.betaC (K := K))) = mA (KC (K := K)) := by
  rw [ZpdDim7.ker_betaC_eq_KC]
  exact congrArg mA KC_eq_paper

end KernelApplications


end ZpdDim7Exact
