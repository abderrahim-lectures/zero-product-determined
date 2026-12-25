import Research.Zpd.AffineRankMonomialS2CompletionAbstract
import Research.Zpd.AffineRankMonomialS2DegenerateLookup
import Research.Zpd.AffineRankMonomialCover11Dim
import Research.Zpd.AffineRankMonomialS2Main

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 3000000

namespace ZpdAffineRank.MonomialDeg

open ZpdAffineRank.Monomial
open ZpdAffineRank.MonomialS2
open ZpdAffineRank.MonomialChar2
open ZpdAffineRank.MonomialS2

lemma testBit_one_zero : (1 : Nat).testBit 0 = true := rfl

lemma two_le_of_ne_zero_ne_one {n : Nat} (h1 : n ≠ 0) (h2 : n ≠ 1) : 2 ≤ n := by
  cases n with
  | zero => exact absurd rfl h1
  | succ m =>
      cases m with
      | zero => exact absurd rfl h2
      | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))

/-- Solve `Vᵀ * Φ = Y` when `V` has full column rank two. -/
lemma exists_mat52_mul_of_rank_two_right (V : Mat52 F2) (hV : V.rank = 2) (Y : Mat2 F2) :
    ∃ Φ : Mat52 F2, Vᵀ * Φ = Y := by
  have hVT : (Vᵀ).rank = 2 := by rw [Matrix.rank_transpose, hV]
  have hsurj : Function.Surjective (Vᵀ).mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hVT
  have hcol : ∀ j : Fin 2, ∃ w : Fin 5 → F2, (Vᵀ).mulVec w = Y.col j :=
    fun j => hsurj (Y.col j)
  choose cols hcols using hcol
  let Φ : Mat52 F2 := fun i j => cols j i
  refine ⟨Φ, ?_⟩
  ext i j
  have hcolj := congrFun (hcols j) i
  change ((Vᵀ).mulVec (cols j)) i = Y i j at hcolj
  rw [← hcolj]
  change (Vᵀ * Φ) i j = (Vᵀ *ᵥ cols j) i
  rw [Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Φ]

/-- Solve `Ψ * U = X` when `U` has full column rank two. -/
lemma exists_mat25_mul_of_rank_two_left (U : Mat52 F2) (hU : U.rank = 2) (X : Mat2 F2) :
    ∃ Ψ : Mat25 F2, Ψ * U = X := by
  have hUT : (Uᵀ).rank = 2 := by rw [Matrix.rank_transpose, hU]
  have hsurj : Function.Surjective (Uᵀ).mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hUT
  have hrow : ∀ i : Fin 2, ∃ w : Fin 5 → F2, (Uᵀ).mulVec w = fun j : Fin 2 => X i j :=
    fun i => hsurj (fun j : Fin 2 => X i j)
  choose rows hrows using hrow
  let Ψ : Mat25 F2 := fun i j => rows i j
  refine ⟨Ψ, ?_⟩
  ext i j
  have hrowi := congrFun (hrows i) j
  change ((Uᵀ).mulVec (rows i)) j = X i j at hrowi
  rw [← hrowi]
  change (Ψ * U) i j = (Uᵀ *ᵥ rows i) j
  rw [Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Ψ]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- The row-plane span of `C = U Vᵀ` is the span of the columns of `V`. -/
lemma rowPlane_eq_span_range_col (U V : Mat52 F2) (hU : U.rank = 2)
    (C : KSpace F2) (hC : C.1 = U * Vᵀ) :
    rowPlane C = Submodule.span F2 (Set.range V.col) := by
  have hUT : (Uᵀ).rank = 2 := by rw [Matrix.rank_transpose, hU]
  have hsurj : Function.Surjective (Uᵀ).mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hUT
  have hrangeCT : LinearMap.range (C.1ᵀ).mulVecLin = LinearMap.range V.mulVecLin := by
    have hCT : C.1ᵀ = V * Uᵀ := by
      rw [hC, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hCT]
    change LinearMap.range (V * Uᵀ).mulVecLin = LinearMap.range V.mulVecLin
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hrow : rowPlane C = LinearMap.range (C.1ᵀ).mulVecLin := by
    have hrowvec : (fun i : Fin 5 => fun j : Fin 5 => C.1 i j) = (C.1ᵀ).col := by
      funext i j
      simp only [Matrix.col, Matrix.transpose_apply]
    unfold rowPlane
    rw [hrowvec, ← Matrix.range_mulVecLin (C.1ᵀ)]
  rw [hrow, hrangeCT, Matrix.range_mulVecLin]

lemma colPlane_mem_BMat_of_forall_eval_zero
    (α : Mat52 F2 →ₗ[F2] F2) (hα : α ≠ 0)
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ) (hspanU : Submodule.span F2 (Set.range U.col) = colPlane C)
    (hzero : ∀ Y : Mat2 F2, α (U * Y) = 0) :
    colPlane C ∈ BMat (Submodule.span F2 ({dualMat α} : Set (Mat52 F2))) := by
  let w : Mat52 F2 := dualMat α
  have hwne : w ≠ 0 := by
    intro h0
    exact hα ((dualMat_eq_zero_iff α).mp h0)
  have hzeroT : ∀ Y : Mat2 F2, α (U * Yᵀ) = 0 := by
    intro Y
    exact hzero Yᵀ
  have hcols := (forall_mul_transpose_eval_zero_iff α U).mp hzeroT
  have horth_gen : ∀ k : Fin 2, orthCol w (U.col k) := by
    intro k j
    change ∑ i : Fin 5, U i k * w i j = 0
    exact hcols k j
  have horth_span : ∀ l ∈ Submodule.span F2 (Set.range U.col), orthCol w l := by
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
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx j, ihy j, add_zero]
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
  exact ⟨hLplane, w, Submodule.subset_span (Set.mem_singleton _), hwne, hLorth⟩

/-- Transpose from `M_{5×2}` to `M_{2×5}` as a linear map. -/
noncomputable def transpose52To25 : Mat52 F2 →ₗ[F2] Mat25 F2 where
  toFun M := Mᵀ
  map_add' M N := by rw [Matrix.transpose_add]
  map_smul' a M := by rw [Matrix.transpose_smul, RingHom.id_apply]

lemma transpose52To25_invol (M : Mat52 F2) :
    (transpose52To25 M)ᵀ = M := by
  simp only [transpose52To25, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.transpose_transpose]

/-- Row analogue: a vanishing evaluation on every `X Vᵀ` forces the row plane
into the bad set of the transposed dual functional. -/
lemma rowPlane_mem_BMat_of_forall_eval_zero
    (β : Mat25 F2 →ₗ[F2] F2) (hβ : β ≠ 0)
    (U V : Mat52 F2) (hU : U.rank = 2) (hV : V.rank = 2)
    (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ)
    (hzero : ∀ X : Mat2 F2, β (X * Vᵀ) = 0) :
    rowPlane C ∈ BMat
      (Submodule.span F2
        ({dualMat (β.comp transpose52To25)} : Set (Mat52 F2))) := by
  let α : Mat52 F2 →ₗ[F2] F2 := β.comp transpose52To25
  have hα : α ≠ 0 := by
    intro h0
    apply hβ
    apply LinearMap.ext
    intro M
    have hval := congrArg (fun g : Mat52 F2 →ₗ[F2] F2 => g Mᵀ) h0
    change α (Mᵀ) = (0 : Mat52 F2 →ₗ[F2] F2) (Mᵀ) at hval
    change β (transpose52To25 Mᵀ) = 0 at hval
    change β M = 0
    simpa only [transpose52To25, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.transpose_transpose] using hval
  let w : Mat52 F2 := dualMat α
  have hwne : w ≠ 0 := by
    intro h0
    exact hα ((dualMat_eq_zero_iff α).mp h0)
  have hzeroV : ∀ Y : Mat2 F2, α (V * Yᵀ) = 0 := by
    intro Y
    change β ((V * Yᵀ)ᵀ) = 0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hzero Y
  have hcols := (forall_mul_transpose_eval_zero_iff α V).mp hzeroV
  have horth_gen : ∀ k : Fin 2, orthCol w (V.col k) := by
    intro k j
    change ∑ i : Fin 5, V i k * w i j = 0
    exact hcols k j
  have horth_span : ∀ l ∈ Submodule.span F2 (Set.range V.col), orthCol w l := by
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
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx j, ihy j, add_zero]
    | smul a x hx ih =>
        intro j
        change (∑ i : Fin 5, (a • x) i * w i j) = 0
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, ih j, mul_zero]
  have hrowspan := rowPlane_eq_span_range_col U V hU C hC
  have hRorth : ∀ l ∈ rowPlane C, orthCol w l := by
    rw [hrowspan]
    exact horth_span
  have hRplane : IsPlane2 (rowPlane C) := by
    unfold IsPlane2
    rw [hrowspan, Matrix.finrank_span_range_col, hV]
  exact ⟨hRplane, w, Submodule.subset_span (Set.mem_singleton _), hwne, hRorth⟩

/-- If a column of `w` lies in a plane `Q`, then the bad planes of the line
spanned by `w` are contained in `BVec Q`. -/
lemma BMat_singleton_subset_BVec_of_col_mem
    (w : Mat52 F2) (hw : w ≠ 0) {a b : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (j : Fin 2) (hvne : (fun i : Fin 5 => w i j) ≠ 0)
    (hvmem : (fun i : Fin 5 => w i j) ∈
      Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) :
    BMat (Submodule.span F2 ({w} : Set (Mat52 F2))) ⊆
      BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) := by
  intro L hL
  rcases hL with ⟨hLplane, w', hw'mem, hw'ne, horth⟩
  have hw'eq : w' = w := by
    rcases Submodule.mem_span_singleton.mp hw'mem with ⟨c, hc⟩
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      exact absurd hc.symm hw'ne
    · rw [one_smul] at hc
      exact hc.symm
  subst w'
  refine ⟨hLplane, (fun i : Fin 5 => w i j), hvmem, hvne, ?_⟩
  intro l hl
  rw [mem_vecPerp]
  have ho := horth l hl j
  change (∑ i : Fin 5, l i * w i j) = 0 at ho
  unfold dot
  rw [← ho]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

/-- Any nonzero vector other than `vecOfNat 1` is contained in one of the fixed
covering planes `degPlaneA i, degPlaneB i` with `1 ≤ i < 13`. -/
lemma exists_cover_index_of_vec {v : V5} (hv0 : v ≠ 0) (hve : v ≠ vecOfNat 1) :
    ∃ i : Nat, 1 ≤ i ∧ i < 13 ∧
      v ∈ Submodule.span F2
        ({vecOfNat (degPlaneA i), vecOfNat (degPlaneB i)} : Set V5) := by
  rcases vecOfNat_surj_lt v with ⟨n, hn32, hnv⟩
  have hn0 : n ≠ 0 := by
    intro h0
    apply hv0
    rw [← hnv, h0, vecOfNat_zero]
  have hn1 : n ≠ 1 := by
    intro h1
    apply hve
    rw [← hnv, h1]
  have h2 : 2 ≤ n := two_le_of_ne_zero_ne_one hn0 hn1
  rcases cover_vector_mem h2 hn32 with ⟨i, hi1, hi13, hmem⟩
  rw [← hnv]
  exact ⟨i, hi1, hi13, hmem⟩

/-- A nonzero matrix `w : M_{5×2}` supplies a fixed covering plane containing
one of its nonzero columns. -/
lemma exists_plane_for_mat52 (w : Mat52 F2) (hw : w ≠ 0) :
    (∀ j : Fin 2, (fun r : Fin 5 => w r j) = 0 ∨
      (fun r : Fin 5 => w r j) = vecOfNat 1) ∨
    (∃ i : Nat, 1 ≤ i ∧ i < 13 ∧ ∃ j : Fin 2,
      (fun r : Fin 5 => w r j) ≠ 0 ∧
      (fun r : Fin 5 => w r j) ≠ vecOfNat 1 ∧
      (fun r : Fin 5 => w r j) ∈ Submodule.span F2
        ({vecOfNat (degPlaneA i), vecOfNat (degPlaneB i)} : Set V5)) := by
  by_cases hsp : ∀ j : Fin 2, (fun r : Fin 5 => w r j) = 0 ∨
      (fun r : Fin 5 => w r j) = vecOfNat 1
  · exact Or.inl hsp
  · right
    rw [not_forall] at hsp
    rcases hsp with ⟨j, hj⟩
    rw [not_or] at hj
    rcases hj with ⟨hj0, hj1⟩
    rcases exists_cover_index_of_vec hj0 hj1 with ⟨k, hk1, hk13, hmem⟩
    exact ⟨k, hk1, hk13, j, hj0, hj1, hmem⟩

/-- A linear functional which vanishes on a spanning set is zero. -/
lemma exists_mem_ne_zero_of_span_top {M : Type*} [AddCommGroup M] [Module F2 M]
    {S : Set M} (hspan : Submodule.span F2 S = ⊤)
    (ψ : M →ₗ[F2] F2) (hψ : ψ ≠ 0) :
    ∃ C ∈ S, ψ C ≠ 0 := by
  by_contra h
  apply hψ
  apply LinearMap.ext
  intro C
  have hC : C ∈ Submodule.span F2 S := by
    rw [hspan]; trivial
  have hzero : ∀ D ∈ Submodule.span F2 S, ψ D = 0 := by
    intro D hD
    induction hD using Submodule.span_induction with
    | mem x hx =>
        by_contra hne
        exact h ⟨x, hx, hne⟩
    | zero => exact map_zero ψ
    | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, add_zero]
    | smul a x hx ih => rw [map_smul, ih, smul_zero]
  rw [hzero C hC, LinearMap.zero_apply]

/-- Four block projections of a `7 × 7` matrix. -/
def blockTL (M : Mat7 F2) : Mat5 F2 := fun i j => M (fin5to7 i) (fin5to7 j)
def blockTR (M : Mat7 F2) : Mat52 F2 := fun i j => M (fin5to7 i) (fin2to7 j)
def blockBL (M : Mat7 F2) : Mat25 F2 := fun i j => M (fin2to7 i) (fin5to7 j)
def blockBR (M : Mat7 F2) : Mat2 F2 := fun i j => M (fin2to7 i) (fin2to7 j)

lemma eq_blockMat_of_blocks (M : Mat7 F2) :
    M = blockMat (blockTL M) (blockTR M) (blockBL M) (blockBR M) := by
  ext i j
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := Fin.ext rfl
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_11, blockTL]
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := Fin.ext rfl
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_12, blockTR]
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_21, blockBL]
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_22, blockBR]

lemma borderU_eq_blocks (B : borderU F2) :
    B.1 = blockMat 0 (blockTR B.1) (blockBL B.1) (blockBR B.1) := by
  calc B.1 = blockMat (blockTL B.1) (blockTR B.1) (blockBL B.1) (blockBR B.1) :=
        eq_blockMat_of_blocks B.1
    _ = blockMat 0 (blockTR B.1) (blockBL B.1) (blockBR B.1) := by
        have hTL : blockTL B.1 = 0 := B.2
        rw [hTL]

lemma factor_of_finrank_range_le_one_general
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (f : Mat2 F2 →ₗ[F2] V)
    (hf : Module.finrank F2 (LinearMap.range f) ≤ 1) :
    f = 0 ∨ ∃ (v : V) (ℓ : Mat2 F2 →ₗ[F2] F2),
      v ≠ 0 ∧ ℓ ≠ 0 ∧ ∀ Y : Mat2 F2, f Y = ℓ Y • v := by
  by_cases hzero : f = 0
  · exact Or.inl hzero
  right
  have hex : ∃ Y : Mat2 F2, f Y ≠ 0 := by
    by_contra h
    apply hzero
    apply LinearMap.ext
    intro Y
    by_contra hY
    exact h ⟨Y, hY⟩
  rcases hex with ⟨Y0, hY0⟩
  let v : V := f Y0
  have hv : v ≠ 0 := hY0
  have hspan_le : Submodule.span F2 ({v} : Set V) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨Y0, rfl⟩
  have hfin_span : Module.finrank F2 (Submodule.span F2 ({v} : Set V)) = 1 := by
    have hsp : Submodule.span F2 ({v} : Set V) = F2 ∙ v := rfl
    rw [hsp]
    exact finrank_span_singleton hv
  have hfin_range : Module.finrank F2 (LinearMap.range f) = 1 := by
    have hle := Submodule.finrank_mono hspan_le
    rw [hfin_span] at hle
    exact le_antisymm hf hle
  have hspan_eq : Submodule.span F2 ({v} : Set V) = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, hfin_range])
  obtain ⟨φ, hφv⟩ := Module.Projective.exists_dual_eq_one F2 hv
  let ℓ : Mat2 F2 →ₗ[F2] F2 := φ.comp f
  have hℓne : ℓ ≠ 0 := by
    intro hℓ0
    have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Y0) hℓ0
    change ℓ Y0 = (0 : Mat2 F2 →ₗ[F2] F2) Y0 at hval
    change φ (f Y0) = 0 at hval
    rw [hφv] at hval
    exact f2_zero_ne_one hval.symm
  refine ⟨v, ℓ, hv, hℓne, ?_⟩
  intro Y
  have hmem : f Y ∈ Submodule.span F2 ({v} : Set V) := by
    rw [hspan_eq]
    exact ⟨Y, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have hφa : ℓ Y = a := by
    change φ (f Y) = a
    rw [← ha]
    simp only [map_smul, hφv, smul_eq_mul, mul_one]
  rw [hφa, ← ha]


lemma degCertAt_parts {i j : Nat} (hi : i < 13) (hj : j < 13)
    (hnot : ¬ (i = 0 ∧ j = 0)) :
    (degCertAt i j).1 = degPlaneA i ∧
    (degCertAt i j).2.1 = degPlaneB i ∧
    (degCertAt i j).2.2.1 = degPlaneA j ∧
    (degCertAt i j).2.2.2.1 = degPlaneB j := by
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hnot
    | exact ⟨rfl, rfl, rfl, rfl⟩

lemma span_bothGood_of_certAt {i j : Nat} (hi : i < 13) (hj : j < 13)
    (hnot : ¬ (i = 0 ∧ j = 0)) :
    Submodule.span F2
      (BothGood (degPlaneA i) (degPlaneB i) (degPlaneA j) (degPlaneB j)) = ⊤ := by
  have hp := degCertAt_parts hi hj hnot
  rcases hp with ⟨h1, h2, h3, h4⟩
  have hok := degCertAt_ok hi hj hnot
  unfold degEntryOK at hok
  simp only [Bool.and_eq_true, propBool_true] at hok
  rcases hok with ⟨hok, hrow⟩
  rcases hok with ⟨hok, hcol⟩
  rcases hok with ⟨hok, hdec⟩
  rcases hok with ⟨hok, hcd⟩
  rcases hok with ⟨hok, hab⟩
  rcases hok with ⟨hok, hd0⟩
  rcases hok with ⟨hok, hc0⟩
  rcases hok with ⟨hok, hb0⟩
  rcases hok with ⟨hok, ha0⟩
  rcases hok with ⟨hok, hd32⟩
  rcases hok with ⟨hok, hc32⟩
  rcases hok with ⟨ha32, hb32⟩
  have hspan := span_bothGood_of_decomp ha32 hb32 ha0 hb0 hab hc32 hd32 hc0 hd0 hcd
    hdec hcol hrow
  rw [h1, h2, h3, h4] at hspan
  exact hspan
/-- The target subspace `W = φ(borderU)`. -/
noncomputable def Wborder (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) : Submodule F2 (Fin 3 → F2) :=
  LinearMap.range (φ.comp borderInVmon)

noncomputable def embAtoW (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Mat52 F2 →ₗ[F2] Wborder φ :=
  LinearMap.codRestrict (Wborder φ) (φ.comp (embAInV F2))
    (fun A => by
      refine ⟨⟨blockMat 0 A 0 0, blockMat_zero_mem_borderU A 0 0⟩, ?_⟩
      apply congrArg φ
      apply Subtype.ext
      rfl)

noncomputable def embBtoW (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Mat25 F2 →ₗ[F2] Wborder φ :=
  LinearMap.codRestrict (Wborder φ) (φ.comp (embBInV F2))
    (fun B => by
      refine ⟨⟨blockMat 0 0 B 0, blockMat_zero_mem_borderU 0 B 0⟩, ?_⟩
      apply congrArg φ
      apply Subtype.ext
      rfl)

noncomputable def embDtoW (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Mat2 F2 →ₗ[F2] Wborder φ :=
  LinearMap.codRestrict (Wborder φ) (φ.comp (embDInV F2))
    (fun D => by
      refine ⟨⟨blockMat 0 0 0 D, blockMat_zero_mem_borderU 0 0 D⟩, ?_⟩
      apply congrArg φ
      apply Subtype.ext
      rfl)

noncomputable def mulLeftMat (U : Mat52 F2) : Mat2 F2 →ₗ[F2] Mat52 F2 where
  toFun Y := U * Y
  map_add' Y Z := by rw [Matrix.mul_add]
  map_smul' a Y := by rw [Matrix.mul_smul, RingHom.id_apply]

noncomputable def mulRightTransposeMat (V : Mat52 F2) : Mat2 F2 →ₗ[F2] Mat25 F2 where
  toFun X := X * Vᵀ
  map_add' X Z := by rw [Matrix.add_mul]
  map_smul' a X := by rw [Matrix.smul_mul, RingHom.id_apply]

noncomputable def cplL (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (U : Mat52 F2) :
    Mat2 F2 →ₗ[F2] Wborder φ :=
  (embAtoW φ).comp (mulLeftMat U)

noncomputable def cplM (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (V : Mat52 F2) :
    Mat2 F2 →ₗ[F2] Wborder φ :=
  (embBtoW φ).comp (mulRightTransposeMat V)

noncomputable def cplD (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Mat2 F2 →ₗ[F2] Wborder φ :=
  embDtoW φ

lemma cplL_apply (φ) (U) (Y) :
    ((cplL φ U Y : Wborder φ) : Fin 3 → F2) = φ (embAInV F2 (U * Y)) := rfl
lemma cplM_apply (φ) (V) (X) :
    ((cplM φ V X : Wborder φ) : Fin 3 → F2) = φ (embBInV F2 (X * Vᵀ)) := rfl
lemma cplD_apply (φ) (Z) :
    ((cplD φ Z : Wborder φ) : Fin 3 → F2) = φ (embDInV F2 Z) := rfl

/-- Construction of a rank-at-most-two point from a rank-two top-left block
whose completion image spans the target plane. -/
theorem fibre_point_of_rank2_C
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hWdim : Module.finrank F2 (Wborder φ) = 2)
    (q : (Fin 3 → F2) →ₗ[F2] F2)
    (hqker : LinearMap.ker q = Wborder φ) (hqb : q b = 1)
    (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hψ : q (φ (kspaceInVmon C)) = 1)
    (U V : Mat52 F2) (hC : C.1 = U * Vᵀ)
    (hU : U.rank = 2) (hV : V.rank = 2)
    (hLr : Module.finrank F2 (LinearMap.range (cplL φ U)) ≤ 1)
    (hMr : Module.finrank F2 (LinearMap.range (cplM φ V)) ≤ 1)
    (hspan : LinearMap.range (cplL φ U) ⊔
      LinearMap.range (cplM φ V) ⊔ LinearMap.range (cplD φ) = ⊤) :
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2 := by
  let dW : Wborder φ :=
    ⟨b - φ (kspaceInVmon C), by
      change b - φ (kspaceInVmon C) ∈ Wborder φ
      rw [← hqker, LinearMap.mem_ker]
      rw [map_sub, hqb, hψ, sub_self]⟩
  rcases completion_surj_of_finrank_two hWdim (cplL φ U) (cplM φ V) (cplD φ)
      hLr hMr hspan dW with ⟨X, Y, hXY⟩
  rcases exists_mat52_mul_of_rank_two_right V hV Y with ⟨Φ, hVΦ⟩
  rcases exists_mat25_mul_of_rank_two_left U hU X with ⟨Ψ, hΨU⟩
  let A : Mat52 F2 := U * Y
  let B : Mat25 F2 := X * Vᵀ
  let Dm : Mat2 F2 := X * Y
  let z : Vmon F2 := kspaceInVmon C + borderCombinedInV A B Dm
  have hφeq : φ z = b := by
    have hsum : ((cplL φ U Y + cplM φ V X + cplD φ (X * Y) :
        Wborder φ) : Fin 3 → F2) = b - φ (kspaceInVmon C) := by
      have := congrArg Subtype.val hXY
      exact this
    have hsum' : φ (embAInV F2 A) + φ (embBInV F2 B) +
        φ (embDInV F2 Dm) = b - φ (kspaceInVmon C) := by
      simpa only [A, B, Dm, cplL_apply, cplM_apply, cplD_apply, Submodule.coe_add,
        Pi.add_apply] using hsum
    have hzval : z = kspaceInVmon C + embAInV F2 A + embBInV F2 B + embDInV F2 Dm := by
      unfold z borderCombinedInV
      abel
    calc
      φ z = φ (kspaceInVmon C + embAInV F2 A + embBInV F2 B + embDInV F2 Dm) := by rw [hzval]
      _ = φ (kspaceInVmon C) + φ (embAInV F2 A) + φ (embBInV F2 B) +
            φ (embDInV F2 Dm) := by simp only [map_add]
      _ = φ (kspaceInVmon C) + (φ (embAInV F2 A) + φ (embBInV F2 B) +
            φ (embDInV F2 Dm)) := by abel
      _ = φ (kspaceInVmon C) + (b - φ (kspaceInVmon C)) := by rw [hsum']
      _ = b := by abel
  have hzrank : z.1.rank ≤ 2 := by
    have hblock : z.1 = blockMat C.1 A B Dm := by
      change (kspaceInVmon C + borderCombinedInV A B Dm).1 = blockMat C.1 A B Dm
      rw [Submodule.coe_add, borderCombinedInV_val, kspaceInVmon_apply_val]
      exact (blockMat_eq_emb5_add C.1 A B Dm).symm
    have hcomp : blockMat C.1 A B Dm = completionMat C.1 Φ Ψ := by
      unfold completionMat
      have h1 : C.1 * Φ = A := by
        rw [hC, Matrix.mul_assoc, hVΦ]
      have h2 : Ψ * C.1 = B := by
        rw [hC, ← Matrix.mul_assoc, hΨU]
      have h3 : Ψ * A = Dm := by
        change Ψ * (U * Y) = X * Y
        rw [← Matrix.mul_assoc, hΨU]
      rw [h1, h2, h3]
    have hrankle := rank_completionMat_le C.1 Φ Ψ
    rw [← hcomp, ← hblock] at hrankle
    exact le_trans hrankle (le_of_eq hCrank)
  exact ⟨z, hφeq, hzrank⟩

lemma range_embAtoW_map (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    (LinearMap.range (embAtoW φ)).map (Wborder φ).subtype =
      LinearMap.range (φ.comp (embAInV F2)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨embAtoW φ A, ⟨A, rfl⟩, rfl⟩

lemma range_embBtoW_map (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    (LinearMap.range (embBtoW φ)).map (Wborder φ).subtype =
      LinearMap.range (φ.comp (embBInV F2)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨B, rfl⟩, rfl⟩
    exact ⟨B, rfl⟩
  · rintro ⟨B, rfl⟩
    exact ⟨embBtoW φ B, ⟨B, rfl⟩, rfl⟩

lemma finrank_range_embAtoW (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Module.finrank F2 (LinearMap.range (embAtoW φ)) =
      Module.finrank F2 (LinearMap.range (φ.comp (embAInV F2))) := by
  rw [← range_embAtoW_map φ]
  exact (Submodule.finrank_map_subtype_eq (Wborder φ) (LinearMap.range (embAtoW φ))).symm

lemma finrank_range_embBtoW (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Module.finrank F2 (LinearMap.range (embBtoW φ)) =
      Module.finrank F2 (LinearMap.range (φ.comp (embBInV F2))) := by
  rw [← range_embBtoW_map φ]
  exact (Submodule.finrank_map_subtype_eq (Wborder φ) (LinearMap.range (embBtoW φ))).symm

lemma range_cplL_le (φ) (U) :
    LinearMap.range (cplL φ U) ≤ LinearMap.range (embAtoW φ) := by
  intro x hx
  rcases hx with ⟨Y, rfl⟩
  exact ⟨U * Y, rfl⟩

lemma range_cplM_le (φ) (V) :
    LinearMap.range (cplM φ V) ≤ LinearMap.range (embBtoW φ) := by
  intro x hx
  rcases hx with ⟨X, rfl⟩
  exact ⟨X * Vᵀ, rfl⟩

lemma exists_apply_one_general {M : Type*} [AddCommGroup M] [Module F2 M]
    (f : M →ₗ[F2] F2) (hf : f ≠ 0) : ∃ x : M, f x = 1 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro x
  have hne : f x ≠ 1 := fun h1 => h ⟨x, h1⟩
  rcases f2_eq_zero_or_one (f x) with h0 | h1
  · exact h0
  · exact absurd h1 hne

lemma range_cplL_eq_of_not_BMat
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ) (hspanU : Submodule.span F2 (Set.range U.col) = colPlane C)
    (vA : Fin 3 → F2) (hva : vA ≠ 0) (α : Mat52 F2 →ₗ[F2] F2) (hα : α ≠ 0)
    (hfac : ∀ M : Mat52 F2, φ (embAInV F2 M) = α M • vA)
    (hnot : colPlane C ∉ BMat (Submodule.span F2 ({dualMat α} : Set (Mat52 F2)))) :
    LinearMap.range (cplL φ U) = LinearMap.range (embAtoW φ) := by
  have hwne : dualMat α ≠ 0 := by
    intro h0; exact hα ((dualMat_eq_zero_iff α).mp h0)
  have hex : ∃ Y : Mat2 F2, cplL φ U Y ≠ 0 := by
    by_contra h
    have hzero : ∀ Y : Mat2 F2, α (U * Y) = 0 := by
      intro Y
      have hne : cplL φ U Y = 0 := by
        by_contra hne; exact h ⟨Y, hne⟩
      have hval := congrArg Subtype.val hne
      change φ (embAInV F2 (U * Y)) = 0 at hval
      rw [hfac] at hval
      rcases smul_eq_zero.mp hval with hα0 | hv0
      · exact hα0
      · exact absurd hv0 hva
    have hbad := colPlane_mem_BMat_of_forall_eval_zero α hα U V C hCrank hC hspanU hzero
    exact hnot hbad
  rcases hex with ⟨Y, hYne⟩
  have hle := range_cplL_le φ U
  have hfin_emb : Module.finrank F2 (LinearMap.range (embAtoW φ)) = 1 := by
    rw [finrank_range_embAtoW]
    have hrange : LinearMap.range (φ.comp (embAInV F2)) =
        Submodule.span F2 ({vA} : Set (Fin 3 → F2)) := by
      apply le_antisymm
      · intro x hx
        rcases hx with ⟨M, rfl⟩
        change φ (embAInV F2 M) ∈ Submodule.span F2 ({vA} : Set (Fin 3 → F2))
        rw [hfac]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        rcases exists_apply_one_general α hα with ⟨M0, hM0⟩
        refine ⟨M0, ?_⟩
        change φ (embAInV F2 M0) = vA
        rw [hfac M0, hM0, one_smul]
    rw [hrange]
    exact finrank_span_singleton hva
  have hfin_le : Module.finrank F2 (LinearMap.range (cplL φ U)) ≤ 1 := by
    rw [← hfin_emb]
    exact Submodule.finrank_mono hle
  have hpos : 1 ≤ Module.finrank F2 (LinearMap.range (cplL φ U)) := by
    have hspan_le : Submodule.span F2 ({cplL φ U Y} : Set (Wborder φ)) ≤
        LinearMap.range (cplL φ U) := by
      rw [Submodule.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨Y, rfl⟩
    have h1 := Submodule.finrank_mono hspan_le
    have hsp : Submodule.span F2 ({cplL φ U Y} : Set (Wborder φ)) = F2 ∙ (cplL φ U Y) := rfl
    rw [hsp, finrank_span_singleton hYne] at h1
    exact h1
  have hfin_eq : Module.finrank F2 (LinearMap.range (cplL φ U)) =
      Module.finrank F2 (LinearMap.range (embAtoW φ)) := by
    rw [hfin_emb]
    exact le_antisymm hfin_le hpos
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq


lemma range_cplL_eq_of_good
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ) (hspanU : Submodule.span F2 (Set.range U.col) = colPlane C)
    (vA : Fin 3 → F2) (hva : vA ≠ 0) (α : Mat52 F2 →ₗ[F2] F2) (hα : α ≠ 0)
    (hfac : ∀ M : Mat52 F2, φ (embAInV F2 M) = α M • vA)
    {a b : Nat} (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b)
    (hcolGood : colPlane C ∉ BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)))
    (hBMat : BMat (Submodule.span F2 ({dualMat α} : Set (Mat52 F2))) ⊆
      BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5))) :
    LinearMap.range (cplL φ U) = LinearMap.range (embAtoW φ) :=
  range_cplL_eq_of_not_BMat φ U V C hCrank hC hspanU vA hva α hα hfac
    (fun hbad => hcolGood (hBMat hbad))

lemma range_cplM_eq_of_not_BMat
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ) (hU : U.rank = 2)
    (vB : Fin 3 → F2) (hvb : vB ≠ 0) (β : Mat25 F2 →ₗ[F2] F2) (hβ : β ≠ 0)
    (hfac : ∀ M : Mat25 F2, φ (embBInV F2 M) = β M • vB)
    (hnot : rowPlane C ∉
      BMat (Submodule.span F2 ({dualMat (β.comp transpose52To25)} : Set (Mat52 F2)))) :
    LinearMap.range (cplM φ V) = LinearMap.range (embBtoW φ) := by
  let α : Mat52 F2 →ₗ[F2] F2 := β.comp transpose52To25
  have hα : α ≠ 0 := by
    intro h0
    apply hβ
    apply LinearMap.ext
    intro M
    have hval := congrArg (fun g : Mat52 F2 →ₗ[F2] F2 => g Mᵀ) h0
    change α (Mᵀ) = (0 : Mat52 F2 →ₗ[F2] F2) (Mᵀ) at hval
    change β (transpose52To25 Mᵀ) = 0 at hval
    change β M = 0
    simpa only [transpose52To25, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.transpose_transpose] using hval
  have hex : ∃ X : Mat2 F2, cplM φ V X ≠ 0 := by
    by_contra h
    have hzero : ∀ X : Mat2 F2, β (X * Vᵀ) = 0 := by
      intro X
      have hne : cplM φ V X = 0 := by
        by_contra hne; exact h ⟨X, hne⟩
      have hval := congrArg Subtype.val hne
      change φ (embBInV F2 (X * Vᵀ)) = 0 at hval
      rw [hfac] at hval
      rcases smul_eq_zero.mp hval with hβ0 | hv0
      · exact hβ0
      · exact absurd hv0 hvb
    have hbad := rowPlane_mem_BMat_of_forall_eval_zero β hβ U V hU
      (by
        -- derive V.rank = 2 from C = U Vᵀ and C.rank = 2
        have hle : (U * Vᵀ).rank ≤ V.rank := by
          rw [← Matrix.rank_transpose V]
          exact Matrix.rank_mul_le_right U Vᵀ
        have hge : 2 ≤ V.rank := by
          rw [← hC] at hle
          rw [hCrank] at hle
          exact hle
        exact le_antisymm (Matrix.rank_le_width V) hge)
      C hCrank hC hzero
    exact hnot hbad
  rcases hex with ⟨X, hXne⟩
  have hle := range_cplM_le φ V
  have hfin_emb : Module.finrank F2 (LinearMap.range (embBtoW φ)) = 1 := by
    rw [finrank_range_embBtoW]
    have hrange : LinearMap.range (φ.comp (embBInV F2)) =
        Submodule.span F2 ({vB} : Set (Fin 3 → F2)) := by
      apply le_antisymm
      · intro x hx
        rcases hx with ⟨M, rfl⟩
        change φ (embBInV F2 M) ∈ Submodule.span F2 ({vB} : Set (Fin 3 → F2))
        rw [hfac]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        rcases exists_apply_one_general β hβ with ⟨M0, hM0⟩
        refine ⟨M0, ?_⟩
        change φ (embBInV F2 M0) = vB
        rw [hfac M0, hM0, one_smul]
    rw [hrange]
    exact finrank_span_singleton hvb
  have hfin_le : Module.finrank F2 (LinearMap.range (cplM φ V)) ≤ 1 := by
    rw [← hfin_emb]
    exact Submodule.finrank_mono hle
  have hpos : 1 ≤ Module.finrank F2 (LinearMap.range (cplM φ V)) := by
    have hspan_le : Submodule.span F2 ({cplM φ V X} : Set (Wborder φ)) ≤
        LinearMap.range (cplM φ V) := by
      rw [Submodule.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨X, rfl⟩
    have h1 := Submodule.finrank_mono hspan_le
    have hsp : Submodule.span F2 ({cplM φ V X} : Set (Wborder φ)) = F2 ∙ (cplM φ V X) := rfl
    rw [hsp, finrank_span_singleton hXne] at h1
    exact h1
  have hfin_eq : Module.finrank F2 (LinearMap.range (cplM φ V)) =
      Module.finrank F2 (LinearMap.range (embBtoW φ)) := by
    rw [hfin_emb]
    exact le_antisymm hfin_le hpos
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq


lemma range_cplM_eq_of_good
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (U V : Mat52 F2) (C : KSpace F2) (hCrank : C.1.rank = 2)
    (hC : C.1 = U * Vᵀ) (hU : U.rank = 2)
    (vB : Fin 3 → F2) (hvb : vB ≠ 0) (β : Mat25 F2 →ₗ[F2] F2) (hβ : β ≠ 0)
    (hfac : ∀ M : Mat25 F2, φ (embBInV F2 M) = β M • vB)
    {c d : Nat} (hc : c < 32) (hd : d < 32) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hcd : c ≠ d)
    (hrowGood : rowPlane C ∉ BVec (Submodule.span F2 ({vecOfNat c, vecOfNat d} : Set V5)))
    (hBMat : BMat (Submodule.span F2 ({dualMat (β.comp transpose52To25)} : Set (Mat52 F2))) ⊆
      BVec (Submodule.span F2 ({vecOfNat c, vecOfNat d} : Set V5))) :
    LinearMap.range (cplM φ V) = LinearMap.range (embBtoW φ) :=
  range_cplM_eq_of_not_BMat φ U V C hCrank hC hU vB hvb β hβ hfac
    (fun hbad => hrowGood (hBMat hbad))

lemma degPlane_valid {i : Nat} (hi : i < 13) :
    degPlaneA i < 32 ∧ degPlaneB i < 32 ∧
    degPlaneA i ≠ 0 ∧ degPlaneB i ≠ 0 ∧ degPlaneA i ≠ degPlaneB i := by
  interval_cases i <;> norm_num [degPlaneA, degPlaneB]

/-- For every nonzero `5 × 2` dual matrix `w`, choose one of the fixed planes
whose bad-plane set contains `BMat(span{w})`. The chosen index is `0` only when
the column span of `w` is contained in the line spanned by `vecOfNat 1`. -/
lemma exists_idx_BMat_subset (w : Mat52 F2) (hw : w ≠ 0) :
    ∃ i : Nat, i < 13 ∧
      (i = 0 → ∀ j : Fin 2, (fun r : Fin 5 => w r j) = 0 ∨
        (fun r : Fin 5 => w r j) = vecOfNat 1) ∧
      BMat (Submodule.span F2 ({w} : Set (Mat52 F2))) ⊆
        BVec (Submodule.span F2
          ({vecOfNat (degPlaneA i), vecOfNat (degPlaneB i)} : Set V5)) := by
  rcases exists_plane_for_mat52 w hw with hsp | ⟨k, hk1, hk13, j, hj0, hj1, hmem⟩
  · have hnz : ∃ j : Fin 2, (fun r : Fin 5 => w r j) ≠ 0 := by
      by_contra h
      apply hw
      ext r j
      by_contra hne
      have hcol0 : (fun r : Fin 5 => w r j) = 0 := by
        by_contra hc; exact h ⟨j, hc⟩
      exact hne (congrFun hcol0 r)
    rcases hnz with ⟨j, hjne⟩
    have hcol_e0 : (fun r : Fin 5 => w r j) = vecOfNat 1 := by
      rcases hsp j with h0 | h1
      · exact absurd h0 hjne
      · exact h1
    have hvalid0 := degPlane_valid (i := 0) (by norm_num)
    have hmem0 : (fun r : Fin 5 => w r j) ∈ Submodule.span F2
        ({vecOfNat (degPlaneA 0), vecOfNat (degPlaneB 0)} : Set V5) := by
      rw [hcol_e0]
      change vecOfNat 1 ∈ Submodule.span F2 ({vecOfNat 1, vecOfNat 2} : Set V5)
      exact Submodule.subset_span (Set.mem_insert _ _)
    refine ⟨0, by norm_num, ?_, ?_⟩
    · intro _; exact hsp
    · exact BMat_singleton_subset_BVec_of_col_mem w hw
        hvalid0.1 hvalid0.2.1 hvalid0.2.2.1 hvalid0.2.2.2.1 hvalid0.2.2.2.2
        j hjne hmem0
  · have hvalid := degPlane_valid hk13
    refine ⟨k, hk13, ?_, ?_⟩
    · intro hk0
      have hkne : k ≠ 0 := by
        intro h; rw [h] at hk1; exact absurd hk1 (by norm_num)
      exact absurd hk0 hkne
    · exact BMat_singleton_subset_BVec_of_col_mem w hw
        hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2
        j hj0 hmem

lemma colPlane_not_mem_BMat_of_firstRow
    (w : Mat52 F2) (hw : w ≠ 0)
    (hsp : ∀ j : Fin 2, (fun r : Fin 5 => w r j) = 0 ∨
      (fun r : Fin 5 => w r j) = vecOfNat 1)
    (C : KSpace F2) (hrow : ∃ j : Fin 5, C.1 0 j = 1) :
    colPlane C ∉ BMat (Submodule.span F2 ({w} : Set (Mat52 F2))) := by
  intro hmem
  rcases hmem with ⟨_, w', hw'mem, hw'ne, horth⟩
  have hw'eq : w' = w := by
    rcases Submodule.mem_span_singleton.mp hw'mem with ⟨c, hc⟩
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact absurd hc.symm hw'ne
    · rw [one_smul] at hc; exact hc.symm
  subst w'
  rcases hrow with ⟨j0, hj0⟩
  let l : V5 := fun i : Fin 5 => C.1 i j0
  have hlmem : l ∈ colPlane C := Submodule.subset_span ⟨j0, rfl⟩
  have hl0 : l 0 = 1 := hj0
  have hexcol : ∃ j : Fin 2, (fun r : Fin 5 => w r j) = vecOfNat 1 := by
    by_cases hcol0 : (fun r : Fin 5 => w r 0) ≠ 0
    · rcases hsp 0 with h0 | h1
      · exact absurd h0 hcol0
      · exact ⟨0, h1⟩
    · have hcol0zero : (fun r : Fin 5 => w r 0) = 0 := by
        by_contra hc; exact hcol0 hc
      have hcol1 : (fun r : Fin 5 => w r 1) ≠ 0 := by
        intro h1
        apply hw
        ext r j
        fin_cases j
        · exact congrFun hcol0zero r
        · exact congrFun h1 r
      rcases hsp 1 with h0 | h1
      · exact absurd h0 hcol1
      · exact ⟨1, h1⟩
  rcases hexcol with ⟨j, hj⟩
  have ho := horth l hlmem j
  change (∑ i : Fin 5, l i * w i j) = 0 at ho
  have hfun : (fun i : Fin 5 => w i j) = fun i => vecOfNat 1 i := by
    rw [hj]
  have hterm : ∀ i, l i * w i j = if i.val = 0 then l i else 0 := by
    intro i
    rw [show w i j = vecOfNat 1 i from congrFun hfun i]
    unfold vecOfNat
    change l i * bitF2 ((1 : Nat).testBit i.val) =
      if i.val = 0 then l i else 0
    cases hiv : i.val with
    | zero => simp only [hiv, testBit_one_zero, bitF2, if_true, mul_one]
    | succ k =>
        have hbit : (1 : Nat).testBit (Nat.succ k) = false := by
          have hnot : ¬ ((1 : Nat).testBit (Nat.succ k) = true) := by
            rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
            exact Nat.succ_ne_zero k
          cases hb : (1 : Nat).testBit (Nat.succ k)
          · rfl
          · exact absurd hb hnot
        simp only [hiv, hbit, bitF2, Bool.false_eq_true, ite_false, mul_zero,
          Nat.succ_ne_zero]
  have hsum : (∑ i : Fin 5, l i * w i j) = l 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp only [Fin.val_zero, if_true]
    · intro i _ hi
      rw [if_neg]
      intro h; exact hi (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hl0] at ho
  exact f2_zero_ne_one ho.symm

lemma rowPlane_not_mem_BMat_of_firstCol
    (w : Mat52 F2) (hw : w ≠ 0)
    (hsp : ∀ j : Fin 2, (fun r : Fin 5 => w r j) = 0 ∨
      (fun r : Fin 5 => w r j) = vecOfNat 1)
    (C : KSpace F2) (hcol : ∃ i : Fin 5, C.1 i 0 = 1) :
    rowPlane C ∉ BMat (Submodule.span F2 ({w} : Set (Mat52 F2))) := by
  intro hmem
  rcases hmem with ⟨_, w', hw'mem, hw'ne, horth⟩
  have hw'eq : w' = w := by
    rcases Submodule.mem_span_singleton.mp hw'mem with ⟨c, hc⟩
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact absurd hc.symm hw'ne
    · rw [one_smul] at hc; exact hc.symm
  subst w'
  rcases hcol with ⟨i0, hi0⟩
  let r : V5 := fun j : Fin 5 => C.1 i0 j
  have hrmem : r ∈ rowPlane C := Submodule.subset_span ⟨i0, rfl⟩
  have hr0 : r 0 = 1 := hi0
  have hexcol : ∃ j : Fin 2, (fun i : Fin 5 => w i j) = vecOfNat 1 := by
    by_cases hcol0 : (fun i : Fin 5 => w i 0) ≠ 0
    · rcases hsp 0 with h0 | h1
      · exact absurd h0 hcol0
      · exact ⟨0, h1⟩
    · have hcol0zero : (fun i : Fin 5 => w i 0) = 0 := by
        by_contra hc; exact hcol0 hc
      have hcol1 : (fun i : Fin 5 => w i 1) ≠ 0 := by
        intro h1
        apply hw
        ext i j
        fin_cases j
        · exact congrFun hcol0zero i
        · exact congrFun h1 i
      rcases hsp 1 with h0 | h1
      · exact absurd h0 hcol1
      · exact ⟨1, h1⟩
  rcases hexcol with ⟨j, hj⟩
  have ho := horth r hrmem j
  change (∑ i : Fin 5, r i * w i j) = 0 at ho
  have hwj : ∀ i, w i j = vecOfNat 1 i := fun i => congrFun hj i
  have hterm : ∀ i : Fin 5, r i * w i j = if i.val = 0 then r i else 0 := by
    intro i
    rw [hwj i]
    unfold vecOfNat
    change r i * bitF2 ((1 : Nat).testBit i.val) =
      if i.val = 0 then r i else 0
    cases hiv : i.val with
    | zero => simp only [hiv, testBit_one_zero, bitF2, if_true, mul_one]
    | succ k =>
        have hbit : (1 : Nat).testBit (Nat.succ k) = false := by
          have hnot : ¬ ((1 : Nat).testBit (Nat.succ k) = true) := by
            rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
            exact Nat.succ_ne_zero k
          cases hb : (1 : Nat).testBit (Nat.succ k)
          · rfl
          · exact absurd hb hnot
        simp only [hiv, hbit, bitF2, Bool.false_eq_true, ite_false, mul_zero,
          Nat.succ_ne_zero]
  have hsum : (∑ i : Fin 5, r i * w i j) = r 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp only [Fin.val_zero, if_true]
    · intro i _ hi
      rw [if_neg]
      intro h; exact hi (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hr0] at ho
  exact f2_zero_ne_one ho.symm

lemma range_cplL_eq_top_of_comp_zero (φ) (U)
    (hzero : φ.comp (embAInV F2) = 0) :
    LinearMap.range (cplL φ U) = LinearMap.range (embAtoW φ) := by
  have hemb : embAtoW φ = 0 := by
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    have h := congrArg (fun g : Mat52 F2 →ₗ[F2] (Fin 3 → F2) => g A) hzero
    change φ (embAInV F2 A) = 0 at h
    change φ (embAInV F2 A) = (0 : Fin 3 → F2)
    exact h
  have hrE : LinearMap.range (embAtoW φ) = ⊥ := by
    rw [hemb, LinearMap.range_zero]
  have hrL : LinearMap.range (cplL φ U) = ⊥ := by
    simp only [cplL, hemb, LinearMap.zero_comp, LinearMap.range_zero]
  rw [hrE, hrL]

lemma range_cplM_eq_top_of_comp_zero (φ) (V)
    (hzero : φ.comp (embBInV F2) = 0) :
    LinearMap.range (cplM φ V) = LinearMap.range (embBtoW φ) := by
  have hemb : embBtoW φ = 0 := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    have h := congrArg (fun g : Mat25 F2 →ₗ[F2] (Fin 3 → F2) => g B) hzero
    change φ (embBInV F2 B) = 0 at h
    change φ (embBInV F2 B) = (0 : Fin 3 → F2)
    exact h
  have hrE : LinearMap.range (embBtoW φ) = ⊥ := by
    rw [hemb, LinearMap.range_zero]
  have hrM : LinearMap.range (cplM φ V) = ⊥ := by
    simp only [cplM, hemb, LinearMap.zero_comp, LinearMap.range_zero]
  rw [hrE, hrM]

lemma range_emb_toW_sup (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    LinearMap.range (embAtoW φ) ⊔ LinearMap.range (embBtoW φ) ⊔
      LinearMap.range (embDtoW φ) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  rcases x with ⟨y, hy⟩
  rcases hy with ⟨B, rfl⟩
  let A : Mat52 F2 := blockTR B.1
  let Bp : Mat25 F2 := blockBL B.1
  let D : Mat2 F2 := blockBR B.1
  have hB : borderInVmon B = borderCombinedInV A Bp D := by
    apply Subtype.ext
    simp only [borderInVmon_apply_val, borderCombinedInV_val]
    exact borderU_eq_blocks B
  have hsum : (⟨φ (borderInVmon B), ⟨B, rfl⟩⟩ : Wborder φ) =
      (embAtoW φ A + embBtoW φ Bp) + embDtoW φ D := by
    apply Subtype.ext
    change φ (borderInVmon B) =
      ((embAtoW φ A : Wborder φ) : Fin 3 → F2) +
        ((embBtoW φ Bp : Wborder φ) : Fin 3 → F2) +
        ((embDtoW φ D : Wborder φ) : Fin 3 → F2)
    rw [hB]
    have hbc : borderCombinedInV A Bp D =
        embAInV F2 A + embBInV F2 Bp + embDInV F2 D := by
      apply Subtype.ext
      simp only [Submodule.coe_add, borderCombinedInV_val,
        embAInV_val, embBInV_val, embDInV_val]
      exact blockMat_zero_decomp A Bp D
    rw [hbc]
    simp only [map_add]
    rfl
  change (⟨φ (borderInVmon B), ⟨B, rfl⟩⟩ : Wborder φ) ∈ _
  rw [hsum]
  have hA_mem : embAtoW φ A ∈ LinearMap.range (embAtoW φ) := ⟨A, rfl⟩
  have hB_mem : embBtoW φ Bp ∈ LinearMap.range (embBtoW φ) := ⟨Bp, rfl⟩
  have hD_mem : embDtoW φ D ∈ LinearMap.range (embDtoW φ) := ⟨D, rfl⟩
  have hAB : embAtoW φ A + embBtoW φ Bp ∈
      LinearMap.range (embAtoW φ) ⊔ LinearMap.range (embBtoW φ) :=
    Submodule.add_mem _ (Submodule.mem_sup_left hA_mem) (Submodule.mem_sup_right hB_mem)
  exact Submodule.add_mem _
    (Submodule.mem_sup_left hAB)
    (Submodule.mem_sup_right hD_mem)

lemma exists_coord3_eq_one (v : Fin 3 → F2) (hv : v ≠ 0) :
    ∃ j : Fin 3, v j = 1 := by
  rcases f2_eq_zero_or_one (v 0) with h0 | h0
  · rcases f2_eq_zero_or_one (v 1) with h1 | h1
    · rcases f2_eq_zero_or_one (v 2) with h2 | h2
      · apply absurd _ hv
        funext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

lemma factor_fin3_of_finrank_range_le_one
    {M : Type*} [AddCommGroup M] [Module F2 M]
    (f : M →ₗ[F2] (Fin 3 → F2))
    (hf : Module.finrank F2 (LinearMap.range f) ≤ 1) :
    f = 0 ∨ ∃ (v : Fin 3 → F2) (ℓ : M →ₗ[F2] F2),
      v ≠ 0 ∧ ℓ ≠ 0 ∧ ∀ Y, f Y = ℓ Y • v := by
  by_cases hzero : f = 0
  · exact Or.inl hzero
  right
  have hex : ∃ Y : M, f Y ≠ 0 := by
    by_contra h
    apply hzero
    apply LinearMap.ext
    intro Y
    by_contra hY
    exact h ⟨Y, hY⟩
  rcases hex with ⟨Y0, hY0⟩
  let v : Fin 3 → F2 := f Y0
  have hv : v ≠ 0 := hY0
  have hspan_le : Submodule.span F2 ({v} : Set (Fin 3 → F2)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨Y0, rfl⟩
  have hfin_span : Module.finrank F2 (Submodule.span F2 ({v} : Set (Fin 3 → F2))) = 1 := by
    have hsp : Submodule.span F2 ({v} : Set (Fin 3 → F2)) = F2 ∙ v := rfl
    rw [hsp]
    exact finrank_span_singleton hv
  have hfin_range : Module.finrank F2 (LinearMap.range f) = 1 := by
    have hle := Submodule.finrank_mono hspan_le
    rw [hfin_span] at hle
    exact le_antisymm hf hle
  have hspan_eq : Submodule.span F2 ({v} : Set (Fin 3 → F2)) = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, hfin_range])
  rcases exists_coord3_eq_one v hv with ⟨j, hj⟩
  let φ : (Fin 3 → F2) →ₗ[F2] F2 :=
    { toFun := fun x => x j
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }
  let ℓ : M →ₗ[F2] F2 := φ.comp f
  have hℓne : ℓ ≠ 0 := by
    intro hℓ0
    have hval := congrArg (fun g : M →ₗ[F2] F2 => g Y0) hℓ0
    change ℓ Y0 = (0 : M →ₗ[F2] F2) Y0 at hval
    change v j = 0 at hval
    rw [hj] at hval
    exact f2_zero_ne_one hval.symm
  refine ⟨v, ℓ, hv, hℓne, ?_⟩
  intro Y
  have hmem : f Y ∈ Submodule.span F2 ({v} : Set (Fin 3 → F2)) := by
    rw [hspan_eq]
    exact ⟨Y, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have hφa : ℓ Y = a := by
    change φ (f Y) = a
    rw [← ha]
    simp only [map_smul, show φ v = 1 from hj, smul_eq_mul, mul_one]
  rw [hφa, ← ha]

lemma exists_A_plan (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hA : Module.finrank F2 (LinearMap.range (φ.comp (embAInV F2))) ≤ 1) :
    ∃ iA : Nat, iA < 13 ∧
      ((φ.comp (embAInV F2) = 0 ∧ iA = 1) ∨
       ∃ (vA : Fin 3 → F2) (α : Mat52 F2 →ₗ[F2] F2),
         vA ≠ 0 ∧ α ≠ 0 ∧
         (∀ M : Mat52 F2, φ (embAInV F2 M) = α M • vA) ∧
         (iA = 0 → ∀ j : Fin 2, (fun r : Fin 5 => dualMat α r j) = 0 ∨
           (fun r : Fin 5 => dualMat α r j) = vecOfNat 1) ∧
         BMat (Submodule.span F2 ({dualMat α} : Set (Mat52 F2))) ⊆
           BVec (Submodule.span F2
             ({vecOfNat (degPlaneA iA), vecOfNat (degPlaneB iA)} : Set V5))) := by
  rcases factor_fin3_of_finrank_range_le_one (φ.comp (embAInV F2)) hA with
    hz | ⟨vA, α, hvA, hα, hfac⟩
  · refine ⟨1, by norm_num, Or.inl ⟨hz, rfl⟩⟩
  · have hfac' : ∀ M : Mat52 F2, φ (embAInV F2 M) = α M • vA := hfac
    have hw : dualMat α ≠ 0 := by
      intro h0; exact hα ((dualMat_eq_zero_iff α).mp h0)
    rcases exists_idx_BMat_subset (dualMat α) hw with ⟨i, hi, hsp, hsub⟩
    exact ⟨i, hi, Or.inr ⟨vA, α, hvA, hα, hfac', hsp, hsub⟩⟩

lemma exists_B_plan (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hB : Module.finrank F2 (LinearMap.range (φ.comp (embBInV F2))) ≤ 1) :
    ∃ iB : Nat, iB < 13 ∧
      ((φ.comp (embBInV F2) = 0 ∧ iB = 1) ∨
       ∃ (vB : Fin 3 → F2) (β : Mat25 F2 →ₗ[F2] F2),
         vB ≠ 0 ∧ β ≠ 0 ∧
         (∀ M : Mat25 F2, φ (embBInV F2 M) = β M • vB) ∧
         (iB = 0 → ∀ j : Fin 2,
           (fun r : Fin 5 => dualMat (β.comp transpose52To25) r j) = 0 ∨
           (fun r : Fin 5 => dualMat (β.comp transpose52To25) r j) = vecOfNat 1) ∧
         BMat (Submodule.span F2
             ({dualMat (β.comp transpose52To25)} : Set (Mat52 F2))) ⊆
           BVec (Submodule.span F2
             ({vecOfNat (degPlaneA iB), vecOfNat (degPlaneB iB)} : Set V5))) := by
  rcases factor_fin3_of_finrank_range_le_one (φ.comp (embBInV F2)) hB with
    hz | ⟨vB, β, hvB, hβ, hfac⟩
  · refine ⟨1, by norm_num, Or.inl ⟨hz, rfl⟩⟩
  · have hfac' : ∀ M : Mat25 F2, φ (embBInV F2 M) = β M • vB := hfac
    let γ : Mat52 F2 →ₗ[F2] F2 := β.comp transpose52To25
    have hγ : γ ≠ 0 := by
      intro h0
      apply hβ
      apply LinearMap.ext
      intro M
      have hval := congrArg (fun g : Mat52 F2 →ₗ[F2] F2 => g Mᵀ) h0
      change γ (Mᵀ) = (0 : Mat52 F2 →ₗ[F2] F2) (Mᵀ) at hval
      change β (transpose52To25 Mᵀ) = 0 at hval
      change β M = 0
      simpa only [transpose52To25, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.transpose_transpose] using hval
    have hw : dualMat γ ≠ 0 := by
      intro h0; exact hγ ((dualMat_eq_zero_iff γ).mp h0)
    rcases exists_idx_BMat_subset (dualMat γ) hw with ⟨i, hi, hsp, hsub⟩
    exact ⟨i, hi, Or.inr ⟨vB, β, hvB, hβ, hfac', hsp, hsub⟩⟩

lemma rank_U_of_factor (U V : Mat52 F2) (C : KSpace F2)
    (hCrank : C.1.rank = 2) (hC : C.1 = U * Vᵀ)
    (hspanU : Submodule.span F2 (Set.range U.col) = colPlane C) :
    U.rank = 2 := by
  calc
    U.rank = Module.finrank F2 (Submodule.span F2 (Set.range U.col)) :=
      (Matrix.finrank_span_range_col U).symm
    _ = Module.finrank F2 (colPlane C) := by rw [hspanU]
    _ = C.1.rank := finrank_colPlane_eq_rank C
    _ = 2 := hCrank

lemma rank_V_of_factor (U V : Mat52 F2) (C : KSpace F2)
    (hCrank : C.1.rank = 2) (hC : C.1 = U * Vᵀ) :
    V.rank = 2 := by
  have hle : (U * Vᵀ).rank ≤ V.rank := by
    rw [← Matrix.rank_transpose V]
    exact Matrix.rank_mul_le_right U Vᵀ
  have hge : 2 ≤ V.rank := by
    rw [← hC] at hle
    rw [hCrank] at hle
    exact hle
  exact le_antisymm (Matrix.rank_le_width V) hge

/-- Degenerate-block form of `prop:monomial-s2`: if both the top-right and
bottom-left border images have dimension at most one, the codimension-three
slice still meets the rank-at-most-two locus. -/
theorem monomial_s2_degenerate
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hWdim : Module.finrank F2 (Wborder φ) = 2)
    (hb : b ∉ Wborder φ)
    (hnonempty : ∃ z : Vmon F2, φ z = b)
    (hA : Module.finrank F2 (LinearMap.range (φ.comp (embAInV F2))) ≤ 1)
    (hB : Module.finrank F2 (LinearMap.range (φ.comp (embBInV F2))) ≤ 1) :
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2 := by
  rcases exists_functional_for_hyperplane (Wborder φ) b hWdim hb with
    ⟨q, hqb, hqW, hqker⟩
  let ψ : KSpace F2 →ₗ[F2] F2 := q.comp (φ.comp kspaceInVmon)
  have hψne : ψ ≠ 0 := by
    intro hψ0
    rcases hnonempty with ⟨z0, hz0⟩
    let C0 : KSpace F2 :=
      ⟨topLeftLin F2 z0.1, (mem_Vmon_iff z0.1).mp z0.2⟩
    let B0 : borderU F2 :=
      ⟨z0.1 - emb5 F2 C0.1, by
        show topLeftLin F2 (z0.1 - emb5 F2 C0.1) = 0
        rw [map_sub, topLeft_emb5]
        exact sub_self _⟩
    have hdecomp : z0 = kspaceInVmon C0 + borderInVmon B0 := by
      apply Subtype.ext
      change z0.1 = emb5 F2 C0.1 + (z0.1 - emb5 F2 C0.1)
      abel
    have hψC0 : ψ C0 = 0 := by
      have hh := congrArg (fun g : KSpace F2 →ₗ[F2] F2 => g C0) hψ0
      change ψ C0 = (0 : KSpace F2 →ₗ[F2] F2) C0 at hh
      simpa only [LinearMap.zero_apply] using hh
    have hqφ : q (φ z0) = 0 := by
      rw [hdecomp]
      simp only [map_add]
      rw [show q (φ (kspaceInVmon C0)) = ψ C0 from rfl, hψC0,
        hqW (φ (borderInVmon B0)) ⟨B0, rfl⟩, add_zero]
    have h10 : (1 : F2) = 0 := by
      rw [← hqb, ← hz0]
      exact hqφ
    exact f2_zero_ne_one h10.symm
  rcases exists_A_plan φ hA with ⟨iA, hiA, hAdata⟩
  rcases exists_B_plan φ hB with ⟨iB, hiB, hBdata⟩
  by_cases hboth : iA = 0 ∧ iB = 0
  · -- Both border block images are degenerate; use the first-row/first-column
    -- spanning certificate.
    have hprev : ∃ C ∈ FirstRowColGood, ψ C ≠ 0 :=
      exists_mem_ne_zero_of_span_top span_firstRowColGood ψ hψne
    rcases hprev with ⟨C, hCmem, hψCne⟩
    change C.1.rank = 2 ∧ (∃ j : Fin 5, C.1 0 j = 1) ∧
      (∃ i : Fin 5, C.1 i 0 = 1) at hCmem
    rcases hCmem with ⟨hCrank, hrow, hcol⟩
    have hψC : ψ C = 1 := by
      rcases f2_eq_zero_or_one (ψ C) with h0 | h1
      · exact absurd h0 hψCne
      · exact h1
    rcases hAdata with ⟨hAz, hAi1⟩ | ⟨vA, αA, hvA, hαA, hfacA, hspA, hBMatA⟩
    · exfalso; rw [hAi1] at hboth; exact absurd hboth.1 (by norm_num)
    rcases hBdata with ⟨hBz, hBi1⟩ | ⟨vB, βB, hvB, hβB, hfacB, hspB, hBMatB⟩
    · exfalso; rw [hBi1] at hboth; exact absurd hboth.2 (by norm_num)
    have hwA : dualMat αA ≠ 0 := by
      intro h0; exact hαA ((dualMat_eq_zero_iff αA).mp h0)
    let γB : Mat52 F2 →ₗ[F2] F2 := βB.comp transpose52To25
    have hγB : γB ≠ 0 := by
      intro h0
      apply hβB
      apply LinearMap.ext
      intro M
      have hval := congrArg (fun g : Mat52 F2 →ₗ[F2] F2 => g Mᵀ) h0
      change γB (Mᵀ) = (0 : Mat52 F2 →ₗ[F2] F2) (Mᵀ) at hval
      change βB (transpose52To25 Mᵀ) = 0 at hval
      change βB M = 0
      simpa only [transpose52To25, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.transpose_transpose] using hval
    have hwB : dualMat γB ≠ 0 := by
      intro h0; exact hγB ((dualMat_eq_zero_iff γB).mp h0)
    rcases factor_rank_two C hCrank with ⟨U, V, hCfac, hspanU⟩
    have hU : U.rank = 2 := rank_U_of_factor U V C hCrank hCfac hspanU
    have hV : V.rank = 2 := rank_V_of_factor U V C hCrank hCfac
    have hnotA : colPlane C ∉
        BMat (Submodule.span F2 ({dualMat αA} : Set (Mat52 F2))) :=
      colPlane_not_mem_BMat_of_firstRow (dualMat αA) hwA
        (hspA hboth.1) C hrow
    have hnotB : rowPlane C ∉
        BMat (Submodule.span F2 ({dualMat γB} : Set (Mat52 F2))) :=
      rowPlane_not_mem_BMat_of_firstCol (dualMat γB) hwB
        (hspB hboth.2) C hcol
    have hrangeL : LinearMap.range (cplL φ U) = LinearMap.range (embAtoW φ) :=
      range_cplL_eq_of_not_BMat φ U V C hCrank hCfac hspanU
        vA hvA αA hαA hfacA hnotA
    have hrangeM : LinearMap.range (cplM φ V) = LinearMap.range (embBtoW φ) :=
      range_cplM_eq_of_not_BMat φ U V C hCrank hCfac hU
        vB hvB βB hβB hfacB hnotB
    have hspan : LinearMap.range (cplL φ U) ⊔ LinearMap.range (cplM φ V) ⊔
        LinearMap.range (cplD φ) = ⊤ := by
      rw [hrangeL, hrangeM]
      exact range_emb_toW_sup φ
    have hLr : Module.finrank F2 (LinearMap.range (cplL φ U)) ≤ 1 := by
      rw [hrangeL, finrank_range_embAtoW]
      exact hA
    have hMr : Module.finrank F2 (LinearMap.range (cplM φ V)) ≤ 1 := by
      rw [hrangeM, finrank_range_embBtoW]
      exact hB
    exact fibre_point_of_rank2_C φ b hWdim q hqker hqb C hCrank hψC
      U V hCfac hU hV hLr hMr hspan
  · -- At least one block image is non-special; use the two-sided plane
    -- intersection certificate.
    have hspanBoth := span_bothGood_of_certAt hiA hiB hboth
    have hprev : ∃ C ∈ BothGood (degPlaneA iA) (degPlaneB iA)
        (degPlaneA iB) (degPlaneB iB), ψ C ≠ 0 :=
      exists_mem_ne_zero_of_span_top hspanBoth ψ hψne
    rcases hprev with ⟨C, hCmem, hψCne⟩
    change C.1.rank = 2 ∧
      colPlane C ∉ BVec (Submodule.span F2
        ({vecOfNat (degPlaneA iA), vecOfNat (degPlaneB iA)} : Set V5)) ∧
      rowPlane C ∉ BVec (Submodule.span F2
        ({vecOfNat (degPlaneA iB), vecOfNat (degPlaneB iB)} : Set V5)) at hCmem
    rcases hCmem with ⟨hCrank, hcolGood, hrowGood⟩
    have hψC : ψ C = 1 := by
      rcases f2_eq_zero_or_one (ψ C) with h0 | h1
      · exact absurd h0 hψCne
      · exact h1
    rcases factor_rank_two C hCrank with ⟨U, V, hCfac, hspanU⟩
    have hU : U.rank = 2 := rank_U_of_factor U V C hCrank hCfac hspanU
    have hV : V.rank = 2 := rank_V_of_factor U V C hCrank hCfac
    have validA := degPlane_valid hiA
    have validB := degPlane_valid hiB
    have hrangeL : LinearMap.range (cplL φ U) = LinearMap.range (embAtoW φ) := by
      rcases hAdata with ⟨hAz, _⟩ | ⟨vA, αA, hvA, hαA, hfacA, _, hBMatA⟩
      · exact range_cplL_eq_top_of_comp_zero φ U hAz
      · exact range_cplL_eq_of_good φ U V C hCrank hCfac hspanU
          vA hvA αA hαA hfacA validA.1 validA.2.1 validA.2.2.1 validA.2.2.2.1
          validA.2.2.2.2 hcolGood hBMatA
    have hrangeM : LinearMap.range (cplM φ V) = LinearMap.range (embBtoW φ) := by
      rcases hBdata with ⟨hBz, _⟩ | ⟨vB, βB, hvB, hβB, hfacB, _, hBMatB⟩
      · exact range_cplM_eq_top_of_comp_zero φ V hBz
      · exact range_cplM_eq_of_good φ U V C hCrank hCfac hU
          vB hvB βB hβB hfacB validB.1 validB.2.1 validB.2.2.1 validB.2.2.2.1
          validB.2.2.2.2 hrowGood hBMatB
    have hspan : LinearMap.range (cplL φ U) ⊔ LinearMap.range (cplM φ V) ⊔
        LinearMap.range (cplD φ) = ⊤ := by
      rw [hrangeL, hrangeM]
      exact range_emb_toW_sup φ
    have hLr : Module.finrank F2 (LinearMap.range (cplL φ U)) ≤ 1 := by
      rw [hrangeL, finrank_range_embAtoW]
      exact hA
    have hMr : Module.finrank F2 (LinearMap.range (cplM φ V)) ≤ 1 := by
      rw [hrangeM, finrank_range_embBtoW]
      exact hB
    exact fibre_point_of_rank2_C φ b hWdim q hqker hqb C hCrank hψC
      U V hCfac hU hV hLr hMr hspan

end ZpdAffineRank.MonomialDeg
