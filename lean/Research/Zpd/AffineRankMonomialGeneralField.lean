import Research.Zpd.AffineRankMonomialCodim2Proof
import Research.Zpd.AffineRankMonomialCover11Dim
import Research.Zpd.PaperAffineRankMonomial

/-!
# General-field slice hitting for the codimension-two criterion

We prove `SliceConstOnZ K` over every field of characteristic two by an explicit
rank-at-most-two family in `K_S`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000


namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

/-! ## A rank-at-most-two bilinear family in `K_S` -/

/-- The shift `(v_0,...,v_4) ↦ (0,v_0,v_1,v_2,v_3)`. -/
def shiftUp5 (v : Fin 5 → K) : Fin 5 → K :=
  Fin.cons (0 : K) (fun i : Fin 4 => v i.castSucc)

@[simp] lemma shiftUp5_zero (v : Fin 5 → K) : shiftUp5 v 0 = 0 := by
  simp only [shiftUp5, Fin.cons_zero]

lemma shiftUp5_succ (v : Fin 5 → K) (i : Fin 4) :
    shiftUp5 v (Fin.succ i) = v i.castSucc := by
  simp only [shiftUp5, Fin.cons_succ]

@[simp] lemma shiftUp5_one (v : Fin 5 → K) : shiftUp5 v 1 = v 0 := by
  have h := shiftUp5_succ v 0
  exact h

@[simp] lemma shiftUp5_two (v : Fin 5 → K) : shiftUp5 v 2 = v 1 := by
  have h := shiftUp5_succ v 1
  exact h

@[simp] lemma shiftUp5_three (v : Fin 5 → K) : shiftUp5 v 3 = v 2 := by
  have h := shiftUp5_succ v 2
  exact h

@[simp] lemma shiftUp5_four (v : Fin 5 → K) : shiftUp5 v 4 = v 3 := by
  have h := shiftUp5_succ v 3
  exact h

/-- The matrix `a ⊗ (t c) + (t a) ⊗ c` in `M_5(K)`. -/
def phiMat (a c : Fin 5 → K) : Mat5 K :=
  Matrix.vecMulVec a (shiftUp5 c) + Matrix.vecMulVec (shiftUp5 a) c

lemma phiMat_apply (a c : Fin 5 → K) (i j : Fin 5) :
    phiMat a c i j = a i * shiftUp5 c j + shiftUp5 a i * c j := rfl

/-- `phiMat a c` lies in `K_S`. -/
lemma convL_phiMat (a c : Fin 5 → K) (k : Fin 5) :
    convL K (phiMat a c) k = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold convL phiMat
  rw [map_add]
  change (∑ i : Fin 5, ∑ j : Fin 5,
      (if (i : ℕ) + (j : ℕ) = (k : ℕ) then
        a i * shiftUp5 c j else 0)) +
    (∑ i : Fin 5, ∑ j : Fin 5,
      (if (i : ℕ) + (j : ℕ) = (k : ℕ) then
        shiftUp5 a i * c j else 0)) = 0
  fin_cases k <;>
    simp only [Fin.sum_univ_five] <;>
    norm_num
  all_goals ring_nf
  all_goals simp only [h2, mul_zero, add_zero, zero_add]

/-- `phiMat a c` lies in `K_S`. -/
lemma phiMat_mem_KSpace (a c : Fin 5 → K) : phiMat a c ∈ KSpace K := by
  rw [KSpace, LinearMap.mem_ker]
  ext k
  change convL K (phiMat a c) k = 0
  exact convL_phiMat a c k

/-- The rank-at-most-two family in `K_S`. -/
noncomputable def phi (a c : Fin 5 → K) : KSpace K :=
  ⟨phiMat a c, phiMat_mem_KSpace a c⟩

@[simp] lemma phi_val (a c : Fin 5 → K) : (phi a c).1 = phiMat a c := rfl

@[simp] lemma freeCoordEquiv_phi_apply (a c : Fin 5 → K) (i : Fin 5) (j : Fin 4) :
    freeCoordEquiv K (phi a c) (finProdFinEquiv (i, j)) =
      phiMat a c i (colOf4 j) := by
  unfold freeCoordEquiv
  have h : freeIdxEquiv (finProdFinEquiv (i, j)) = (i, j) :=
    Equiv.symm_apply_apply finProdFinEquiv (i, j)
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h]
  rfl

/-- Generic rank-add inequality for `5 × 5` matrices. -/
lemma rank_add_le_mat5 (A B : Mat5 K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin (A + B),
    ← Matrix.finrank_range_mulVecLin A, ← Matrix.finrank_range_mulVecLin B]
  have hsub : (LinearMap.range (A + B).mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hx : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      change (A + B).mulVec x = A.mulVec x + B.mulVec x
      exact Matrix.add_mulVec A B x
    rw [hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc Module.finrank K (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔
          LinearMap.range B.mulVecLin) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank K (LinearMap.range A.mulVecLin) +
          Module.finrank K (LinearMap.range B.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rank_phiMat_le_two (a c : Fin 5 → K) : (phiMat a c).rank ≤ 2 := by
  unfold phiMat
  calc (Matrix.vecMulVec a (shiftUp5 c) +
        Matrix.vecMulVec (shiftUp5 a) c).rank
      ≤ (Matrix.vecMulVec a (shiftUp5 c)).rank +
          (Matrix.vecMulVec (shiftUp5 a) c).rank := rank_add_le_mat5 _ _
    _ ≤ 1 + 1 := by
        exact Nat.add_le_add (Matrix.rank_vecMulVec_le a (shiftUp5 c))
          (Matrix.rank_vecMulVec_le (shiftUp5 a) c)

lemma phi_rank_le_two (a c : Fin 5 → K) : (phi a c).1.rank ≤ 2 := by
  rw [phi_val]
  exact rank_phiMat_le_two a c



variable {K : Type*} [Field K] [CharP K 2]

lemma shiftUp5_add (v w : Fin 5 → K) :
    shiftUp5 (v + w) = shiftUp5 v + shiftUp5 w := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [shiftUp5, Fin.cons_zero, Pi.add_apply, add_zero]
  · intro j
    simp only [shiftUp5, Fin.cons_succ, Pi.add_apply]

lemma shiftUp5_smul (r : K) (v : Fin 5 → K) :
    shiftUp5 (r • v) = r • shiftUp5 v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [shiftUp5, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, mul_zero]
  · intro j
    simp only [shiftUp5, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]

lemma phiMat_linear_left (r s : K) (a1 a2 c : Fin 5 → K) :
    phiMat (r • a1 + s • a2) c =
      r • phiMat a1 c + s • phiMat a2 c := by
  ext i j
  simp only [phiMat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftUp5_add, shiftUp5_smul,
    Pi.mul_apply]
  ring

lemma phiMat_linear_right (r s : K) (a c1 c2 : Fin 5 → K) :
    phiMat a (r • c1 + s • c2) =
      r • phiMat a c1 + s • phiMat a c2 := by
  ext i j
  simp only [phiMat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftUp5_add, shiftUp5_smul]
  ring

lemma phi_add_left (a1 a2 c : Fin 5 → K) :
    phi (a1 + a2) c = phi a1 c + phi a2 c := by
  apply Subtype.ext
  simp only [phi_val, Submodule.coe_add]
  have h := phiMat_linear_left (1 : K) (1 : K) a1 a2 c
  simpa only [one_smul] using h

lemma phi_smul_left (r : K) (a c : Fin 5 → K) :
    phi (r • a) c = r • phi a c := by
  apply Subtype.ext
  simp only [phi_val, Submodule.coe_smul]
  have h := phiMat_linear_left r 0 a 0 c
  simpa only [smul_zero, zero_smul, add_zero, zero_add] using h

lemma phi_add_right (a c1 c2 : Fin 5 → K) :
    phi a (c1 + c2) = phi a c1 + phi a c2 := by
  apply Subtype.ext
  simp only [phi_val, Submodule.coe_add]
  have h := phiMat_linear_right (1 : K) (1 : K) a c1 c2
  simpa only [one_smul] using h

lemma phi_smul_right (r : K) (a c : Fin 5 → K) :
    phi a (r • c) = r • phi a c := by
  apply Subtype.ext
  simp only [phi_val, Submodule.coe_smul]
  have h := phiMat_linear_right r 0 a c 0
  simpa only [smul_zero, zero_smul, add_zero, zero_add] using h

noncomputable def phiLeft (c : Fin 5 → K) : (Fin 5 → K) →ₗ[K] KSpace K where
  toFun a := phi a c
  map_add' := fun a1 a2 => phi_add_left a1 a2 c
  map_smul' := fun r a => phi_smul_left r a c

noncomputable def phiRight (a : Fin 5 → K) : (Fin 5 → K) →ₗ[K] KSpace K where
  toFun c := phi a c
  map_add' := fun c1 c2 => phi_add_right a c1 c2
  map_smul' := fun r c => phi_smul_right r a c

/-- The matrix of the bilinear form `(a,c) ↦ σ (phi a c)`. -/
noncomputable def formMat (σ : Module.Dual K (KSpace K)) : Mat5 K :=
  fun p q => σ (phi (Pi.single p (1 : K)) (Pi.single q (1 : K)))

lemma single_decomp5 (a : Fin 5 → K) :
    a = ∑ p : Fin 5, a p • Pi.single p (1 : K) := by
  funext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro p _ hpi
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hpi.symm, smul_eq_mul, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma form_phi (σ : Module.Dual K (KSpace K)) (a c : Fin 5 → K) :
    σ (phi a c) = ∑ p : Fin 5, a p *
      (∑ q : Fin 5, formMat σ p q * c q) := by
  have hleft : ∀ c' : Fin 5 → K,
      phi (∑ p : Fin 5, a p • Pi.single p (1 : K)) c' =
        ∑ p : Fin 5, a p • phi (Pi.single p (1 : K)) c' := by
    intro c'
    let L : (Fin 5 → K) →ₗ[K] KSpace K := phiLeft c'
    have hL : ∀ a : Fin 5 → K, L a = phi a c' := fun a => rfl
    rw [← hL]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul]
    rfl
  have hright : ∀ p : Fin 5,
      phi (Pi.single p (1 : K)) (∑ q : Fin 5, c q • Pi.single q (1 : K)) =
        ∑ q : Fin 5, c q • phi (Pi.single p (1 : K)) (Pi.single q (1 : K)) := by
    intro p
    let L : (Fin 5 → K) →ₗ[K] KSpace K := phiRight (Pi.single p (1 : K))
    have hL : ∀ c' : Fin 5 → K, L c' = phi (Pi.single p (1 : K)) c' := fun c' => rfl
    rw [← hL]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul]
    rfl
  calc σ (phi a c)
      = σ (phi (∑ p : Fin 5, a p • Pi.single p (1 : K)) c) := by
          conv_lhs => rw [single_decomp5 a]
    _ = σ (∑ p : Fin 5, a p • phi (Pi.single p (1 : K)) c) := by
          rw [hleft c]
    _ = ∑ p : Fin 5, a p * σ (phi (Pi.single p (1 : K)) c) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ p : Fin 5, a p *
          (∑ q : Fin 5, c q * σ (phi (Pi.single p (1 : K)) (Pi.single q (1 : K)))) := by
          apply Finset.sum_congr rfl
          intro p _
          congr 1
          calc σ (phi (Pi.single p (1 : K)) c)
              = σ (phi (Pi.single p (1 : K))
                    (∑ q : Fin 5, c q • Pi.single q (1 : K))) := by
                  conv_lhs => rw [single_decomp5 c]
            _ = σ (∑ q : Fin 5, c q •
                    phi (Pi.single p (1 : K)) (Pi.single q (1 : K))) := by
                  rw [hright p]
            _ = ∑ q : Fin 5, c q *
                    σ (phi (Pi.single p (1 : K)) (Pi.single q (1 : K))) := by
                  simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ p : Fin 5, a p *
          (∑ q : Fin 5, formMat σ p q * c q) := by
          apply Finset.sum_congr rfl
          intro p _
          congr 1
          apply Finset.sum_congr rfl
          intro q _
          rw [mul_comm]
          rfl


variable {K : Type*} [Field K] [CharP K 2]

lemma single_decomp20 (v : Fin 20 → K) :
    v = ∑ k : Fin 20, v k • Pi.single k (1 : K) := by
  funext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro p _ hpi
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hpi.symm, smul_eq_mul, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

noncomputable def freeForm (σ : Module.Dual K (KSpace K)) : Fin 20 → K :=
  fun k => σ ((freeCoordEquiv K).symm (Pi.single k (1 : K)))

lemma sigma_apply_sum_free (σ : Module.Dual K (KSpace K)) (C : KSpace K) :
    σ C = ∑ k : Fin 20, freeCoordEquiv K C k * freeForm σ k := by
  have hv := single_decomp20 (freeCoordEquiv K C)
  have hC : C = ∑ k : Fin 20, freeCoordEquiv K C k •
      (freeCoordEquiv K).symm (Pi.single k (1 : K)) := by
    have h := congrArg (fun v => (freeCoordEquiv K).symm v) hv
    rw [map_sum] at h
    simp only [map_smul, LinearEquiv.symm_apply_apply] at h
    exact h
  conv_lhs => rw [hC]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

noncomputable def freeX (σ : Module.Dual K (KSpace K)) : Matrix (Fin 5) (Fin 4) K :=
  fun i j => freeForm σ (finProdFinEquiv (i, j))

lemma sum_fin20_to_prod (f : Fin 20 → K) :
    ∑ k : Fin 20, f k =
      ∑ i : Fin 5, ∑ j : Fin 4, f (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 5) (n := 4)) f]
  rw [Fintype.sum_prod_type]

lemma formMat_eq_sum_free (σ : Module.Dual K (KSpace K)) (p q : Fin 5) :
    formMat σ p q =
      ∑ i : Fin 5, ∑ j : Fin 4,
        phiMat (Pi.single p (1 : K)) (Pi.single q (1 : K)) i (colOf4 j) *
          freeX σ i j := by
  unfold formMat freeX
  rw [sigma_apply_sum_free, sum_fin20_to_prod]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [freeCoordEquiv_phi_apply]

variable {K : Type*} [Field K] [CharP K 2]

def nextRow5 (p : Fin 5) (h : p.val < 4) : Fin 5 :=
  ⟨p.val + 1, Nat.succ_lt_succ h⟩

lemma formMat_col0 (σ : Module.Dual K (KSpace K)) (p : Fin 5) :
    formMat σ p (0 : Fin 5) = freeX σ p (0 : Fin 4) := by
  rw [formMat_eq_sum_free]
  fin_cases p <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, phiMat_apply,
      Pi.single_apply, shiftUp5_zero, shiftUp5_one,
      shiftUp5_two, shiftUp5_three, shiftUp5_four, colOf4_zero, colOf4_one,
      colOf4_two, colOf4_three]
  all_goals norm_num

lemma formMat_col1 (σ : Module.Dual K (KSpace K)) (p : Fin 5) :
    formMat σ p (1 : Fin 5) =
      freeX σ p (1 : Fin 4) +
        (if h : p.val < 4 then freeX σ (nextRow5 p h) (0 : Fin 4) else 0) := by
  rw [formMat_eq_sum_free]
  fin_cases p <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, phiMat_apply,
      Pi.single_apply, shiftUp5_zero, shiftUp5_one,
      shiftUp5_two, shiftUp5_three, shiftUp5_four, colOf4_zero, colOf4_one,
      colOf4_two, colOf4_three, nextRow5]
  all_goals norm_num

lemma formMat_col2 (σ : Module.Dual K (KSpace K)) (p : Fin 5) :
    formMat σ p (2 : Fin 5) =
      freeX σ p (2 : Fin 4) +
        (if h : p.val < 4 then freeX σ (nextRow5 p h) (1 : Fin 4) else 0) := by
  rw [formMat_eq_sum_free]
  fin_cases p <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, phiMat_apply,
      Pi.single_apply, shiftUp5_zero, shiftUp5_one,
      shiftUp5_two, shiftUp5_three, shiftUp5_four, colOf4_zero, colOf4_one,
      colOf4_two, colOf4_three, nextRow5]
  all_goals norm_num

lemma formMat_col3 (σ : Module.Dual K (KSpace K)) (p : Fin 5) :
    formMat σ p (3 : Fin 5) =
      freeX σ p (3 : Fin 4) +
        (if h : p.val < 4 then freeX σ (nextRow5 p h) (2 : Fin 4) else 0) := by
  rw [formMat_eq_sum_free]
  fin_cases p <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, phiMat_apply,
      Pi.single_apply, shiftUp5_zero, shiftUp5_one,
      shiftUp5_two, shiftUp5_three, shiftUp5_four, colOf4_zero, colOf4_one,
      colOf4_two, colOf4_three, nextRow5]
  all_goals norm_num

lemma formMat_col4 (σ : Module.Dual K (KSpace K)) (p : Fin 5) :
    formMat σ p (4 : Fin 5) =
      (if h : p.val < 4 then freeX σ (nextRow5 p h) (3 : Fin 4) else 0) := by
  rw [formMat_eq_sum_free]
  fin_cases p <;>
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, phiMat_apply,
      Pi.single_apply, shiftUp5_zero, shiftUp5_one,
      shiftUp5_two, shiftUp5_three, shiftUp5_four, colOf4_zero, colOf4_one,
      colOf4_two, colOf4_three, nextRow5]
  all_goals norm_num

lemma freeForm_eq_zero_of_formMat_eq_zero (σ : Module.Dual K (KSpace K))
    (h : formMat σ = 0) : freeForm σ = 0 := by
  have hX0 : ∀ i : Fin 5, freeX σ i (0 : Fin 4) = 0 := by
    intro i
    have hq := congrFun (congrFun h i) (0 : Fin 5)
    rw [formMat_col0] at hq
    exact hq
  have hX1 : ∀ i : Fin 5, freeX σ i (1 : Fin 4) = 0 := by
    intro i
    have hq := congrFun (congrFun h i) (1 : Fin 5)
    rw [formMat_col1] at hq
    have hnext : (if hh : i.val < 4 then
        freeX σ (nextRow5 i hh) (0 : Fin 4) else 0) = 0 := by
      by_cases hh : i.val < 4
      · rw [dif_pos hh]
        exact hX0 _
      · rw [dif_neg hh]
    have := hq
    rw [hnext, add_zero] at this
    exact this
  have hX2 : ∀ i : Fin 5, freeX σ i (2 : Fin 4) = 0 := by
    intro i
    have hq := congrFun (congrFun h i) (2 : Fin 5)
    rw [formMat_col2] at hq
    have hnext : (if hh : i.val < 4 then
        freeX σ (nextRow5 i hh) (1 : Fin 4) else 0) = 0 := by
      by_cases hh : i.val < 4
      · rw [dif_pos hh]
        exact hX1 _
      · rw [dif_neg hh]
    have := hq
    rw [hnext, add_zero] at this
    exact this
  have hX3 : ∀ i : Fin 5, freeX σ i (3 : Fin 4) = 0 := by
    intro i
    have hq := congrFun (congrFun h i) (3 : Fin 5)
    rw [formMat_col3] at hq
    have hnext : (if hh : i.val < 4 then
        freeX σ (nextRow5 i hh) (2 : Fin 4) else 0) = 0 := by
      by_cases hh : i.val < 4
      · rw [dif_pos hh]
        exact hX2 _
      · rw [dif_neg hh]
    have := hq
    rw [hnext, add_zero] at this
    exact this
  have hXall : ∀ (i : Fin 5) (j : Fin 4), freeX σ i j = 0 := by
    intro i j
    fin_cases j
    · exact hX0 i
    · exact hX1 i
    · exact hX2 i
    · exact hX3 i
  funext k
  let ij := freeIdxEquiv k
  have hk : finProdFinEquiv (ij.1, ij.2) = k := by
    change finProdFinEquiv (m := 5) (n := 4)
      ((finProdFinEquiv (m := 5) (n := 4)).symm k) = k
    exact (finProdFinEquiv (m := 5) (n := 4)).apply_symm_apply k
  rw [← hk]
  exact hXall ij.1 ij.2

lemma formMat_eq_zero_imp (σ : Module.Dual K (KSpace K))
    (h : formMat σ = 0) : σ = 0 := by
  have hfree : freeForm σ = 0 := freeForm_eq_zero_of_formMat_eq_zero σ h
  apply LinearMap.ext
  intro C
  rw [sigma_apply_sum_free]
  apply Finset.sum_eq_zero
  intro k _
  rw [hfree]
  simp only [Pi.zero_apply, mul_zero]

lemma formMat_sub (σ τ : Module.Dual K (KSpace K)) :
    formMat (σ - τ) = formMat σ - formMat τ := by
  ext p q
  simp only [formMat, Matrix.sub_apply, LinearMap.sub_apply]

lemma formMat_injective : Function.Injective (formMat (K := K)) := by
  intro σ τ h
  have hsub : formMat (σ - τ) = 0 := by
    rw [formMat_sub, h, sub_self]
  have hzero := formMat_eq_zero_imp (σ - τ) hsub
  exact sub_eq_zero.mp hzero



variable {K : Type*} [Field K] [CharP K 2]

lemma exists_smul_of_not_linearIndependent_pair
    {M : Type*} [AddCommGroup M] [Module K M] {u v : M}
    (h : ¬ LinearIndependent K ![u, v]) (hu : u ≠ 0) :
    ∃ a : K, v = a • u := by
  by_contra hcon
  apply h
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hb : b = 0 := by
    by_contra hbne
    apply hcon
    have hb1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
    refine ⟨(-a) * b⁻¹, ?_⟩
    calc v = b⁻¹ • (b • v) := by
          rw [smul_smul, inv_mul_cancel₀ hbne, one_smul]
      _ = b⁻¹ • ((-a) • u) := by
          rw [hb1, neg_smul]
      _ = ((-a) * b⁻¹) • u := by
          rw [smul_smul, mul_comm]
  subst hb
  have ha : a • u = 0 := by
    simpa only [zero_smul, add_zero] using hab
  have ha0 : a = 0 := by
    rcases smul_eq_zero.mp ha with h | h
    · exact h
    · exact absurd h hu
  exact ⟨ha0, rfl⟩



variable {K : Type*} [Field K] [CharP K 2]

lemma ker_mulVec_le_of_dependent (A B : Mat5 K) (hA : 2 ≤ A.rank)
    (hdep : ∀ c : Fin 5 → K,
      ¬ LinearIndependent K ![A.mulVec c, B.mulVec c]) :
    ∀ c : Fin 5 → K, A.mulVec c = 0 → B.mulVec c = 0 := by
  intro c0 hc0
  by_contra hB0
  have hfin : 2 ≤ Module.finrank K (LinearMap.range A.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hA
  have hle1 : Module.finrank K (Submodule.span K {B.mulVec c0}) ≤ 1 := by
    have hspan : Submodule.span K {B.mulVec c0} = K ∙ B.mulVec c0 := rfl
    rw [hspan, finrank_span_singleton hB0]
  have hnotle : ¬ (LinearMap.range A.mulVecLin ≤
      Submodule.span K {B.mulVec c0}) := by
    intro hle
    have hle' : Module.finrank K (LinearMap.range A.mulVecLin) ≤ 1 :=
      le_trans (Submodule.finrank_mono hle) hle1
    exact absurd (le_trans hfin hle') (by norm_num)
  have hex : ∃ c1 : Fin 5 → K,
      A.mulVec c1 ∉ Submodule.span K {B.mulVec c0} := by
    by_contra hcon
    apply hnotle
    intro u hu
    rcases hu with ⟨c1, rfl⟩
    by_contra hmem
    exact hcon ⟨c1, hmem⟩
  obtain ⟨c1, hc1⟩ := hex
  have hu_ne : A.mulVec c1 ≠ 0 := by
    intro hzero
    apply hc1
    rw [hzero]
    exact Submodule.zero_mem _
  have hdep1 := hdep c1
  obtain ⟨a, ha⟩ := exists_smul_of_not_linearIndependent_pair hdep1 hu_ne
  have hc10 : A.mulVec (c1 + c0) = A.mulVec c1 := by
    rw [Matrix.mulVec_add, hc0, add_zero]
  have hdep10 := hdep (c1 + c0)
  have hu_ne' : A.mulVec (c1 + c0) ≠ 0 := by
    rw [hc10]; exact hu_ne
  obtain ⟨b, hb⟩ := exists_smul_of_not_linearIndependent_pair hdep10 hu_ne'
  rw [hc10] at hb
  have hBsum : B.mulVec (c1 + c0) = B.mulVec c1 + B.mulVec c0 :=
    Matrix.mulVec_add B c1 c0
  rw [hBsum, ha] at hb
  have hBc0_eq : B.mulVec c0 = (b - a) • A.mulVec c1 := by
    have h1 : B.mulVec c0 + a • A.mulVec c1 = b • A.mulVec c1 := by
      rw [add_comm] at hb
      exact hb
    have h2 := eq_sub_of_add_eq h1
    rw [sub_smul]
    exact h2
  have hcoef : b - a ≠ 0 := by
    intro hzero
    apply hB0
    rw [hBc0_eq, hzero, zero_smul]
  have hu_mem : A.mulVec c1 ∈ Submodule.span K {B.mulVec c0} := by
    have hrel : A.mulVec c1 = (b - a)⁻¹ • B.mulVec c0 := by
      rw [hBc0_eq, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    rw [hrel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact hc1 hu_mem


end Monomial
end ZpdAffineRank


namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

lemma coeffs_eq_of_li_pair {M : Type*} [AddCommGroup M] [Module K M]
    {x y : M} (h : LinearIndependent K ![x, y]) {s t p q : K}
    (heq : s • x + t • y = p • x + q • y) : s = p ∧ t = q := by
  have hzero : (s - p) • x + (t - q) • y = 0 := by
    rw [sub_smul, sub_smul]
    calc s • x - p • x + (t • y - q • y)
        = (s • x + t • y) - (p • x + q • y) := by abel
      _ = 0 := by rw [heq, sub_self]
  have hz := (LinearIndependent.pair_iff.mp h) (s - p) (t - q) hzero
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

lemma exists_li_mulVec_of_rank_two (A : Mat5 K) (hA : 2 ≤ A.rank) :
    ∃ c1 c2 : Fin 5 → K,
      LinearIndependent K ![A.mulVec c1, A.mulVec c2] := by
  have hfin : 2 ≤ Module.finrank K (LinearMap.range A.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hA
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := K) hfin
  have hf' : LinearIndependent K ![f 0, f 1] := by
    have heq : f = ![f 0, f 1] := by
      funext i
      fin_cases i <;> rfl
    rw [heq] at hf
    exact hf
  have h0mem : (f 0).val ∈ LinearMap.range A.mulVecLin := (f 0).2
  have h1mem : (f 1).val ∈ LinearMap.range A.mulVecLin := (f 1).2
  rw [LinearMap.mem_range] at h0mem h1mem
  obtain ⟨c1, hc1'⟩ := h0mem
  obtain ⟨c2, hc2'⟩ := h1mem
  have hc1 : A.mulVec c1 = (f 0).val := by
    simpa only [Matrix.mulVecLin_apply] using hc1'
  have hc2 : A.mulVec c2 = (f 1).val := by
    simpa only [Matrix.mulVecLin_apply] using hc2'
  refine ⟨c1, c2, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hab' : a • f 0 + b • f 1 = 0 := by
    apply Subtype.ext
    change a • (f 0).val + b • (f 1).val = 0
    rw [← hc1, ← hc2]
    exact hab
  exact (LinearIndependent.pair_iff.mp hf') a b hab'

lemma mulVec_eq_smul_of_dependent (A B : Mat5 K) (hA : 2 ≤ A.rank)
    (hdep : ∀ c : Fin 5 → K,
      ¬ LinearIndependent K ![A.mulVec c, B.mulVec c]) :
    ∃ lam : K, ∀ c : Fin 5 → K, B.mulVec c = lam • A.mulVec c := by
  have hker := ker_mulVec_le_of_dependent A B hA hdep
  obtain ⟨c1, c2, hli12⟩ := exists_li_mulVec_of_rank_two A hA
  let u1 : Fin 5 → K := A.mulVec c1
  let u2 : Fin 5 → K := A.mulVec c2
  have hu12 : LinearIndependent K ![u1, u2] := hli12
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    have hz := (LinearIndependent.pair_iff.mp hu12) 1 0 (by
      rw [h0]; simp only [smul_zero, zero_smul, add_zero])
    exact one_ne_zero hz.1
  have hu2_ne : u2 ≠ 0 := by
    intro h0
    have hz := (LinearIndependent.pair_iff.mp hu12) 0 1 (by
      rw [h0]; simp only [smul_zero, zero_smul, add_zero])
    exact one_ne_zero hz.2
  obtain ⟨lam1, hlam1⟩ :=
    exists_smul_of_not_linearIndependent_pair (hdep c1) hu1_ne
  obtain ⟨lam2, hlam2⟩ :=
    exists_smul_of_not_linearIndependent_pair (hdep c2) hu2_ne
  have hsum_ne : A.mulVec (c1 + c2) ≠ 0 := by
    intro h0
    rw [Matrix.mulVec_add] at h0
    have hz := (LinearIndependent.pair_iff.mp hu12) 1 1 (by
      simpa only [one_smul] using h0)
    exact one_ne_zero hz.1
  obtain ⟨lam12, hlam12⟩ :=
    exists_smul_of_not_linearIndependent_pair (hdep (c1 + c2)) hsum_ne
  have hBsum : B.mulVec c1 + B.mulVec c2 = lam12 • (u1 + u2) := by
    rw [← Matrix.mulVec_add]
    have : A.mulVec (c1 + c2) = u1 + u2 := by
      rw [Matrix.mulVec_add]
    rw [← this]
    exact hlam12
  have heq12 : lam1 • u1 + lam2 • u2 = lam12 • u1 + lam12 • u2 := by
    have hleft : lam1 • u1 + lam2 • u2 = B.mulVec c1 + B.mulVec c2 := by
      rw [hlam1, hlam2]
    have hright : B.mulVec c1 + B.mulVec c2 = lam12 • u1 + lam12 • u2 := by
      rw [hBsum, smul_add]
    exact hleft.trans hright
  have hcoef12 := coeffs_eq_of_li_pair hu12 heq12
  have hlam1_eq : lam1 = lam12 := hcoef12.1
  have hlam2_eq : lam2 = lam12 := hcoef12.2
  refine ⟨lam1, ?_⟩
  intro c
  let u : Fin 5 → K := A.mulVec c
  by_cases hu0 : u = 0
  · have hAc : A.mulVec c = 0 := hu0
    rw [hker c hAc, hAc, smul_zero]
  · obtain ⟨a, ha⟩ :=
      exists_smul_of_not_linearIndependent_pair (hdep c) hu0
    have hu_ne : u ≠ 0 := hu0
    have ha_eq : a = lam1 := by
      by_cases hli_u1 : LinearIndependent K ![u, u1]
      · have hsum_ne' : A.mulVec (c + c1) ≠ 0 := by
          intro h0
          rw [Matrix.mulVec_add] at h0
          have hz := (LinearIndependent.pair_iff.mp hli_u1) 1 1 (by
            simpa only [one_smul, u] using h0)
          exact one_ne_zero hz.1
        obtain ⟨g, hg⟩ :=
          exists_smul_of_not_linearIndependent_pair (hdep (c + c1)) hsum_ne'
        have hAc1 : A.mulVec (c + c1) = u + u1 := by
          rw [Matrix.mulVec_add]
        have hBc1 : B.mulVec (c + c1) = a • u + lam1 • u1 := by
          rw [Matrix.mulVec_add]
          change B.mulVec c + B.mulVec c1 = a • u + lam1 • u1
          rw [ha, hlam1]
        have heq : a • u + lam1 • u1 = g • u + g • u1 := by
          rw [← hBc1, hg, hAc1, smul_add]
        have hcoef := coeffs_eq_of_li_pair hli_u1 heq
        exact hcoef.1.trans hcoef.2.symm
      · have hnotli1 : ¬ LinearIndependent K ![u1, u] := by
          intro h
          apply hli_u1
          exact (LinearIndependent.pair_symm_iff (R := K) (x := u1) (y := u)).mp h
        obtain ⟨mu, hmu⟩ :=
          exists_smul_of_not_linearIndependent_pair hnotli1 hu1_ne
        have hmu_ne : mu ≠ 0 := by
          intro h0
          apply hu_ne
          rw [hmu, h0, zero_smul]
        have hli_u2 : LinearIndependent K ![u, u2] := by
          rw [LinearIndependent.pair_iff]
          intro s t hst
          have h1 : (s * mu) • u1 + t • u2 = 0 := by
            have h2 : s • u = (s * mu) • u1 := by
              rw [hmu, smul_smul]
            rw [← h2]
            exact hst
          have hc := (LinearIndependent.pair_iff.mp hu12) (s * mu) t h1
          constructor
          · rcases mul_eq_zero.mp hc.1 with hs | hm
            · exact hs
            · exact absurd hm hmu_ne
          · exact hc.2
        have hsum_ne' : A.mulVec (c + c2) ≠ 0 := by
          intro h0
          rw [Matrix.mulVec_add] at h0
          have hz := (LinearIndependent.pair_iff.mp hli_u2) 1 1 (by
            simpa only [one_smul, u] using h0)
          exact one_ne_zero hz.1
        obtain ⟨g, hg⟩ :=
          exists_smul_of_not_linearIndependent_pair (hdep (c + c2)) hsum_ne'
        have hAc2 : A.mulVec (c + c2) = u + u2 := by
          rw [Matrix.mulVec_add]
        have hBc2 : B.mulVec (c + c2) = a • u + lam2 • u2 := by
          rw [Matrix.mulVec_add]
          change B.mulVec c + B.mulVec c2 = a • u + lam2 • u2
          rw [ha, hlam2]
        have heq : a • u + lam2 • u2 = g • u + g • u2 := by
          rw [← hBc2, hg, hAc2, smul_add]
        have hcoef := coeffs_eq_of_li_pair hli_u2 heq
        have : lam2 = lam1 := by
          rw [hlam2_eq, hlam1_eq]
        rw [this] at hcoef
        exact hcoef.1.trans hcoef.2.symm
    rw [ha, ha_eq]


end Monomial
end ZpdAffineRank


open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

lemma formMat_smul (lam : K) (σ : Module.Dual K (KSpace K)) :
    formMat (lam • σ) = lam • formMat σ := by
  ext p q
  simp only [formMat, Matrix.smul_apply, LinearMap.smul_apply, smul_eq_mul]

lemma form_phi_dot (σ : Module.Dual K (KSpace K)) (a c : Fin 5 → K) :
    σ (phi a c) = ∑ p : Fin 5, a p * (formMat σ).mulVec c p := by
  rw [form_phi]
  rfl

/-- The coordinate functional `a ↦ ∑ p, a p * u p`. -/
def dotLin (u : Fin 5 → K) : (Fin 5 → K) →ₗ[K] K where
  toFun a := ∑ p : Fin 5, a p * u p
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    change (∑ p : Fin 5, r * a p * u p) = r * ∑ p : Fin 5, a p * u p
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

@[simp] lemma dotLin_apply (u a : Fin 5 → K) :
    dotLin u a = ∑ p : Fin 5, a p * u p := rfl

lemma dotLin_single (u : Fin 5 → K) (p : Fin 5) :
    dotLin u (Pi.single p (1 : K)) = u p := by
  rw [dotLin_apply]
  rw [Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same, one_mul]
  · intro q _ hqp
    simp only [Pi.single_eq_of_ne hqp, zero_mul]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

lemma indepPair_dotLin_of_linearIndependent (u v : Fin 5 → K)
    (h : LinearIndependent K ![u, v]) : IndepPair (dotLin u) (dotLin v) := by
  intro r s hrs
  have hvec : r • u + s • v = 0 := by
    funext p
    have h1 := LinearMap.congr_fun hrs (Pi.single p (1 : K))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, dotLin_single] at h1
    have h2 : (r • u + s • v) p = r * u p + s * v p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2]
    simp only [Pi.zero_apply] at h1 ⊢
    exact h1
  exact (LinearIndependent.pair_iff.mp h) r s hvec

lemma exists_dotLin_eq_pair {u v : Fin 5 → K}
    (h : LinearIndependent K ![u, v]) (r s : K) :
    ∃ a : Fin 5 → K, dotLin u a = r ∧ dotLin v a = s := by
  have hind : IndepPair (dotLin u) (dotLin v) :=
    indepPair_dotLin_of_linearIndependent u v h
  have hsurj := pairLin_surjective_of_indep (dotLin u) (dotLin v) hind
  let y : Fin 2 → K := ![r, s]
  obtain ⟨a, ha⟩ := hsurj y
  have h0 := congrFun ha (0 : Fin 2)
  have h1 := congrFun ha (1 : Fin 2)
  rw [pairLin_apply_zero] at h0
  rw [pairLin_apply_one] at h1
  refine ⟨a, h0, h1⟩

lemma eq_smul_of_mulVec_eq (A B : Mat5 K) (lam : K)
    (h : ∀ c : Fin 5 → K, B.mulVec c = lam • A.mulVec c) :
    B = lam • A := by
  ext p q
  have hq := congrFun (h (Pi.single q (1 : K))) p
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul] using hq

lemma formMat_ne_zero_of_ne_zero (σ : Module.Dual K (KSpace K)) (hσ : σ ≠ 0) :
    formMat σ ≠ 0 := by
  intro h
  exact hσ (formMat_eq_zero_imp σ h)

lemma exists_phi_hit_high_rank (σ μ : Module.Dual K (KSpace K))
    (hA2 : 2 ≤ (formMat σ).rank)
    (hB_not : ¬ ∃ lam : K, formMat μ = lam • formMat σ) (b : K) :
    ∃ a c : Fin 5 → K, σ (phi a c) = 1 ∧ μ (phi a c) = b := by
  let A := formMat σ
  let B := formMat μ
  by_cases hind : ∃ c : Fin 5 → K, LinearIndependent K ![A.mulVec c, B.mulVec c]
  · obtain ⟨c, hc⟩ := hind
    obtain ⟨a, ha1, hab⟩ := exists_dotLin_eq_pair hc 1 b
    refine ⟨a, c, ?_, ?_⟩
    · rw [form_phi_dot]
      change dotLin (A.mulVec c) a = 1
      exact ha1
    · rw [form_phi_dot]
      change dotLin (B.mulVec c) a = b
      exact hab
  · have hdep : ∀ c : Fin 5 → K,
        ¬ LinearIndependent K ![A.mulVec c, B.mulVec c] :=
      fun c hc => hind ⟨c, hc⟩
    obtain ⟨lam, hlam⟩ := mulVec_eq_smul_of_dependent A B hA2 hdep
    have hBA : B = lam • A := eq_smul_of_mulVec_eq A B lam hlam
    exact absurd ⟨lam, hBA⟩ hB_not

def coordLin5 (p : Fin 5) : (Fin 5 → K) →ₗ[K] K where
  toFun v := v p
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

lemma eq_smul_of_add_smul_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    {x y : M} {r s : K} (hs : s ≠ 0) (h : r • x + s • y = 0) :
    y = (-(r * s⁻¹)) • x := by
  have hv : s • y = -(r • x) := eq_neg_of_add_eq_zero_right h
  calc y = s⁻¹ • (s • y) := by
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    _ = s⁻¹ • (-(r • x)) := by rw [hv]
    _ = (-(r * s⁻¹)) • x := by
        rw [smul_neg, neg_smul, smul_smul]
        congr 1
        ring

lemma exists_phi_hit_rank_one (σ μ : Module.Dual K (KSpace K))
    (hA0 : formMat σ ≠ 0)
    (hB_not : ¬ ∃ lam : K, formMat μ = lam • formMat σ)
    (hrank1 : (formMat σ).rank = 1) (b : K) :
    ∃ a c : Fin 5 → K, σ (phi a c) = 1 ∧ μ (phi a c) = b := by
  classical
  let A := formMat σ
  let B := formMat μ
  have hfin1 : Module.finrank K (LinearMap.range A.mulVecLin) = 1 := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hrank1
  obtain ⟨uSub, huSub_ne, huSub_span⟩ := finrank_eq_one_iff'.mp hfin1
  let u : Fin 5 → K := uSub.val
  have hu_ne : u ≠ 0 := fun h => huSub_ne (Subtype.ext h)
  have hu_mem : u ∈ LinearMap.range A.mulVecLin := uSub.2
  rw [LinearMap.mem_range] at hu_mem
  obtain ⟨c0, hc0'⟩ := hu_mem
  have hc0 : A.mulVec c0 = u := by
    simpa only [Matrix.mulVecLin_apply] using hc0'
  have hu_span : ∀ c : Fin 5 → K, ∃ lam : K, A.mulVec c = lam • u := by
    intro c
    let w : LinearMap.range A.mulVecLin :=
      ⟨A.mulVec c, ⟨c, by rw [Matrix.mulVecLin_apply]⟩⟩
    obtain ⟨lam, hlam⟩ := huSub_span w
    refine ⟨lam, ?_⟩
    have hval := congrArg Subtype.val hlam
    change lam • u = A.mulVec c at hval
    exact hval.symm
  obtain ⟨p0, hp0⟩ : ∃ p : Fin 5, u p ≠ 0 := by
    by_contra h
    apply hu_ne
    funext p
    by_contra hp
    exact h ⟨p, hp⟩
  let alpha : (Fin 5 → K) →ₗ[K] K :=
    (u p0)⁻¹ • (coordLin5 p0).comp A.mulVecLin
  let beta : (Fin 5 → K) →ₗ[K] K :=
    (u p0)⁻¹ • (coordLin5 p0).comp B.mulVecLin
  have spec_val : ∀ (M : Mat5 K) (c : Fin 5 → K) (lam : K),
      M.mulVec c = lam • u →
        ((u p0)⁻¹ • (coordLin5 p0).comp M.mulVecLin) c = lam := by
    intro M c lam hc
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, coordLin5,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, hc,
      Pi.smul_apply, smul_eq_mul]
    calc (u p0)⁻¹ * (lam * u p0) = lam * ((u p0)⁻¹ * u p0) := by ring
      _ = lam := by rw [inv_mul_cancel₀ hp0, mul_one]
  have alpha_spec_val : ∀ c lam, A.mulVec c = lam • u → alpha c = lam :=
    fun c lam h => spec_val A c lam h
  have beta_spec_val : ∀ c lam, B.mulVec c = lam • u → beta c = lam :=
    fun c lam h => spec_val B c lam h
  have alpha_spec : ∀ c : Fin 5 → K, A.mulVec c = alpha c • u := by
    intro c
    obtain ⟨lam, hlam⟩ := hu_span c
    rw [hlam, ← alpha_spec_val c lam hlam]
  have alpha_c0 : alpha c0 = 1 := by
    apply alpha_spec_val c0 1
    rw [hc0, one_smul]
  by_cases hBspan : ∀ c : Fin 5 → K, ∃ lam : K, B.mulVec c = lam • u
  · have beta_spec : ∀ c : Fin 5 → K, B.mulVec c = beta c • u := by
      intro c
      obtain ⟨lam, hlam⟩ := hBspan c
      rw [hlam, ← beta_spec_val c lam hlam]
    have hbeta_not : ¬ ∃ lam : K, beta = lam • alpha := by
      rintro ⟨lam, hlam⟩
      apply hB_not
      refine ⟨lam, ?_⟩
      apply eq_smul_of_mulVec_eq A B lam
      intro c
      rw [beta_spec c, alpha_spec c, hlam]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [smul_smul]
    have alpha_ne : alpha ≠ 0 := by
      intro hzero
      have h1 := alpha_c0
      rw [hzero] at h1
      exact zero_ne_one (by simpa only [LinearMap.zero_apply] using h1)
    have hind : IndepPair alpha (beta - b • alpha) := by
      intro s t hst
      have hc_eq : ∀ c : Fin 5 → K,
          s * alpha c + t * (beta c - b * alpha c) = 0 := by
        intro c
        have hc := LinearMap.congr_fun hst c
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.zero_apply, smul_eq_mul] using hc
      have ht : t = 0 := by
        by_contra ht0
        apply hbeta_not
        refine ⟨b - s / t, ?_⟩
        apply LinearMap.ext
        intro c
        have h := hc_eq c
        have h2 : t * beta c = (t * b - s) * alpha c := by
          linear_combination h
        rw [LinearMap.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ ht0
        calc t * beta c = (t * b - s) * alpha c := h2
          _ = (t * (b - s / t)) * alpha c := by
                congr 1
                field_simp [ht0]
          _ = t * ((b - s / t) * alpha c) := by ring
      have hs : s = 0 := by
        have h := hc_eq c0
        rw [ht, alpha_c0] at h
        simpa only [mul_zero, zero_mul, zero_add, one_mul, mul_one, add_zero] using h
      exact ⟨hs, ht⟩
    have hsurj := pairLin_surjective_of_indep alpha (beta - b • alpha) hind
    let y : Fin 2 → K := ![1, 0]
    obtain ⟨c, hcy⟩ := hsurj y
    have h0 := congrFun hcy (0 : Fin 2)
    have h1 := congrFun hcy (1 : Fin 2)
    rw [pairLin_apply_zero] at h0
    rw [pairLin_apply_one] at h1
    have halpha1 : alpha c = 1 := h0
    have hg0 : beta c - b * alpha c = 0 := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        y, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using h1
    have hbeta_c : beta c = b := by
      rw [halpha1, mul_one, sub_eq_zero] at hg0
      exact hg0
    let a : Fin 5 → K := (u p0)⁻¹ • Pi.single p0 (1 : K)
    have hdot_u : dotLin u a = 1 := by
      change dotLin u ((u p0)⁻¹ • Pi.single p0 (1 : K)) = 1
      rw [map_smul, dotLin_single, smul_eq_mul]
      exact inv_mul_cancel₀ hp0
    refine ⟨a, c, ?_, ?_⟩
    · rw [form_phi_dot]
      change dotLin (A.mulVec c) a = 1
      rw [alpha_spec c, halpha1, one_smul]
      exact hdot_u
    · rw [form_phi_dot]
      change dotLin (B.mulVec c) a = b
      rw [beta_spec c, hbeta_c]
      calc dotLin (b • u) a = b * dotLin u a := by
            rw [dotLin_apply, dotLin_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
        _ = b := by rw [hdot_u, mul_one]
  · have hexB : ∃ c : Fin 5 → K, ∀ lam : K, B.mulVec c ≠ lam • u := by
      by_contra hcon
      apply hBspan
      intro c
      by_contra hno
      have hno' : ∀ lam : K, B.mulVec c ≠ lam • u := by
        intro lam hlam
        exact hno ⟨lam, hlam⟩
      exact hcon ⟨c, hno'⟩
    obtain ⟨cB, hcB⟩ := hexB
    have hcB_aim : ∃ c' : Fin 5 → K,
        A.mulVec c' ≠ 0 ∧ ∀ lam : K, B.mulVec c' ≠ lam • u := by
      by_cases hAcB : A.mulVec cB ≠ 0
      · exact ⟨cB, hAcB, hcB⟩
      · have hAcB0 : A.mulVec cB = 0 := by
          by_contra h; exact hAcB h
        by_cases hBc0 : ∃ mu : K, B.mulVec c0 = mu • u
        · obtain ⟨mu, hmu⟩ := hBc0
          refine ⟨cB + c0, ?_, ?_⟩
          · rw [Matrix.mulVec_add, hc0, hAcB0, zero_add]
            exact hu_ne
          · intro lam hlam
            rw [Matrix.mulVec_add, hmu] at hlam
            have hsub : B.mulVec cB = (lam - mu) • u := by
              have h2 := eq_sub_of_add_eq hlam
              rw [sub_smul]
              exact h2
            exact hcB (lam - mu) hsub
        · refine ⟨c0, ?_, ?_⟩
          · rw [hc0]; exact hu_ne
          · intro lam hlam
            exact hBc0 ⟨lam, hlam⟩
    obtain ⟨c', hAc'ne, hBc'not⟩ := hcB_aim
    have hli : LinearIndependent K ![A.mulVec c', B.mulVec c'] := by
      rw [LinearIndependent.pair_iff]
      intro r s hrs
      have hs0 : s = 0 := by
        by_contra hsne
        have hBc' : B.mulVec c' = (-(r * s⁻¹)) • A.mulVec c' :=
          eq_smul_of_add_smul_eq_zero hsne hrs
        obtain ⟨ac, hac⟩ := hu_span c'
        have hac_ne : ac ≠ 0 := by
          intro h0
          apply hAc'ne
          rw [hac, h0, zero_smul]
        apply hBc'not ( (-(r * s⁻¹)) * ac )
        rw [hBc', hac, smul_smul]
      subst hs0
      have hr : r = 0 := by
        rw [zero_smul, add_zero] at hrs
        rcases smul_eq_zero.mp hrs with hr0 | hx0
        · exact hr0
        · exact absurd hx0 hAc'ne
      exact ⟨hr, rfl⟩
    obtain ⟨a, ha1, hab⟩ := exists_dotLin_eq_pair hli 1 b
    refine ⟨a, c', ?_, ?_⟩
    · rw [form_phi_dot]
      change dotLin (A.mulVec c') a = 1
      exact ha1
    · rw [form_phi_dot]
      change dotLin (B.mulVec c') a = b
      exact hab

lemma exists_phi_hit (σ μ : Module.Dual K (KSpace K))
    (hσ : σ ≠ 0) (hμ : ¬ ∃ c : K, μ = c • σ) (b : K) :
    ∃ a c : Fin 5 → K, σ (phi a c) = 1 ∧ μ (phi a c) = b := by
  classical
  have hA0 : formMat σ ≠ 0 := formMat_ne_zero_of_ne_zero σ hσ
  have hB_not : ¬ ∃ lam : K, formMat μ = lam • formMat σ := by
    rintro ⟨lam, hlam⟩
    apply hμ
    refine ⟨lam, ?_⟩
    have hzero : formMat (μ - lam • σ) = 0 := by
      rw [formMat_sub, formMat_smul, hlam, sub_self]
    have hsub := formMat_eq_zero_imp (μ - lam • σ) hzero
    exact sub_eq_zero.mp hsub
  have hex_entry : ∃ p q : Fin 5, formMat σ p q ≠ 0 := by
    by_contra h
    apply hA0
    ext p q
    by_contra hpq
    exact h ⟨p, q, hpq⟩
  obtain ⟨p, q, hpq⟩ := hex_entry
  have hrankpos : 1 ≤ (formMat σ).rank := rank_pos_of_entry_ne_zero (formMat σ) hpq
  by_cases hA2 : 2 ≤ (formMat σ).rank
  · exact exists_phi_hit_high_rank σ μ hA2 hB_not b
  · have hrank1 : (formMat σ).rank = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hA2)) hrankpos
    exact exists_phi_hit_rank_one σ μ hA0 hB_not hrank1 b

lemma exists_rank_le_two_hit (σ μ : Module.Dual K (KSpace K))
    (hσ : σ ≠ 0) (hμ : ¬ ∃ c : K, μ = c • σ) (b : K) :
    ∃ C : KSpace K, C.1.rank ≤ 2 ∧ σ C = 1 ∧ μ C = b := by
  obtain ⟨a, c, h1, h2⟩ := exists_phi_hit σ μ hσ hμ b
  exact ⟨phi a c, phi_rank_le_two a c, h1, h2⟩

end Monomial
end ZpdAffineRank


open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

lemma Ssigma_nonempty_of_ne_zero (σ : Module.Dual K (KSpace K)) (hσ : σ ≠ 0) :
    (Ssigma σ).Nonempty := by
  have hA0 : formMat σ ≠ 0 := formMat_ne_zero_of_ne_zero σ hσ
  have hex : ∃ p q : Fin 5, formMat σ p q ≠ 0 := by
    by_contra h
    apply hA0
    ext p q
    by_contra hpq
    exact h ⟨p, q, hpq⟩
  obtain ⟨p, q, hpq⟩ := hex
  let C0 : KSpace K := phi (Pi.single p (1 : K)) (Pi.single q (1 : K))
  have hC0σ : σ C0 ≠ 0 := hpq
  let a : Fin 5 → K := (σ C0)⁻¹ • Pi.single p (1 : K)
  let C : KSpace K := phi a (Pi.single q (1 : K))
  have hCeq : C = (σ C0)⁻¹ • C0 := by
    simp only [C, a, phi_smul_left, C0]
  have hσC : σ C = 1 := by
    rw [hCeq, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hC0σ
  refine ⟨C, hσC, phi_rank_le_two a (Pi.single q (1 : K))⟩

lemma span_Ssigma_eq_top_of_ne_zero (σ : Module.Dual K (KSpace K)) (hσ : σ ≠ 0) :
    Submodule.span K (Ssigma σ) = ⊤ := by
  have hne : (Ssigma σ).Nonempty := Ssigma_nonempty_of_ne_zero σ hσ
  have hall : ∀ τ : Module.Dual K (KSpace K),
      (∀ C ∈ Ssigma σ, τ C = 0) → τ = 0 := by
    intro τ hτ
    by_cases hscal : ∃ c : K, τ = c • σ
    · obtain ⟨c, hc⟩ := hscal
      obtain ⟨C, hC⟩ := hne
      have hzero := hτ C hC
      rw [hc] at hzero
      have hcc : c * σ C = 0 := by
        simpa only [LinearMap.smul_apply, smul_eq_mul] using hzero
      rw [hC.1, mul_one] at hcc
      rw [hc, hcc, zero_smul]
    · obtain ⟨C, hrank, hσC, hτC⟩ := exists_rank_le_two_hit σ τ hσ hscal 1
      have hmem : C ∈ Ssigma σ := ⟨hσC, hrank⟩
      have hzero := hτ C hmem
      rw [hτC] at hzero
      exfalso
      exact one_ne_zero hzero
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply le_antisymm ?_ bot_le
  intro τ hτ
  rw [Submodule.mem_bot]
  apply hall τ
  intro C hC
  have hmem : τ ∈ (Submodule.span K (Ssigma σ)).dualAnnihilator := hτ
  exact (Submodule.mem_dualAnnihilator τ).mp hmem C (Submodule.subset_span hC)

lemma matrix_eq_sum_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    A = ∑ i : Fin m, ∑ j : Fin n, A i j • Matrix.single i j (1 : K) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp only [and_self, if_true, mul_one]
    · intro l _ hlc
      simp only [true_and, if_neg hlc, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  · intro i _ hir
    apply Finset.sum_eq_zero
    intro l _
    have hne : ¬ (i = r ∧ l = c) := fun h => hir h.1
    simp only [if_neg hne, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

lemma completionInV_eq_emb_add_border (C : KSpace K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    completionInV C Φ Ψ =
      embKSToV K C +
        borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) := by
  apply Subtype.ext
  change (completionInV C Φ Ψ : Mat7 K) =
    (embKSToV K C : Mat7 K) +
      (borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) : Mat7 K)
  rw [completionInV_val, embKSToV_val, borderCombinedInV_val]
  change completionMat C.1 Φ Ψ =
    emb5 K C.1 + blockMat 0 (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ))
  rw [completionMat, blockMat_eq_emb5_add]

end Monomial
end ZpdAffineRank


open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

lemma eq_zero_of_vanishes_on_Ssigma (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (L : KSpace K →ₗ[K] K) (hL : ∀ C ∈ Ssigma σ, L C = 0) : L = 0 := by
  apply LinearMap.ext
  intro C
  have hCmem : C ∈ Submodule.span K (Ssigma σ) := by
    rw [hspan]
    exact Submodule.mem_top
  have hzero : L C = 0 := by
    refine Submodule.span_induction (p := fun x _ => L x = 0) ?_ ?_ ?_ ?_ hCmem
    · intro x hx
      exact hL x hx
    · rw [map_zero]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [map_smul, hx, smul_zero]
  exact hzero

lemma embA_apply_eq_zero (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (ν : Vmon K →ₗ[K] K)
    (hA : ∀ C ∈ Ssigma σ, ∀ Φ : Mat52 K,
      ν (embAInV K (C.1 * Φ)) = 0) (A : Mat52 K) :
    ν (embAInV K A) = 0 := by
  have hsingle : ∀ (r : Fin 5) (s : Fin 2),
      ν (embAInV K (Matrix.single r s (1 : K))) = 0 := by
    intro r s
    let Φ : Mat52 K := selectPhi s (colOf4 (0 : Fin 4))
    let L : KSpace K →ₗ[K] K :=
      (ν.comp (embAInV K)).comp (mulRightPhi (K := K) Φ)
    have hL : ∀ C ∈ Ssigma σ, L C = 0 := by
      intro C hC
      exact hA C hC Φ
    have hL0 : L (freeDelta (K := K) r (0 : Fin 4)) = 0 := by
      have h0 := congrArg (fun f : KSpace K →ₗ[K] K => f (freeDelta (K := K) r (0 : Fin 4)))
        (eq_zero_of_vanishes_on_Ssigma σ hspan L hL)
      simpa only [LinearMap.zero_apply] using h0
    have hval : L (freeDelta (K := K) r (0 : Fin 4)) =
        ν (embAInV K (Matrix.single r s (1 : K))) := by
      change ν (embAInV K (((freeDelta (K := K) r (0 : Fin 4)).1 * Φ :
        Mat52 K))) = _
      rw [freeDelta_mul_selectPhi]
    rw [← hval]
    exact hL0
  have hAsum : A = ∑ r : Fin 5, ∑ s : Fin 2,
      A r s • Matrix.single r s (1 : K) := matrix_eq_sum_single (m := 5) (n := 2) A
  calc ν (embAInV K A)
      = ν (embAInV K (∑ r : Fin 5, ∑ s : Fin 2,
          A r s • Matrix.single r s (1 : K))) := by
          conv_lhs => rw [hAsum]
    _ = ∑ r : Fin 5, ∑ s : Fin 2,
          A r s * ν (embAInV K (Matrix.single r s (1 : K))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          apply Finset.sum_eq_zero
          intro s _
          rw [hsingle r s, mul_zero]

lemma embB_apply_eq_zero (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (ν : Vmon K →ₗ[K] K)
    (hB : ∀ C ∈ Ssigma σ, ∀ Ψ : Mat25 K,
      ν (embBInV K (Ψ * C.1)) = 0) (B : Mat25 K) :
    ν (embBInV K B) = 0 := by
  have hsingle : ∀ (s : Fin 2) (c : Fin 5),
      ν (embBInV K (Matrix.single s c (1 : K))) = 0 := by
    intro s c
    let Ψ : Mat25 K := selectPsi (K := K) s (1 : Fin 5)
    let L : KSpace K →ₗ[K] K :=
      (ν.comp (embBInV K)).comp (mulLeftPsi5 (K := K) Ψ)
    have hL : ∀ C ∈ Ssigma σ, L C = 0 := by
      intro C hC
      exact hB C hC Ψ
    have hL0 : L (rowSeed (K := K) c) = 0 := by
      have h0 := congrArg (fun f : KSpace K →ₗ[K] K => f (rowSeed (K := K) c))
        (eq_zero_of_vanishes_on_Ssigma σ hspan L hL)
      simpa only [LinearMap.zero_apply] using h0
    have hval : L (rowSeed (K := K) c) =
        ν (embBInV K (Matrix.single s c (1 : K))) := by
      change ν (embBInV K ((Ψ * (rowSeed (K := K) c).1 : Mat25 K))) = _
      rw [rowSeed_mul_selectPsi]
    rw [← hval]
    exact hL0
  have hBsum : B = ∑ s : Fin 2, ∑ c : Fin 5,
      B s c • Matrix.single s c (1 : K) := matrix_eq_sum_single (m := 2) (n := 5) B
  calc ν (embBInV K B)
      = ν (embBInV K (∑ s : Fin 2, ∑ c : Fin 5,
          B s c • Matrix.single s c (1 : K))) := by
          conv_lhs => rw [hBsum]
    _ = ∑ s : Fin 2, ∑ c : Fin 5,
          B s c * ν (embBInV K (Matrix.single s c (1 : K))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.sum_eq_zero
          intro c _
          rw [hsingle s c, mul_zero]

lemma embD_apply_eq_zero (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (ν : Vmon K →ₗ[K] K)
    (hD : ∀ C ∈ Ssigma σ, ∀ Φ : Mat52 K, ∀ Ψ : Mat25 K,
      ν (embDInV K (Ψ * (C.1 * Φ))) = 0) (D : Mat2 K) :
    ν (embDInV K D) = 0 := by
  have hsingle : ∀ (s t : Fin 2),
      ν (embDInV K (Matrix.single s t (1 : K))) = 0 := by
    intro s t
    let Ψ : Mat25 K := selectPsi (K := K) s (0 : Fin 5)
    let Φ : Mat52 K := selectPhi (K := K) t (colOf4 (0 : Fin 4))
    let L : KSpace K →ₗ[K] K :=
      (ν.comp (embDInV K)).comp
        ((mulLeftPsi52 (K := K) Ψ).comp (mulRightPhi (K := K) Φ))
    have hL : ∀ C ∈ Ssigma σ, L C = 0 := by
      intro C hC
      exact hD C hC Φ Ψ
    have hL0 : L (freeDelta (K := K) 0 (0 : Fin 4)) = 0 := by
      have h0 := congrArg (fun f : KSpace K →ₗ[K] K => f (freeDelta (K := K) 0 (0 : Fin 4)))
        (eq_zero_of_vanishes_on_Ssigma σ hspan L hL)
      simpa only [LinearMap.zero_apply] using h0
    have hval : L (freeDelta (K := K) 0 (0 : Fin 4)) =
        ν (embDInV K (Matrix.single s t (1 : K))) := by
      change ν (embDInV K ((Ψ * (((freeDelta (K := K) 0 (0 : Fin 4)).1 * Φ :
        Mat52 K)) : Mat2 K))) = _
      rw [freeDelta_selectPsi_selectPhi]
    rw [← hval]
    exact hL0
  have hDsum : D = ∑ s : Fin 2, ∑ t : Fin 2,
      D s t • Matrix.single s t (1 : K) := matrix_eq_sum_single (m := 2) (n := 2) D
  calc ν (embDInV K D)
      = ν (embDInV K (∑ s : Fin 2, ∑ t : Fin 2,
          D s t • Matrix.single s t (1 : K))) := by
          conv_lhs => rw [hDsum]
    _ = ∑ s : Fin 2, ∑ t : Fin 2,
          D s t * ν (embDInV K (Matrix.single s t (1 : K))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.sum_eq_zero
          intro t _
          rw [hsingle s t, mul_zero]

lemma borderUInV_eq_borderCombined (z : Vmon K) (hz : z ∈ borderUInVSub K) :
    ∃ A : Mat52 K, ∃ B : Mat25 K, ∃ D : Mat2 K,
      z = borderCombinedInV A B D := by
  have hzU : z.1 ∈ borderU K := hz
  let A : Mat52 K := fun i j => z.1 (fin5to7 i) (fin2to7 j)
  let B : Mat25 K := fun i j => z.1 (fin2to7 i) (fin5to7 j)
  let D : Mat2 K := fun i j => z.1 (fin2to7 i) (fin2to7 j)
  refine ⟨A, B, D, ?_⟩
  apply Subtype.ext
  rw [borderCombinedInV_val]
  ext i j
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj, blockMat_apply_11]
    change z.1 (fin5to7 _) (fin5to7 _) = 0
    exact (mem_borderU z.1).mp hzU _ _
  · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj, blockMat_apply_12]
  · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj, blockMat_apply_21]
  · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj, blockMat_apply_22]

lemma exists_border_block_nonzero (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (ν : Vmon K →ₗ[K] K) (htop : ∀ C : KSpace K, ν (embKSToV K C) = 0)
    (hν : ν ≠ 0) :
    (∃ C ∈ Ssigma σ, ∃ Φ : Mat52 K, ν (embAInV K (C.1 * Φ)) ≠ 0) ∨
    (∃ C ∈ Ssigma σ, ∃ Ψ : Mat25 K, ν (embBInV K (Ψ * C.1)) ≠ 0) ∨
    (∃ C ∈ Ssigma σ, ∃ Φ : Mat52 K, ∃ Ψ : Mat25 K,
      ν (embDInV K (Ψ * (C.1 * Φ))) ≠ 0) := by
  by_contra hnone
  have hAf : ∀ C ∈ Ssigma σ, ∀ Φ : Mat52 K,
      ν (embAInV K (C.1 * Φ)) = 0 := by
    intro C hC Φ
    by_contra h
    exact hnone (Or.inl ⟨C, hC, Φ, h⟩)
  have hBf : ∀ C ∈ Ssigma σ, ∀ Ψ : Mat25 K,
      ν (embBInV K (Ψ * C.1)) = 0 := by
    intro C hC Ψ
    by_contra h
    exact hnone (Or.inr (Or.inl ⟨C, hC, Ψ, h⟩))
  have hDf : ∀ C ∈ Ssigma σ, ∀ Φ : Mat52 K, ∀ Ψ : Mat25 K,
      ν (embDInV K (Ψ * (C.1 * Φ))) = 0 := by
    intro C hC Φ Ψ
    by_contra h
    exact hnone (Or.inr (Or.inr ⟨C, hC, Φ, Ψ, h⟩))
  have hAb : ∀ A : Mat52 K, ν (embAInV K A) = 0 :=
    embA_apply_eq_zero σ hspan ν hAf
  have hBb : ∀ B : Mat25 K, ν (embBInV K B) = 0 :=
    embB_apply_eq_zero σ hspan ν hBf
  have hDb : ∀ D : Mat2 K, ν (embDInV K D) = 0 :=
    embD_apply_eq_zero σ hspan ν hDf
  apply hν
  apply LinearMap.ext
  intro v
  have hborder : v - embKSToV K (topLeftV K v) ∈ borderUInVSub K := by
    change topLeftLin K ((v - embKSToV K (topLeftV K v) : Vmon K).1) = 0
    change topLeftLin K ((v : Mat7 K) - emb5 K (topLeftLin K v.1)) = 0
    rw [map_sub, topLeft_emb5, sub_self]
  obtain ⟨A, B, D, hEq⟩ := borderUInV_eq_borderCombined
    (v - embKSToV K (topLeftV K v)) hborder
  have hzborder : ν (v - embKSToV K (topLeftV K v)) = 0 := by
    rw [hEq]
    change ν (embAInV K A + embBInV K B + embDInV K D) = 0
    rw [map_add, map_add, hAb A, hBb B, hDb D, add_zero, add_zero]
  have hdecomp : v = embKSToV K (topLeftV K v) +
      (v - embKSToV K (topLeftV K v)) := by abel
  rw [hdecomp, map_add, htop (topLeftV K v), hzborder, add_zero]
  rfl

end Monomial
end ZpdAffineRank


open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

lemma borderCombined_A (C : KSpace K) (Φ : Mat52 K) :
    borderCombinedInV (C.1 * Φ) ((0 : Mat25 K) * C.1)
      ((0 : Mat25 K) * (C.1 * Φ)) = embAInV K (C.1 * Φ) := by
  apply Subtype.ext
  simp only [borderCombinedInV_val, embAInV_val, Matrix.zero_mul]

lemma borderCombined_B (C : KSpace K) (Ψ : Mat25 K) :
    borderCombinedInV (C.1 * (0 : Mat52 K)) (Ψ * C.1)
      (Ψ * (C.1 * (0 : Mat52 K))) = embBInV K (Ψ * C.1) := by
  apply Subtype.ext
  simp only [borderCombinedInV_val, embBInV_val, Matrix.mul_zero]

theorem sliceConstOnZ_of_char2 (K : Type*) [Field K] [CharP K 2] :
    SliceConstOnZ K := by
  intro σ hσ _hkill lam hind b1 hAvoid z hz z' hz'
  exfalso
  let μ : KSpace K →ₗ[K] K := lam.comp (embKSToV K)
  let ν : Vmon K →ₗ[K] K := lam - μ.comp (topLeftV K)
  have hlam_decomp : ∀ v : Vmon K,
      lam v = μ (topLeftV K v) + ν v := by
    intro v
    change lam v = μ (topLeftV K v) + (lam v - μ (topLeftV K v))
    abel
  have hν_emb : ∀ C : KSpace K, ν (embKSToV K C) = 0 := by
    intro C
    change lam (embKSToV K C) - μ (topLeftV K (embKSToV K C)) = 0
    rw [topLeftV_embKSToV]
    change lam (embKSToV K C) - lam (embKSToV K C) = 0
    rw [sub_self]
  have hval_completion : ∀ (C : KSpace K) (Φ : Mat52 K) (Ψ : Mat25 K),
      lam (completionInV C Φ Ψ) =
        μ C + ν (borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ))) := by
    intro C Φ Ψ
    have hdec := completionInV_eq_emb_add_border C Φ Ψ
    calc lam (completionInV C Φ Ψ)
        = μ (topLeftV K (completionInV C Φ Ψ)) + ν (completionInV C Φ Ψ) :=
          hlam_decomp _
      _ = μ C + ν (completionInV C Φ Ψ) := by rw [topLeftV_completionInV]
      _ = μ C + ν (embKSToV K C +
            borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ))) := by
          rw [hdec]
      _ = μ C + ν (borderCombinedInV (C.1 * Φ) (Ψ * C.1)
            (Ψ * (C.1 * Φ))) := by
          rw [map_add, hν_emb C, zero_add]
  have hspan := span_Ssigma_eq_top_of_ne_zero σ hσ
  by_cases hν0 : ν = 0
  · have hμ_not : ¬ ∃ c : K, μ = c • σ := by
      rintro ⟨c, hc⟩
      have hlam_eq : lam = c • liftSigma σ := by
        apply LinearMap.ext
        intro v
        have hv := hlam_decomp v
        rw [hν0] at hv
        simp only [LinearMap.zero_apply, add_zero] at hv
        rw [hv, hc]
        simp only [LinearMap.smul_apply, liftSigma_apply, smul_eq_mul]
        have htop_eq : topLeftV K v = topLeftKS K v := rfl
        rw [htop_eq]
      have hzero : (-c) • liftSigma σ + (1 : K) • lam = 0 := by
        rw [hlam_eq, one_smul]
        rw [← add_smul, neg_add_cancel, zero_smul]
      have hpair := hind (-c) 1 hzero
      exact one_ne_zero hpair.2
    obtain ⟨C, hrank, hσC, hμC⟩ := exists_rank_le_two_hit σ μ hσ hμ_not b1
    have hCmem : C ∈ Ssigma σ := ⟨hσC, hrank⟩
    have hzC : embKSToV K C ∈ Zsigma σ := embKSToV_mem_Zsigma σ hCmem
    have hlam_z : lam (embKSToV K C) = b1 := by
      have hμeq : μ C = lam (embKSToV K C) := rfl
      rw [← hμeq]
      exact hμC
    exact hAvoid _ hzC hlam_z
  · obtain hdisj := exists_border_block_nonzero σ hspan ν hν_emb hν0
    by_cases hA : ∃ C ∈ Ssigma σ, ∃ Φ : Mat52 K,
        ν (embAInV K (C.1 * Φ)) ≠ 0
    · obtain ⟨C, hC, Φ0, hc0⟩ := hA
      let s : K := (b1 - μ C) * (ν (embAInV K (C.1 * Φ0)))⁻¹
      let zz : Vmon K := completionInV C (s • Φ0) 0
      have hzZ : zz ∈ Zsigma σ := completionInV_mem_Zsigma σ hC _ _
      have hlamz : lam zz = b1 := by
        rw [hval_completion]
        change μ C + ν (borderCombinedInV (C.1 * (s • Φ0))
          ((0 : Mat25 K) * C.1) ((0 : Mat25 K) * (C.1 * (s • Φ0)))) = b1
        rw [borderCombined_A]
        have hsmul : C.1 * (s • Φ0) = s • (C.1 * Φ0) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hnu_s : ν (embAInV K (C.1 * (s • Φ0))) =
            s * ν (embAInV K (C.1 * Φ0)) := by
          rw [hsmul]
          simp only [map_smul, smul_eq_mul]
        rw [hnu_s]
        dsimp only [s]
        rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
        exact add_sub_cancel (μ C) b1
      exact hAvoid _ hzZ hlamz
    · by_cases hB : ∃ C ∈ Ssigma σ, ∃ Ψ : Mat25 K,
          ν (embBInV K (Ψ * C.1)) ≠ 0
      · obtain ⟨C, hC, Ψ0, hc0⟩ := hB
        let s : K := (b1 - μ C) * (ν (embBInV K (Ψ0 * C.1)))⁻¹
        let zz : Vmon K := completionInV C 0 (s • Ψ0)
        have hzZ : zz ∈ Zsigma σ := completionInV_mem_Zsigma σ hC _ _
        have hlamz : lam zz = b1 := by
          rw [hval_completion]
          change μ C + ν (borderCombinedInV (C.1 * (0 : Mat52 K))
            ((s • Ψ0) * C.1) ((s • Ψ0) * (C.1 * (0 : Mat52 K)))) = b1
          rw [borderCombined_B]
          have hsmul : (s • Ψ0) * C.1 = s • (Ψ0 * C.1) := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
          have hnu_s : ν (embBInV K ((s • Ψ0) * C.1)) =
              s * ν (embBInV K (Ψ0 * C.1)) := by
            rw [hsmul]
            simp only [map_smul, smul_eq_mul]
          rw [hnu_s]
          dsimp only [s]
          rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
          exact add_sub_cancel (μ C) b1
        exact hAvoid _ hzZ hlamz
      · have hD : ∃ C ∈ Ssigma σ, ∃ Φ : Mat52 K, ∃ Ψ : Mat25 K,
            ν (embDInV K (Ψ * (C.1 * Φ))) ≠ 0 := by
          rcases hdisj with h | h | h
          · exact absurd h hA
          · exact absurd h hB
          · exact h
        obtain ⟨C, hC, Φ0, Ψ0, hc0⟩ := hD
        let s : K := (b1 - μ C) * (ν (embDInV K (Ψ0 * (C.1 * Φ0))))⁻¹
        let zz : Vmon K := completionInV C Φ0 (s • Ψ0)
        have hzZ : zz ∈ Zsigma σ := completionInV_mem_Zsigma σ hC _ _
        have hlamz : lam zz = b1 := by
          rw [hval_completion]
          change μ C + ν (borderCombinedInV (C.1 * Φ0)
            ((s • Ψ0) * C.1) ((s • Ψ0) * (C.1 * Φ0))) = b1
          have hAb0 : ν (embAInV K (C.1 * Φ0)) = 0 := by
            by_contra h
            exact hA ⟨C, hC, Φ0, h⟩
          have hBb0 : ν (embBInV K ((s • Ψ0) * C.1)) = 0 := by
            by_contra h
            exact hB ⟨C, hC, s • Ψ0, h⟩
          have hsmul : (s • Ψ0) * (C.1 * Φ0) = s • (Ψ0 * (C.1 * Φ0)) := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
          have hnu_s : ν (embDInV K ((s • Ψ0) * (C.1 * Φ0))) =
              s * ν (embDInV K (Ψ0 * (C.1 * Φ0))) := by
            rw [hsmul]
            simp only [map_smul, smul_eq_mul]
          change μ C + ν (embAInV K (C.1 * Φ0) +
            embBInV K ((s • Ψ0) * C.1) +
            embDInV K ((s • Ψ0) * (C.1 * Φ0))) = b1
          rw [map_add, map_add, hAb0, hBb0, zero_add, zero_add, hnu_s]
          dsimp only [s]
          rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
          exact add_sub_cancel (μ C) b1
        exact hAvoid _ hzZ hlamz

end Monomial
end ZpdAffineRank


open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- Item 7, `lem:codim2`, over every field of characteristic two. -/
theorem paper_codim2_char2 (K : Type*) [Field K] [CharP K 2] :
    PaperCodim2Statement K :=
  lem_codim2_of_slice K (sliceConstOnZ_of_char2 K)

/-- Item 9, `thm:upper41`, over every field of characteristic two. -/
theorem paper_upper41_char2 (K : Type*) [Field K] [CharP K 2] :
    PaperUpper41Statement K :=
  paper_upper41_of_codim2 K (paper_codim2_char2 K)

/-- Item 18, non-`F₂` clause, over every field of characteristic two. -/
theorem paper_monomial_main_at_char2 (K : Type*) [Field K] [CharP K 2] :
    PaperMonomialMainAt K := by
  intro he
  rcases he with ⟨e, he0, he1⟩
  exact le_antisymm (paper_upper41_char2 K) (lem_lower_41 (K := K) he0 he1)


/-- Over every field of characteristic two, `ExistsGoodSigma K` is false
(by the dimension computation of Item 8). -/
theorem not_existsGoodSigma_char2 (K : Type*) [Field K] [CharP K 2] :
    ¬ ExistsGoodSigma K := by
  rintro ⟨σ, hσ, hkill, hDle⟩
  have h43 : Module.finrank K (D1 σ) = 43 :=
    (cover11_statement (K := K) σ hσ hkill).2
  rw [h43] at hDle
  exact (Nat.not_succ_le_self 42) hDle

/-- Over every field of characteristic two, `HasAvoidingDim42 K` is false. -/
theorem not_hasAvoidingDim42_char2 (K : Type*) [Field K] [CharP K 2] :
    ¬ HasAvoidingDim42 K := by
  intro hA
  rcases (paper_codim2_char2 K).mp hA with ⟨σ, hσ, hkill, hDle⟩
  exact not_existsGoodSigma_char2 K ⟨σ, hσ, hkill, hDle⟩

end Monomial
end ZpdAffineRank
