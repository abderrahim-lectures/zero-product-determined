import Research.Zpd.AffineRankN11NoS1
import Research.Zpd.AffineRankN11Assembly

/-!
# The corrected `s = 1` rank-two avoidance statement

This module contains the rank-two border analysis behind a corrected version
of `S1RankTwoAvoid` of `AffineRankN11NoS1.lean`.  As shown in
`S1Counterexample.lean`, the unamended statement is false.  The correct
statement adds the two hypotheses `LinearMap.ker q = range (π ∘ borderUtoVNF)`
and `FiberAvoids π b`.

The rank-two analysis here avoids explicit pseudo-inverses: a rank-two matrix
`A` is factored as a product through a two-dimensional space, and any border
completion with last column `A x`, last row `yᵀ A`, and corner `yᵀ A x` has
rank at most two because it factors through the same two-dimensional space.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## Elementary `F₂⁶` vector and factorization lemmas -/

/-- The standard basis vector of `F₂⁶`. -/
def stdVec6 (i : Fin 6) : Fin 6 → F2 := fun j => if j = i then 1 else 0

lemma stdVec6_dotProduct (i : Fin 6) (v : Fin 6 → F2) :
    stdVec6 i ⬝ᵥ v = v i := by
  simp [stdVec6, dotProduct, Finset.sum_ite_eq']

lemma stdVec6_vecMul (i : Fin 6) (A : Mat6 F2) :
    stdVec6 i ᵥ* A = A.row i := by
  funext j
  simp [stdVec6, Matrix.vecMul, Matrix.row, dotProduct, Finset.sum_ite_eq']

lemma borderCompletion_eq_emb_add (A : Mat6 F2) (b c : Fin 6 → F2) (d : F2) :
    borderCompletion A b c d = emb6to7 A + borderCompletion (0 : Mat6 F2) b c d := by
  ext i j
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
    simp [borderCompletion, emb6to7, hi, hj, Matrix.add_apply]

lemma sum_vecMul_mul_dotProduct (A : Mat6 F2) (x y : Fin 6 → F2) :
    ∑ j : Fin 6, (y ᵥ* A) j * x j = y ⬝ᵥ (A *ᵥ x) := by
  calc ∑ j : Fin 6, (y ᵥ* A) j * x j
      = ∑ j : Fin 6, ∑ i : Fin 6, (y i * A i j) * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    _ = ∑ i : Fin 6, ∑ j : Fin 6, (y i * A i j) * x j := Finset.sum_comm
    _ = ∑ i : Fin 6, y i * ∑ j : Fin 6, A i j * x j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_assoc]
    _ = y ⬝ᵥ (A *ᵥ x) := by
        rw [dotProduct]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Matrix.mulVec_apply_eq_sum]

/-- The `7 × 6` matrix with first six rows equal to `A` and last row `yᵀ A`. -/
def factorP (A : Mat6 F2) (y : Fin 6 → F2) : Matrix (Fin 7) (Fin 6) F2 :=
  fun i j => if h : i.val < 6 then A ⟨i.val, h⟩ j else (y ᵥ* A) j

/-- The `6 × 7` matrix with first six columns the identity and last column `x`. -/
def factorQ (x : Fin 6 → F2) : Matrix (Fin 6) (Fin 7) F2 :=
  fun j k => if h : k.val < 6 then (if j = ⟨k.val, h⟩ then 1 else 0) else x j

lemma factorP_row_span_eq (A : Mat6 F2) (y : Fin 6 → F2) :
    Submodule.span F2 (Set.range (factorP A y).row) =
      Submodule.span F2 (Set.range A.row) := by
  have hsum : y ᵥ* A = ∑ k : Fin 6, y k • A.row k := by
    funext j
    simp [Matrix.vecMul, Matrix.row, dotProduct, Finset.sum_apply, Pi.smul_apply]
  have hle : Submodule.span F2 (Set.range (factorP A y).row) ≤
      Submodule.span F2 (Set.range A.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < 6
    · have hrow : (factorP A y).row i = A.row ⟨i.val, hi⟩ := by
        funext j
        simp [Matrix.row, factorP, hi]
      rw [hrow]
      exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
    · have hrow : (factorP A y).row i = y ᵥ* A := by
        funext j
        simp [Matrix.row, factorP, hi]
      rw [hrow, hsum]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hge : Submodule.span F2 (Set.range A.row) ≤
      Submodule.span F2 (Set.range (factorP A y).row) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hrow : (factorP A y).row (Fin.castLE sixLEseven k) = A.row k := by
      funext j
      simp [Matrix.row, factorP, Fin.castLE]
    rw [← hrow]
    exact Submodule.subset_span ⟨Fin.castLE sixLEseven k, rfl⟩
  exact le_antisymm hle hge

lemma borderCompletion_factor_rank_le_two (A : Mat6 F2) (x y : Fin 6 → F2)
    (hArank : A.rank ≤ 2) :
    (borderCompletion A (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))).rank ≤ 2 := by
  have hPQ : factorP A y * factorQ x =
      borderCompletion A (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x)) := by
    ext i k
    by_cases hk : k.val < 6
    · rw [Matrix.mul_apply]
      have hsum : (∑ j : Fin 6, factorP A y i j * factorQ x j k) =
          ∑ j : Fin 6, factorP A y i j * (if j = (⟨k.val, hk⟩ : Fin 6) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [factorQ, hk]
      rw [hsum, Finset.sum_eq_single (⟨k.val, hk⟩ : Fin 6)]
      · simp [factorP, borderCompletion, hk]
      · intro b hb hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hk6 : k = 6 := by
        apply Fin.ext
        have hklt : k.val < 7 := k.isLt
        have hge : 6 ≤ k.val := Nat.le_of_not_lt hk
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hklt) hge
      subst hk6
      by_cases hi : i.val < 6
      · rw [Matrix.mul_apply]
        have hsum : (∑ j : Fin 6, factorP A y i j * factorQ x j 6) =
            ∑ j : Fin 6, A ⟨i.val, hi⟩ j * x j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [factorP, factorQ, hi, hk]
        rw [hsum]
        simp [borderCompletion, hi, Matrix.mulVec, dotProduct]
      · have hi6 : i = 6 := by
          apply Fin.ext
          have hilt : i.val < 7 := i.isLt
          have hge : 6 ≤ i.val := Nat.le_of_not_lt hi
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp hilt) hge
        subst hi6
        rw [Matrix.mul_apply]
        have hsum : (∑ j : Fin 6, factorP A y 6 j * factorQ x j 6) =
            ∑ j : Fin 6, (y ᵥ* A) j * x j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [factorP, factorQ, hi, hk]
        rw [hsum, sum_vecMul_mul_dotProduct]
        simp [borderCompletion]
  have hPrank : (factorP A y).rank = A.rank := by
    rw [← Matrix.finrank_span_range_row (factorP A y),
      ← Matrix.finrank_span_range_row A, factorP_row_span_eq A y]
  calc (borderCompletion A (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))).rank
      = (factorP A y * factorQ x).rank := by rw [hPQ]
    _ ≤ (factorP A y).rank := Matrix.rank_mul_le_left (factorP A y) (factorQ x)
    _ = A.rank := hPrank
    _ ≤ 2 := hArank

/-! ## The three pieces of the border space -/

/-- Last-column piece of the border space, as a linear map `F₂⁶ → U`. -/
def colBorderLin : (Fin 6 → F2) →ₗ[F2] Mat7 F2 where
  toFun x := borderCompletion (0 : Mat6 F2) x 0 0
  map_add' x y := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
      simp [borderCompletion, hi, hj, Matrix.add_apply]
  map_smul' a x := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
      simp [borderCompletion, hi, hj, Matrix.smul_apply]

/-- Last-row piece of the border space, as a linear map `F₂⁶ → U`. -/
def rowBorderLin : (Fin 6 → F2) →ₗ[F2] Mat7 F2 where
  toFun y := borderCompletion (0 : Mat6 F2) 0 y 0
  map_add' x y := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
      simp [borderCompletion, hi, hj, Matrix.add_apply]
  map_smul' a x := by
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
      simp [borderCompletion, hi, hj, Matrix.smul_apply]

/-- Only the bottom-right corner is possibly nonzero. -/
def cornerBorder (d : F2) : Mat7 F2 :=
  borderCompletion (0 : Mat6 F2) 0 0 d

lemma topLeft_borderCompletion_zero (b c : Fin 6 → F2) (d : F2) :
    topLeftLinear F2 (borderCompletion (0 : Mat6 F2) b c d) = 0 := by
  ext i j
  simp [topLeftLinear, borderCompletion, Matrix.submatrix, Fin.castLE]

def colBorderU : (Fin 6 → F2) →ₗ[F2] borderU F2 where
  toFun x :=
    ⟨colBorderLin x,
      (mem_borderU _).mpr (topLeft_borderCompletion_zero x
        (0 : Fin 6 → F2) (0 : F2))⟩
  map_add' x y := by
    apply Subtype.ext
    exact colBorderLin.map_add x y
  map_smul' a x := by
    apply Subtype.ext
    exact colBorderLin.map_smul a x

def rowBorderU : (Fin 6 → F2) →ₗ[F2] borderU F2 where
  toFun y :=
    ⟨rowBorderLin y,
      (mem_borderU _).mpr (topLeft_borderCompletion_zero
        (0 : Fin 6 → F2) y (0 : F2))⟩
  map_add' x y := by
    apply Subtype.ext
    exact rowBorderLin.map_add x y
  map_smul' a x := by
    apply Subtype.ext
    exact rowBorderLin.map_smul a x

lemma cornerBorder_mem_borderU (d : F2) : cornerBorder d ∈ borderU F2 :=
  (mem_borderU _).mpr (topLeft_borderCompletion_zero (0 : Fin 6 → F2)
    (0 : Fin 6 → F2) d)

def cornerU (d : F2) : borderU F2 := ⟨cornerBorder d, cornerBorder_mem_borderU d⟩

def cornerOne : borderU F2 := cornerU 1

lemma cornerU_eq_smul (d : F2) : cornerU d = d • cornerOne := by
  apply Subtype.ext
  ext i j
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
    simp [cornerU, cornerOne, cornerBorder, borderCompletion, hi, hj, Matrix.smul_apply]

lemma border_eq_col_row_corner {B : Mat7 F2} (hB : B ∈ borderU F2) :
    B = colBorderLin (fun i => B (Fin.castLE sixLEseven i) 6) +
        rowBorderLin (fun j => B 6 (Fin.castLE sixLEseven j)) +
        cornerBorder (B 6 6) := by
  have h0 : topLeftLinear F2 B = 0 := (mem_borderU B).mp hB
  ext i j
  by_cases hi : i.val < 6
  · by_cases hj : j.val < 6
    · have hval := congrFun (congrFun h0 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      have hBij : B i j = 0 := by
        simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval
      simp [colBorderLin, rowBorderLin, cornerBorder, borderCompletion, hi, hj,
        Matrix.add_apply, hBij]
    · have hj6 : j = 6 := by
        apply Fin.ext
        have hjlt : j.val < 7 := j.isLt
        have hge : 6 ≤ j.val := Nat.le_of_not_lt hj
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hjlt) hge
      subst hj6
      have hcast : (Fin.castLE sixLEseven ⟨i.val, hi⟩ : Fin 7) = i := by
        apply Fin.ext
        rfl
      simp [colBorderLin, rowBorderLin, cornerBorder, borderCompletion, hi, hcast,
        Matrix.add_apply]
  · have hi6 : i = 6 := by
      apply Fin.ext
      have hilt : i.val < 7 := i.isLt
      have hge : 6 ≤ i.val := Nat.le_of_not_lt hi
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hilt) hge
    subst hi6
    by_cases hj : j.val < 6
    · have hcast : (Fin.castLE sixLEseven ⟨j.val, hj⟩ : Fin 7) = j := by
        apply Fin.ext
        rfl
      simp [colBorderLin, rowBorderLin, cornerBorder, borderCompletion, hi, hj, hcast,
        Matrix.add_apply]
    · have hj6 : j = 6 := by
        apply Fin.ext
        have hjlt : j.val < 7 := j.isLt
        have hge : 6 ≤ j.val := Nat.le_of_not_lt hj
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hjlt) hge
      subst hj6
      simp [colBorderLin, rowBorderLin, cornerBorder, borderCompletion, hi, hj,
        Matrix.add_apply]

/-! ## Linear functionals attached to a functional on the border space -/

def lambdaB (lam : borderU F2 →ₗ[F2] F2) : Module.Dual F2 (Fin 6 → F2) where
  toFun x := lam (colBorderU x)
  map_add' x y := by
    change lam (colBorderU (x + y)) = lam (colBorderU x) + lam (colBorderU y)
    rw [map_add, map_add]
  map_smul' a x := by
    change lam (colBorderU (a • x)) = a • lam (colBorderU x)
    rw [map_smul, map_smul]

def lambdaC (lam : borderU F2 →ₗ[F2] F2) : Module.Dual F2 (Fin 6 → F2) where
  toFun y := lam (rowBorderU y)
  map_add' x y := by
    change lam (rowBorderU (x + y)) = lam (rowBorderU x) + lam (rowBorderU y)
    rw [map_add, map_add]
  map_smul' a x := by
    change lam (rowBorderU (a • x)) = a • lam (rowBorderU x)
    rw [map_smul, map_smul]

def lambdaD (lam : borderU F2 →ₗ[F2] F2) : F2 := lam cornerOne

lemma lambda_apply_decomp (lam : borderU F2 →ₗ[F2] F2) (B : borderU F2) :
    lam B = lambdaB lam (fun i => B.1 (Fin.castLE sixLEseven i) 6) +
          lambdaC lam (fun j => B.1 6 (Fin.castLE sixLEseven j)) +
          (B.1 6 6) * lambdaD lam := by
  let bx : Fin 6 → F2 := fun i => B.1 (Fin.castLE sixLEseven i) 6
  let byv : Fin 6 → F2 := fun j => B.1 6 (Fin.castLE sixLEseven j)
  let Bc : borderU F2 := colBorderU bx
  let Br : borderU F2 := rowBorderU byv
  let Bd : borderU F2 := cornerU (B.1 6 6)
  have hsum : B = Bc + Br + Bd := by
    apply Subtype.ext
    exact border_eq_col_row_corner B.2
  have h1 : lam B = lam Bc + lam Br + lam Bd := by
    rw [hsum, map_add, map_add]
  have hd : lam Bd = (B.1 6 6) * lambdaD lam := by
    change lam (cornerU (B.1 6 6)) = (B.1 6 6) * lam cornerOne
    rw [cornerU_eq_smul, map_smul]
    exact smul_eq_mul _ _
  rw [h1, hd]
  rfl

/-- Coordinate functional on `F₂⁶`. -/
def coord6 (i : Fin 6) : Module.Dual F2 (Fin 6 → F2) where
  toFun x := x i
  map_add' x y := rfl
  map_smul' a x := rfl

/-! ## Rank-two border completions -/

/-- Column border completion of a matrix of rank at most two by a vector in
its column space still has rank at most two. -/
lemma colBorder_rank_le_two {A : Mat6 F2} (hArank : A.rank ≤ 2)
    {b' : Fin 6 → F2} (hb' : b' ∈ Submodule.span F2 (Set.range A.col)) :
    (emb6to7 A + colBorderLin b').rank ≤ 2 := by
  rw [← Matrix.range_mulVecLin A] at hb'
  rcases hb' with ⟨x, hx⟩
  have hx' : A *ᵥ x = b' := by
    simpa [Matrix.mulVecLin_apply] using hx
  have h := borderCompletion_factor_rank_le_two A x 0 hArank
  have hclean : (borderCompletion A b' 0 0).rank ≤ 2 := by
    have hzero : (0 : Fin 6 → F2) ᵥ* A = 0 := by
      funext j
      simp [Matrix.vecMul, dotProduct]
    have hdot : (0 : Fin 6 → F2) ⬝ᵥ (A *ᵥ x) = 0 := by
      simp [dotProduct]
    simpa [hx', hzero, hdot] using h
  change (emb6to7 A + borderCompletion (0 : Mat6 F2) b' 0 0).rank ≤ 2
  rw [← borderCompletion_eq_emb_add]
  exact hclean

/-- Row border completion of a matrix of rank at most two by a vector in its
row space still has rank at most two. -/
lemma rowBorder_rank_le_two {A : Mat6 F2} (hArank : A.rank ≤ 2)
    {c' : Fin 6 → F2} (hc' : c' ∈ Submodule.span F2 (Set.range A.row)) :
    (emb6to7 A + rowBorderLin c').rank ≤ 2 := by
  rw [← range_vecMulLinear A] at hc'
  rcases hc' with ⟨y, hy⟩
  have hy' : y ᵥ* A = c' := by
    simpa [Matrix.vecMulLinear_apply] using hy
  have h := borderCompletion_factor_rank_le_two A 0 y hArank
  have hzero : A *ᵥ (0 : Fin 6 → F2) = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  have hdot : y ⬝ᵥ (A *ᵥ (0 : Fin 6 → F2)) = 0 := by
    rw [hzero]
    simp [dotProduct]
  have hclean : (borderCompletion A 0 c' 0).rank ≤ 2 := by
    simpa [hzero, hy', hdot] using h
  change (emb6to7 A + borderCompletion (0 : Mat6 F2) 0 c' 0).rank ≤ 2
  rw [← borderCompletion_eq_emb_add]
  exact hclean

/-- Every rank-two matrix has a rank-at-most-two border completion with
corner entry `1`, with last column in the column space and last row in the row
space. -/
lemma exists_border_completion_one_rank_le_two {A : Mat6 F2} (hArank : A.rank = 2) :
    ∃ b' c' : Fin 6 → F2,
      b' ∈ Submodule.span F2 (Set.range A.col) ∧
      c' ∈ Submodule.span F2 (Set.range A.row) ∧
      (borderCompletion A b' c' 1).rank ≤ 2 := by
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, Matrix.rank_zero] at hArank
    exact absurd hArank (by norm_num)
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 6, A i j ≠ 0 := by
    by_contra h
    apply hAne
    ext i j
    by_contra hne
    exact h ⟨i, j, hne⟩
  let x : Fin 6 → F2 := stdVec6 j
  have hAx : A *ᵥ x = A.col j := by
    funext i
    simp [x, stdVec6, Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_ite_eq']
  have hbne : A *ᵥ x ≠ 0 := by
    rw [hAx]
    intro hcol
    apply hij
    have := congrFun hcol i
    simpa [Matrix.col] using this
  obtain ⟨i0, hi0ne⟩ : ∃ i0 : Fin 6, (A *ᵥ x) i0 ≠ 0 := by
    by_contra h
    apply hbne
    funext i
    by_contra hne
    exact h ⟨i, hne⟩
  have hi0 : (A *ᵥ x) i0 = 1 := by
    rcases f2_eq_zero_or_one ((A *ᵥ x) i0) with h | h
    · exact absurd h hi0ne
    · exact h
  let y : Fin 6 → F2 := stdVec6 i0
  have hyA : y ᵥ* A = A.row i0 := stdVec6_vecMul i0 A
  have hdot : y ⬝ᵥ (A *ᵥ x) = 1 := by
    change stdVec6 i0 ⬝ᵥ (A *ᵥ x) = 1
    rw [stdVec6_dotProduct, hi0]
  refine ⟨A *ᵥ x, A.row i0, ?_, ?_, ?_⟩
  · rw [← Matrix.range_mulVecLin]
    exact ⟨x, rfl⟩
  · exact Submodule.subset_span ⟨i0, rfl⟩
  · have h := borderCompletion_factor_rank_le_two A x y (by rw [hArank])
    simpa [hyA, hdot] using h

/-! ## The corrected statement and its proof -/

/-- Corrected version of `S1RankTwoAvoid`: the quotient map is the quotient
by the border image, and the fibre over `b` avoids rank at most two. -/
def S1RankTwoAvoidCorrected : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2)),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 1 →
    Function.Surjective q →
    LinearMap.ker q = LinearMap.range (π.comp (borderUtoVNF F2)) →
    q b ≠ 0 → FiberAvoids π b →
      ∃ lb lc : Module.Dual F2 (Fin 6 → F2),
        (lb ≠ 0 ∨ lc ≠ 0) ∧
        ∀ A : KNf F2, q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
          A ∈ MSet lb lc

/-- The corrected `s = 1` rank-two avoidance statement, proved from the
rank-two border factorisation above. -/
theorem S1RankTwoAvoidCorrected_proved : S1RankTwoAvoidCorrected := by
  intro π b q hπsurj hb hdim hqsurj hqker hqb hfib
  by_cases hpt : ∃ A : KNf F2, q (π (KNftoVNF F2 A)) = q b ∧ A.1.rank = 2
  · rcases hpt with ⟨A0, hA0q, hA0r⟩
    let f : borderU F2 →ₗ[F2] (Fin 3 → F2) := π.comp (borderUtoVNF F2)
    let W : Submodule F2 (Fin 3 → F2) := LinearMap.range f
    have hWdim : Module.finrank F2 W = 1 := by
      simpa [W, f, borderImageDim] using hdim
    have hWne : W ≠ ⊥ := by
      intro hbot
      have hz : Module.finrank F2 W = 0 := by
        rw [hbot]
        exact finrank_bot F2 (Fin 3 → F2)
      rw [hWdim] at hz
      exact Nat.one_ne_zero hz
    obtain ⟨w0, hw0mem, hw0ne⟩ := W.ne_bot_iff.mp hWne
    have hWspan : W = F2 ∙ w0 :=
      eq_span_singleton_of_mem_of_finrank_eq_one hWdim hw0mem hw0ne
    obtain ⟨i0, hi0ne⟩ : ∃ i0 : Fin 3, w0 i0 ≠ 0 := by
      by_contra h
      apply hw0ne
      funext i
      by_contra hne
      exact h ⟨i, hne⟩
    have hi0 : w0 i0 = 1 := by
      rcases f2_eq_zero_or_one (w0 i0) with h | h
      · exact absurd h hi0ne
      · exact h
    let lam : borderU F2 →ₗ[F2] F2 := (coord3 i0).comp f
    have hpi_smul : ∀ B : borderU F2,
        ∃ c : F2, c • w0 = π (borderUtoVNF F2 B) := by
      intro B
      have hmem : π (borderUtoVNF F2 B) ∈ W := ⟨B, rfl⟩
      rw [hWspan] at hmem
      exact Submodule.mem_span_singleton.mp hmem
    have hlam_coeff : ∀ (B : borderU F2) (c : F2),
        c • w0 = π (borderUtoVNF F2 B) → lam B = c := by
      intro B c hc
      have h1 : lam B = coord3 i0 (c • w0) := by
        change coord3 i0 (π (borderUtoVNF F2 B)) = coord3 i0 (c • w0)
        rw [hc]
      rw [h1, map_smul, coord3_apply, hi0, smul_eq_mul, mul_one]
    obtain ⟨B0, hB0⟩ := hw0mem
    have hlamB0 : lam B0 = 1 := by
      refine hlam_coeff B0 1 ?_
      rw [one_smul]
      exact hB0.symm
    have hlambda_one_pi : ∀ B : borderU F2,
        lam B = 1 → π (borderUtoVNF F2 B) = w0 := by
      intro B hB
      obtain ⟨c, hc⟩ := hpi_smul B
      have hc1 : c = 1 := by
        have hlc := hlam_coeff B c hc
        rw [hB] at hlc
        exact hlc.symm
      rw [← hc, hc1, one_smul]
    have hslice_w : ∀ A : KNf F2, q (π (KNftoVNF F2 A)) = q b →
        A.1.rank = 2 → π (KNftoVNF F2 A) + b = w0 := by
      intro A hAq hArank
      let w : Fin 3 → F2 := π (KNftoVNF F2 A) + b
      have hqw : q w = 0 := by
        change q (π (KNftoVNF F2 A) + b) = 0
        rw [map_add, hAq, add_self_eq_zero_of_f2]
      have hwmem : w ∈ W := by
        have hker : w ∈ LinearMap.ker q := LinearMap.mem_ker.mpr hqw
        rw [hqker] at hker
        exact hker
      have hwne : w ≠ 0 := by
        intro hw0
        have hπA : π (KNftoVNF F2 A) = b := by
          have hsum : π (KNftoVNF F2 A) + b = 0 := hw0
          calc π (KNftoVNF F2 A)
              = (π (KNftoVNF F2 A) + b) + b := by
                  rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
            _ = 0 + b := by rw [hsum]
            _ = b := zero_add b
        have hf := hfib (KNftoVNF F2 A) hπA
        have hle : (KNftoVNF F2 A).1.rank ≤ 2 := by
          have h1 : (KNftoVNF F2 A).1 = emb6to7 A.1 := rfl
          rw [h1]
          have h2 := rank_emb6to7_le A.1
          linarith
        linarith
      have hmem : w ∈ F2 ∙ w0 := by
        rw [← hWspan]
        exact hwmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      rcases f2_eq_zero_or_one c with hc0 | hc1
      · rw [hc0, zero_smul] at hc
        exact absurd hc.symm hwne
      · rw [hc1, one_smul] at hc
        exact hc.symm
    have hlambda_zero_of_rank : ∀ (A : KNf F2),
        q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
        ∀ B : borderU F2, (emb6to7 A.1 + B.1).rank ≤ 2 → lam B = 0 := by
      intro A hAq hArank B hBrank
      have hw_eq : π (KNftoVNF F2 A) + b = w0 := hslice_w A hAq hArank
      by_contra hne
      have hB1 : lam B = 1 := by
        rcases f2_eq_zero_or_one (lam B) with h | h
        · exact absurd h hne
        · exact h
      have hpiB : π (borderUtoVNF F2 B) = w0 := hlambda_one_pi B hB1
      let M : VNF F2 := KNftoVNF F2 A + borderUtoVNF F2 B
      have hπM : π M = b := by
        have hsum : π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := by
          change π (KNftoVNF F2 A + borderUtoVNF F2 B) =
            π (KNftoVNF F2 A) + π (borderUtoVNF F2 B)
          rw [map_add]
        calc π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := hsum
          _ = π (KNftoVNF F2 A) + w0 := by rw [hpiB]
          _ = π (KNftoVNF F2 A) + (π (KNftoVNF F2 A) + b) := by rw [hw_eq]
          _ = b := by rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      have hfibM := hfib M hπM
      have hM1 : M.1 = emb6to7 A.1 + B.1 := rfl
      have hrankM : M.1.rank ≤ 2 := by
        rw [hM1]
        exact hBrank
      linarith
    have hcolzero : ∀ (A : KNf F2),
        q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
        ∀ j : Fin 6, lambdaB lam (A.1.col j) = 0 := by
      intro A hAq hArank j
      have hmem : A.1.col j ∈ Submodule.span F2 (Set.range A.1.col) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hrank := colBorder_rank_le_two (A := A.1) (by rw [hArank]) hmem
      have hBrank : (emb6to7 A.1 + (colBorderU (A.1.col j)).1).rank ≤ 2 := by
        have hEq : emb6to7 A.1 + (colBorderU (A.1.col j)).1 =
            emb6to7 A.1 + colBorderLin (A.1.col j) := rfl
        rw [hEq]
        exact hrank
      exact hlambda_zero_of_rank A hAq hArank (colBorderU (A.1.col j)) hBrank
    have hrowzero : ∀ (A : KNf F2),
        q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
        ∀ i : Fin 6, lambdaC lam (A.1.row i) = 0 := by
      intro A hAq hArank i
      have hmem : A.1.row i ∈ Submodule.span F2 (Set.range A.1.row) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hrank := rowBorder_rank_le_two (A := A.1) (by rw [hArank]) hmem
      have hBrank : (emb6to7 A.1 + (rowBorderU (A.1.row i)).1).rank ≤ 2 := by
        have hEq : emb6to7 A.1 + (rowBorderU (A.1.row i)).1 =
            emb6to7 A.1 + rowBorderLin (A.1.row i) := rfl
        rw [hEq]
        exact hrank
      exact hlambda_zero_of_rank A hAq hArank (rowBorderU (A.1.row i)) hBrank
    have hspan_col : ∀ (A : KNf F2),
        q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
        ∀ x ∈ Submodule.span F2 (Set.range A.1.col), lambdaB lam x = 0 := by
      intro A hAq hArank x hx
      have hle : Submodule.span F2 (Set.range A.1.col) ≤ LinearMap.ker (lambdaB lam) := by
        rw [Submodule.span_le]
        rintro y ⟨j, rfl⟩
        exact LinearMap.mem_ker.mpr (hcolzero A hAq hArank j)
      exact LinearMap.mem_ker.mp (hle hx)
    have hspan_row : ∀ (A : KNf F2),
        q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
        ∀ x ∈ Submodule.span F2 (Set.range A.1.row), lambdaC lam x = 0 := by
      intro A hAq hArank x hx
      have hle : Submodule.span F2 (Set.range A.1.row) ≤ LinearMap.ker (lambdaC lam) := by
        rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        exact LinearMap.mem_ker.mpr (hrowzero A hAq hArank i)
      exact LinearMap.mem_ker.mp (hle hx)
    have hlambdaD_zero : lambdaD lam = 0 := by
      obtain ⟨b', c', hb'col, hc'row, hrank⟩ :=
        exists_border_completion_one_rank_le_two hA0r
      let Bcorner : borderU F2 :=
        ⟨borderCompletion (0 : Mat6 F2) b' c' 1,
          (mem_borderU _).mpr (topLeft_borderCompletion_zero b' c' 1)⟩
      have hBrank : (emb6to7 A0.1 + Bcorner.1).rank ≤ 2 := by
        have hEq : emb6to7 A0.1 + Bcorner.1 =
            borderCompletion A0.1 b' c' 1 :=
          (borderCompletion_eq_emb_add A0.1 b' c' 1).symm
        rw [hEq]
        exact hrank
      have hlamB := hlambda_zero_of_rank A0 hA0q hA0r Bcorner hBrank
      have hbx : (fun i : Fin 6 => Bcorner.1 (Fin.castLE sixLEseven i) 6) = b' := by
        funext i
        simp [Bcorner, borderCompletion, Fin.castLE]
      have hby : (fun j : Fin 6 => Bcorner.1 6 (Fin.castLE sixLEseven j)) = c' := by
        funext j
        simp [Bcorner, borderCompletion, Fin.castLE]
      have hB66 : Bcorner.1 6 6 = 1 := by
        simp [Bcorner, borderCompletion]
      have hdecomp := lambda_apply_decomp lam Bcorner
      rw [hbx, hby, hB66] at hdecomp
      rw [hspan_col A0 hA0q hA0r b' hb'col,
        hspan_row A0 hA0q hA0r c' hc'row] at hdecomp
      rw [one_mul, zero_add, zero_add] at hdecomp
      rw [← hdecomp]
      exact hlamB
    have hpair : lambdaB lam ≠ 0 ∨ lambdaC lam ≠ 0 := by
      by_cases hb0 : lambdaB lam = 0
      · right
        intro hc0
        have hb0' : ∀ x, lambdaB lam x = 0 := by
          intro x; rw [hb0]; rfl
        have hc0' : ∀ y, lambdaC lam y = 0 := by
          intro y; rw [hc0]; rfl
        have hlam0 : lam = 0 := by
          refine LinearMap.ext fun B => ?_
          rw [lambda_apply_decomp lam B, hb0', hc0', hlambdaD_zero]
          simp [mul_zero, add_zero]
        have h0 : lam B0 = 0 := by
          rw [hlam0]
          rfl
        have h10 : (1 : F2) = 0 := hlamB0.symm.trans h0
        exact absurd h10 (by norm_num)
      · exact Or.inl hb0
    refine ⟨lambdaB lam, lambdaC lam, hpair, ?_⟩
    intro A hAq hArank
    exact (mem_MSet).mpr ⟨hcolzero A hAq hArank, hrowzero A hAq hArank⟩
  · refine ⟨coord6 0, 0, Or.inl ?_, ?_⟩
    · intro hzero
      have hval := congrArg (fun g : Module.Dual F2 (Fin 6 → F2) => g (stdVec6 0)) hzero
      simp [coord6, stdVec6] at hval
    · intro A hAq hArank
      exact absurd ⟨A, hAq, hArank⟩ hpt


/-- `cor:no-s0` together with the stated finite inputs implies `prop:no-s1`. -/
theorem prop_no_s1_of_inputs_corrected (h0 : cor_no_s0) (hro : lem_s1_rank_one)
    (hcod : S1CodimBound) (hrt : S1RankTwoAvoidCorrected) : prop_no_s1 := by
  intro π b hπsurj hb hdim hfib
  let W : Submodule F2 (Fin 3 → F2) :=
    LinearMap.range (π.comp (borderUtoVNF F2))
  have hWfin : Module.finrank F2 W = 1 := hdim
  have hquotW : Module.finrank F2 ((Fin 3 → F2) ⧸ W) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank W
    have h3 : Module.finrank F2 (Fin 3 → F2) = 3 := by
      rw [Module.finrank_fin_fun]
    rw [hWfin, h3] at h
    linarith
  let eQ : ((Fin 3 → F2) ⧸ W) ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq ((Fin 3 → F2) ⧸ W) (Fin 2 → F2)
      (by rw [hquotW, Module.finrank_fin_fun])
  let q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2) :=
    eQ.toLinearMap.comp (Submodule.mkQ W)
  have hqsurj : Function.Surjective q := by
    intro y
    obtain ⟨r, hr⟩ := eQ.surjective y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W r
    exact ⟨x, by simpa [q] using hr⟩
  have hqker : LinearMap.ker q = W := by
    ext x
    constructor
    · intro hx
      have h0 : eQ (Submodule.mkQ W x) = 0 := by
        have hx0 : q x = 0 := LinearMap.mem_ker.mp hx
        simpa [q] using hx0
      have hqx : Submodule.mkQ W x = 0 := eQ.map_eq_zero_iff.mp h0
      exact (Submodule.Quotient.mk_eq_zero W).mp hqx
    · intro hx
      change q x = 0
      have hqx : Submodule.mkQ W x = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr hx
      simp [q, hqx]
  have hc : q b ≠ 0 := by
    intro hq0
    have hbW : b ∈ W := by
      have hmemker : b ∈ LinearMap.ker q := by
        rw [LinearMap.mem_ker]
        exact hq0
      rw [hqker] at hmemker
      exact hmemker
    rcases LinearMap.mem_range.mp hbW with ⟨B, hBval⟩
    have hM : π (borderUtoVNF F2 B) = b := hBval
    have h3 := hfib (borderUtoVNF F2 B) hM
    have h2 := border_rank_le_two B.2
    change 3 ≤ (B.1).rank at h3
    change (B.1).rank ≤ 2 at h2
    linarith
  let πK : KNf F2 →ₗ[F2] (Fin 3 → F2) := π.comp (KNftoVNF F2)
  let ψ : KNf F2 →ₗ[F2] (Fin 2 → F2) := q.comp πK
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx⟩ := hqsurj y
    obtain ⟨M, hM⟩ := hπsurj x
    have hMdecomp : M.1 ∈ (KNf F2).map (emb6to7Linear F2) ⊔ borderU F2 := by
      rw [← VNF_eq_sup_emb_borderU]
      exact M.2
    rcases Submodule.mem_sup.mp hMdecomp with ⟨Aemb, hAemb, B, hB, hAB⟩
    rcases Submodule.mem_map.mp hAemb with ⟨A, hAK, rfl⟩
    refine ⟨⟨A, hAK⟩, ?_⟩
    have hB0 : q (π (borderUtoVNF F2 ⟨B, hB⟩)) = 0 := by
      have hmemker : π (borderUtoVNF F2 ⟨B, hB⟩) ∈ LinearMap.ker q := by
        rw [hqker]
        exact ⟨⟨B, hB⟩, rfl⟩
      exact LinearMap.mem_ker.mp hmemker
    have hMsplit : M = KNftoVNF F2 ⟨A, hAK⟩ +
        borderUtoVNF F2 ⟨B, hB⟩ := by
      apply Subtype.ext
      change M.1 = emb6to7 A + B
      rw [← hAB]
      simp only [emb6to7Linear_apply]
    have hπM : π M = x := hM
    calc ψ ⟨A, hAK⟩ = q (π (KNftoVNF F2 ⟨A, hAK⟩)) := rfl
      _ = q (π (KNftoVNF F2 ⟨A, hAK⟩)) +
            q (π (borderUtoVNF F2 ⟨B, hB⟩)) := by
            rw [hB0, add_zero]
      _ = q (π M) := by rw [hMsplit, map_add, map_add]
      _ = q x := by rw [hπM]
      _ = y := hx
  obtain ⟨A0, hA0⟩ := hψsurj (q b)
  let DK : Submodule F2 (Mat6 F2) :=
    (LinearMap.ker ψ).map (KNf F2).subtype
  let SK : AffineSubspace F2 (Mat6 F2) :=
    AffineSubspace.mk' A0.1 DK
  have hSKmem : ∀ A : Mat6 F2,
      A ∈ SK ↔ ∃ hAK : A ∈ KNf F2, ψ ⟨A, hAK⟩ = q b := by
    intro A
    constructor
    · intro hA
      change A ∈ AffineSubspace.mk' A0.1 DK at hA
      rw [AffineSubspace.mem_mk'] at hA
      have hAdiff : A - A0.1 ∈ DK := hA
      rcases Submodule.mem_map.mp hAdiff with ⟨d, hdker, hdeq⟩
      have hdK : d.1 ∈ KNf F2 := d.2
      have hAeq : A = A0.1 + d.1 := by
        have hdeq' : d.1 = A - A0.1 := hdeq
        calc A = A0.1 + (A - A0.1) := by abel
          _ = A0.1 + d.1 := by rw [hdeq']
      have hAK : A ∈ KNf F2 := by
        rw [hAeq]
        exact (KNf F2).add_mem A0.2 hdK
      refine ⟨hAK, ?_⟩
      let AK : KNf F2 := ⟨A, hAK⟩
      have hAKeq : AK = A0 + d := by
        apply Subtype.ext
        change A = A0.1 + d.1
        exact hAeq
      have hd0 : ψ d = 0 := LinearMap.mem_ker.mp hdker
      change ψ AK = q b
      rw [hAKeq, map_add, hd0, add_zero]
      exact hA0
    · rintro ⟨hAK, hψA⟩
      change A ∈ AffineSubspace.mk' A0.1 DK
      rw [AffineSubspace.mem_mk']
      change A - A0.1 ∈ DK
      let AK : KNf F2 := ⟨A, hAK⟩
      have hdiffK : AK - A0 ∈ LinearMap.ker ψ := by
        rw [LinearMap.mem_ker]
        rw [map_sub, hψA, hA0, sub_self]
      refine Submodule.mem_map.mpr ⟨AK - A0, hdiffK, ?_⟩
      rfl
  have hSKne : (↑SK : Set (Mat6 F2)).Nonempty :=
    ⟨A0.1, AffineSubspace.self_mem_mk' A0.1 DK⟩
  have hSKdir : Module.finrank F2 SK.direction = 29 := by
    rw [show SK.direction = DK by rw [AffineSubspace.direction_mk']]
    change Module.finrank F2 ((LinearMap.ker ψ).map (KNf F2).subtype) = 29
    rw [Submodule.finrank_map_subtype_eq (KNf F2) (LinearMap.ker ψ)]
    have hquot : Module.finrank F2 (LinearMap.range ψ) = 2 := by
      rw [LinearMap.range_eq_top.mpr hψsurj, finrank_top, Module.finrank_fin_fun]
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hquot, finrank_KNf] at hrk
    linarith
  -- The fixed `M_λ` containing all rank-two points of `SK`.
  obtain ⟨lb, lc, hlcne, hMSet⟩ :=
    hrt π b q hπsurj hb hdim hqsurj hqker hc hfib
  let MS : Submodule F2 (KNf F2) := MSet lb lc
  let DJ : Submodule F2 (Mat6 F2) := MS.map (KNf F2).subtype
  let ASub : AffineSubspace F2 (Mat6 F2) :=
    AffineSubspace.mk' (0 : Mat6 F2) DJ
  let T : AffineSubspace F2 (Mat6 F2) := SK ⊓ ASub
  have hDJfin : Module.finrank F2 DJ ≤ 26 := by
    have hmap := Submodule.finrank_map_subtype_eq (KNf F2) MS
    change Module.finrank F2 (MS.map (KNf F2).subtype) ≤ 26
    rw [hmap]
    exact hcod lb lc hlcne
  have hTdir_le : Module.finrank F2 T.direction ≤ 26 := by
    have hdirle : T.direction ≤ ASub.direction :=
      (AffineSubspace.direction_inf SK ASub).trans inf_le_right
    have hASdir : ASub.direction = DJ := AffineSubspace.direction_mk' 0 DJ
    rw [hASdir] at hdirle
    have hle : Module.finrank F2 T.direction ≤ Module.finrank F2 DJ :=
      Submodule.finrank_mono hdirle
    exact le_trans hle hDJfin
  have hltT : Module.finrank F2 T.direction <
      Module.finrank F2 SK.direction := by
    rw [hSKdir]
    exact lt_of_le_of_lt hTdir_le (by norm_num)
  obtain ⟨H, hHleSK, hHne, hHdirH, hHdisj⟩ :=
    exists_affine_hyperplane_disjoint SK T hSKne inf_le_left hltT
  have hHsubKNf : (↑H : Set (Mat6 F2)) ⊆ ↑(KNf F2) := by
    intro A hA
    rcases (hSKmem A).mp (hHleSK hA) with ⟨hAK, _⟩
    exact hAK
  have hHdir : Module.finrank F2 H.direction = 28 := by
    have hh := hHdirH
    rw [hSKdir] at hh
    linarith
  have hHavoid : AvoidsRankLe2 H := by
    intro A hAH
    by_contra hnot
    have hr3 : A.rank < 3 := Nat.lt_of_not_le hnot
    have hrle2 : A.rank ≤ 2 := Nat.lt_succ_iff.mp hr3
    have hASK : A ∈ SK := hHleSK hAH
    rcases (hSKmem A).mp hASK with ⟨hAK, hψA⟩
    let AK : KNf F2 := ⟨A, hAK⟩
    rcases nat_le_two_cases A.rank hrle2 with h0r | h1r | h2r
    · -- rank zero
      have hAzero : A = 0 := matrix_eq_zero_of_rank_zero h0r
      have hψ0 : ψ AK = 0 := by
        have hAK0 : AK = 0 := by
          apply Subtype.ext
          exact hAzero
        rw [hAK0, map_zero]
      rw [hψA] at hψ0
      exact hc hψ0
    · -- rank one
      exact (hro π b q hπsurj hb hdim hqsurj hqker hc hfib AK hψA) h1r
    · -- rank two
      have hAKmem : AK ∈ MSet lb lc := hMSet AK hψA h2r
      have hAinDJ : A ∈ DJ := by
        refine Submodule.mem_map.mpr ⟨AK, hAKmem, ?_⟩
        rfl
      have hAinASub : A ∈ ASub := by
        change A ∈ AffineSubspace.mk' (0 : Mat6 F2) DJ
        rw [AffineSubspace.mem_mk']
        simpa using hAinDJ
      have hAT : A ∈ T :=
        (AffineSubspace.mem_inf_iff A SK ASub).mpr ⟨hASK, hAinASub⟩
      exact hHdisj A hAH hAT
  exact h0 H hHsubKNf hHne hHdir hHavoid
end

end N11
end ZpdAffineRank
