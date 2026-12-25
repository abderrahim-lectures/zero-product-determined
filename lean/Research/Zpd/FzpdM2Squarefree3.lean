import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2SwarmBridge
import Research.Zpd.FzpdM2Deg4Squarefree

/-!
# Degree-three squarefree determinant criterion (`thm:squarefree`)

Adaptation of the `FzpdM2Deg4Squarefree` vanishing-ideal argument to ternary
forms `f_α` on `M₂(K)` over an algebraically closed field `K`.

The determinant polynomial `D(b,c) = det M(b,c)` of the linear map
`a ↦ f_α(a,b,c)` is homogeneous of total degree `8` in the eight entries of
`(b,c)`.  Given a functional `φ` vanishing on the zeros of `f_α`, the
row-replaced determinants `Δ_i(b,c)` vanish on `D = 0`, hence lie in the
radical of `(D)`, and squarefreeness of `D` yields `D ∣ Δ_i`.  Homogeneity
then gives constants `c_i` with `Δ_i = c_i D`, i.e. the coefficient row of
`φ` is a constant row combination of the rows of `M(b,c)`.  This yields
`φ = τ ∘ f_α`.
-/

open scoped BigOperators
open Matrix
open MvPolynomial
open Zpd.FzpdM2.Squarefree4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.Squarefree3

open Zpd.FzpdM2

variable {K : Type*} [Field K]

/-! ## Basic degree-three matrix/coordinate helpers -/

lemma vec3_eq_tr3 {X : Type*} (a b c : X) :
    (![a, b, c] : Fin 3 → X) = Zpd.tr3 a b c := by
  funext t
  fin_cases t <;> rfl

lemma update_tr3_0 (a b c x : M2 K) :
    Function.update (Zpd.tr3 a b c) 0 x = Zpd.tr3 x b c := by
  funext t
  fin_cases t <;> simp [Zpd.tr3]

lemma update_tr3_1 (a b c x : M2 K) :
    Function.update (Zpd.tr3 a b c) 1 x = Zpd.tr3 a x c := by
  funext t
  fin_cases t <;> simp [Zpd.tr3]

lemma update_tr3_2 (a b c x : M2 K) :
    Function.update (Zpd.tr3 a b c) 2 x = Zpd.tr3 a b x := by
  funext t
  fin_cases t <;> simp [Zpd.tr3]

lemma eval3_eq_sum_word3R (α : P3c K) (x : Fin 3 → M2 K) :
    eval3 α x = ∑ i : Fin 6, α (lexPos3 i) • word3R (Zpd.w i) x := by
  rw [eval3_eq_sum]
  rfl

lemma eval3_eq_toML3' (α : P3c K) (x : Fin 3 → M2 K) :
    Zpd.FZPDM2.toML3 (coeffP3 α) x = eval3 α x :=
  Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3 α x

/-! ## Coefficients of `eval3R` and the polynomial matrix `Mpoly` -/

def evalPoint2 (b c : M2 K) : PolyIdx2 → K
  | (0, i, j) => b i j
  | (1, i, j) => c i j

lemma eval_coord4_poly {σ : Type*} (f : σ → K)
    (X : Matrix (Fin 2) (Fin 2) (MvPolynomial σ K)) (r : Fin 4) :
    MvPolynomial.eval f (coord4 X r) = coord4 (Matrix.map X (MvPolynomial.eval f)) r := by
  fin_cases r <;>
    simp [coord4, row4, col4, Matrix.map_apply]

lemma eval_eval3R_entry (f : PolyIdx2 → K) (α : P3c K)
    (x : Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx2 K)) (i j : Fin 2) :
    MvPolynomial.eval f (eval3R α x i j) =
      eval3 α (fun k => Matrix.map (x k) (MvPolynomial.eval f)) i j := by
  rw [eval3R, eval3_eq_sum_word3R]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    MvPolynomial.algebraMap_eq, eval_C]
  apply Finset.sum_congr rfl
  intro t _
  rw [word3R, word3R]
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

lemma eval_basisMat4_poly {σ : Type*} (f : σ → K) (s : Fin 4) :
    Matrix.map (basisMat4 (R := MvPolynomial σ K) s) (MvPolynomial.eval f) =
      basisMat4 (R := K) s := by
  ext i j
  simp only [Matrix.map_apply, basisMat4]
  split_ifs <;> simp only [map_one, map_zero, ite_true, ite_false]

lemma eval_polyMat2Var_0 (b c : M2 K) :
    Matrix.map (polyMat2Var (K := K) 0) (MvPolynomial.eval (evalPoint2 b c)) = b := by
  ext i j
  simp only [Matrix.map_apply, polyMat2Var, evalPoint2, eval_X]

lemma eval_polyMat2Var_1 (b c : M2 K) :
    Matrix.map (polyMat2Var (K := K) 1) (MvPolynomial.eval (evalPoint2 b c)) = c := by
  ext i j
  simp only [Matrix.map_apply, polyMat2Var, evalPoint2, eval_X]

lemma eval_Mpoly_apply (α : P3c K) (b c : M2 K) (r s : Fin 4) :
    MvPolynomial.eval (evalPoint2 b c) (Mpoly α r s) = M3Eval α b c r s := by
  rw [Mpoly, eval_coord4_poly, M3Eval]
  simp only [vec3_eq_tr3]
  congr 1
  ext i j
  rw [Matrix.map_apply, eval_eval3R_entry]
  have hx : (fun k : Fin 3 => Matrix.map
      ((Zpd.tr3 (basisMat4 (R := MvPolynomial PolyIdx2 K) s)
        (polyMat2Var (K := K) 0) (polyMat2Var 1)) k)
      (MvPolynomial.eval (evalPoint2 b c))) =
      Zpd.tr3 (basisMat4 (R := K) s) b c := by
    funext k
    fin_cases k <;>
      simp [Matrix.map_apply, eval_basisMat4_poly, eval_polyMat2Var_0, eval_polyMat2Var_1]
  rw [hx]

lemma D3Eval_eq_det (α : P3c K) (b c : M2 K) :
    D3Eval α b c = (M3Eval α b c).det := by
  change MvPolynomial.eval (evalPoint2 b c) (D3Poly α) = (M3Eval α b c).det
  rw [D3Poly, RingHom.map_det]
  have hmap : (MvPolynomial.eval (evalPoint2 b c)).mapMatrix (Mpoly α) =
      M3Eval α b c := by
    ext r s
    exact eval_Mpoly_apply α b c r s
  rw [hmap]

/-! ## Multilinear expansions and the coefficient polynomials -/

lemma eval3_slot0_sum (α : P3c K) (b c : M2 K) (v : Fin 4 → K) :
    eval3 α (Zpd.tr3 (∑ s : Fin 4, v s • basisMat4 (R := K) s) b c) =
      ∑ s : Fin 4, v s • eval3 α (Zpd.tr3 (basisMat4 (R := K) s) b c) := by
  let f : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) (M2 K) :=
    Zpd.FZPDM2.toML3 (coeffP3 α)
  have hf : ∀ x, f x = eval3 α x := fun x => eval3_eq_toML3' α x
  have hupd : Zpd.tr3 (∑ s : Fin 4, v s • basisMat4 (R := K) s) b c =
      Function.update (Zpd.tr3 (0 : M2 K) b c) 0
        (∑ s ∈ Finset.univ, v s • basisMat4 (R := K) s) := by
    rw [update_tr3_0]
  rw [← hf, hupd, MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MultilinearMap.map_update_smul]
  rw [update_tr3_0]
  rw [hf]
  simp only [RingHom.id_apply, smul_eq_mul]

lemma phi_slot0_decomp
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (a b c : M2 K) :
    φ (Zpd.tr3 a b c) =
      ∑ s : Fin 4, coord4 a s * φ (Zpd.tr3 (basisMat4 (R := K) s) b c) := by
  have hvec : Zpd.tr3 a b c =
      Zpd.tr3 (∑ s : Fin 4, coord4 a s • basisMat4 (R := K) s) b c :=
    congrArg (fun X : M2 K => Zpd.tr3 X b c) (basis4_decomp a)
  rw [hvec]
  have hupd : Zpd.tr3 (∑ s : Fin 4, coord4 a s • basisMat4 (R := K) s) b c =
      Function.update (Zpd.tr3 (0 : M2 K) b c) 0
        (∑ s ∈ Finset.univ, coord4 a s • basisMat4 (R := K) s) := by
    rw [update_tr3_0]
  rw [hupd, MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MultilinearMap.map_update_smul]
  rw [update_tr3_0]
  simp only [RingHom.id_apply, smul_eq_mul]

lemma phi_basis_expand_bc
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (a b c : M2 K) :
    φ (Zpd.tr3 a b c) =
      ∑ j : Fin 4, ∑ k : Fin 4,
        φ (Zpd.tr3 a (basisMat4 (R := K) j) (basisMat4 (R := K) k)) *
          (coord4 b j * coord4 c k) := by
  have h1 : φ (Zpd.tr3 a b c) =
      ∑ j : Fin 4, φ (Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j) c) := by
    have hupd : Zpd.tr3 a b c =
        Function.update (Zpd.tr3 a (0 : M2 K) c) 1
          (∑ j ∈ Finset.univ, coord4 b j • basisMat4 (R := K) j) := by
      rw [update_tr3_1]
      exact congrArg (fun X : M2 K => Zpd.tr3 a X c) (basis4_decomp b)
    rw [hupd, MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [update_tr3_1]
  rw [h1]
  apply Finset.sum_congr rfl
  intro j _
  have h2 : φ (Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j) c) =
      ∑ k : Fin 4,
        φ (Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j)
          (coord4 c k • basisMat4 (R := K) k)) := by
    have hupd : Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j) c =
        Function.update (Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j) (0 : M2 K)) 2
          (∑ k ∈ Finset.univ, coord4 c k • basisMat4 (R := K) k) := by
      rw [update_tr3_2]
      exact congrArg
        (fun X : M2 K => Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j) X)
        (basis4_decomp c)
    rw [hupd, MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [update_tr3_2]
  rw [h2]
  apply Finset.sum_congr rfl
  intro k _
  have hsm := MultilinearMap.map_smul_univ (f := φ) (σ := RingHom.id K)
    (c := fun t : Fin 3 =>
      match t with | 0 => (1 : K) | 1 => coord4 b j | 2 => coord4 c k)
    (m := Zpd.tr3 a (basisMat4 (R := K) j) (basisMat4 (R := K) k))
  have hvec : (fun t : Fin 3 =>
      (match t with | 0 => (1 : K) | 1 => coord4 b j | 2 => coord4 c k) •
        Zpd.tr3 a (basisMat4 (R := K) j) (basisMat4 (R := K) k) t) =
      Zpd.tr3 a (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k) := by
    funext t
    fin_cases t <;> simp [Zpd.tr3]
  rw [hvec] at hsm
  rw [hsm]
  simp only [RingHom.id_apply, Fin.prod_univ_three, smul_eq_mul]
  ring

noncomputable def ellPoly
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K) (s : Fin 4) :
    MvPolynomial PolyIdx2 K :=
  ∑ j : Fin 4, ∑ k : Fin 4,
    C (φ (Zpd.tr3 (basisMat4 (R := K) s) (basisMat4 (R := K) j)
        (basisMat4 (R := K) k))) *
      (X ((0 : Fin 2), row4 j, col4 j) *
        X ((1 : Fin 2), row4 k, col4 k))

lemma eval_ellPoly
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (b c : M2 K) (s : Fin 4) :
    MvPolynomial.eval (evalPoint2 b c) (ellPoly φ s) =
      φ (Zpd.tr3 (basisMat4 (R := K) s) b c) := by
  rw [phi_basis_expand_bc φ (basisMat4 (R := K) s) b c]
  rw [ellPoly]
  simp only [map_sum, map_mul, eval_C, eval_X, evalPoint2, coord4_eq_entry]

/-! ## Homogeneity of `D3Poly` and `deltaPoly` -/

lemma polyMat2Var_homogeneous (k : Fin 2) (i j : Fin 2) :
    (polyMat2Var (K := K) k i j).IsHomogeneous 1 := by
  simp only [polyMat2Var]
  exact MvPolynomial.isHomogeneous_X K (k, i, j)

lemma basisMat4_homogeneous2 {σ : Type*} (s : Fin 4) (i j : Fin 2) :
    (basisMat4 (R := MvPolynomial σ K) s i j).IsHomogeneous 0 := by
  simp only [basisMat4]
  split_ifs
  · exact MvPolynomial.isHomogeneous_one σ K
  · exact MvPolynomial.isHomogeneous_zero σ K 0

/-- Slot degree for a word in the degree-three determinant: slot `0` is the
constant basis matrix (degree `0`), slots `1,2` are variable `b,c` (degree `1`). -/
def degSlot3 (k : Fin 3) : ℕ := if k = 0 then 0 else 1

lemma degSlot3_sum_w (i : Fin 6) :
    degSlot3 (Zpd.w i 0) + degSlot3 (Zpd.w i 1) + degSlot3 (Zpd.w i 2) = 2 := by
  have hsum : (∑ t : Fin 3, degSlot3 (Zpd.w i t)) = ∑ t : Fin 3, degSlot3 t := by
    change (∑ t : Fin 3, degSlot3 ((Zpd.w i) t)) = _
    rw [Equiv.sum_comp (Zpd.w i) degSlot3]
  have h3 : (∑ t : Fin 3, degSlot3 t) = 2 := by
    simp [degSlot3, Fin.sum_univ_three]
  have hleft : (∑ t : Fin 3, degSlot3 (Zpd.w i t)) =
      degSlot3 (Zpd.w i 0) + degSlot3 (Zpd.w i 1) + degSlot3 (Zpd.w i 2) := by
    rw [Fin.sum_univ_three]
  rw [← hleft, hsum, h3]

lemma word3R_entry_isHomogeneous
    (x : Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx2 K))
    (d : Fin 3 → ℕ)
    (hx : ∀ k i j, (x k i j).IsHomogeneous (d k))
    (i : Fin 6) (r l : Fin 2) :
    (word3R (Zpd.w i) x r l).IsHomogeneous
      (d (Zpd.w i 0) + d (Zpd.w i 1) + d (Zpd.w i 2)) := by
  let a := Zpd.w i 0
  let b := Zpd.w i 1
  let c := Zpd.w i 2
  have h1 : ∀ u v, ((x a * x b) u v).IsHomogeneous (d a + d b) :=
    homogeneous_mul_matrix (x a) (x b) (hx a) (hx b)
  have h2 : ∀ u v, (((x a * x b) * x c) u v).IsHomogeneous (d a + d b + d c) :=
    homogeneous_mul_matrix (x a * x b) (x c) h1 (hx c)
  have heq : word3R (Zpd.w i) x = ((x a * x b) * x c) := by
    simp only [word3R, a, b, c, mul_assoc]
  rw [heq]
  exact h2 r l

lemma Mpoly_entry_isHomogeneous (α : P3c K) (r s : Fin 4) :
    (Mpoly α r s).IsHomogeneous 2 := by
  let x : Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx2 K) :=
    Zpd.tr3 (basisMat4 (R := MvPolynomial PolyIdx2 K) s)
      (polyMat2Var 0) (polyMat2Var 1)
  have hx : ∀ k i j, (x k i j).IsHomogeneous (degSlot3 k) := by
    intro k i j
    fin_cases k
    · exact basisMat4_homogeneous2 s i j
    · exact polyMat2Var_homogeneous 0 i j
    · exact polyMat2Var_homogeneous 1 i j
  have hpoly : (Mpoly α) r s =
      ∑ i : Fin 6, C (α (lexPos3 i)) *
        (word3R (Zpd.w i) x (row4 r) (col4 r)) := by
    rw [Mpoly, coord4_eq_entry]
    have hxfun : (![basisMat4 (R := MvPolynomial PolyIdx2 K) s,
        polyMat2Var (K := K) 0, polyMat2Var 1] :
          Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx2 K)) = x :=
      vec3_eq_tr3 _ _ _
    rw [hxfun]
    simp only [eval3R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      MvPolynomial.algebraMap_eq]
  rw [hpoly]
  apply IsHomogeneous.sum
  intro i _
  have hw := word3R_entry_isHomogeneous x degSlot3 hx i
    (row4 r) (col4 r)
  have hw2 : (word3R (Zpd.w i) x (row4 r) (col4 r)).IsHomogeneous 2 := by
    simpa only [degSlot3_sum_w i] using hw
  exact hw2.C_mul (α (lexPos3 i))

lemma ellPoly_isHomogeneous
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (s : Fin 4) : (ellPoly φ s).IsHomogeneous 2 := by
  rw [ellPoly]
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  have h0 : (X ((0 : Fin 2), row4 j, col4 j) :
      MvPolynomial PolyIdx2 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K ((0 : Fin 2), row4 j, col4 j)
  have h1 : (X ((1 : Fin 2), row4 k, col4 k) :
      MvPolynomial PolyIdx2 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K ((1 : Fin 2), row4 k, col4 k)
  have h01 : (X ((0 : Fin 2), row4 j, col4 j) *
      X ((1 : Fin 2), row4 k, col4 k) :
        MvPolynomial PolyIdx2 K).IsHomogeneous (1 + 1) := h0.mul h1
  have h012 : (X ((0 : Fin 2), row4 j, col4 j) *
      X ((1 : Fin 2), row4 k, col4 k) :
        MvPolynomial PolyIdx2 K).IsHomogeneous 2 := by
    simpa using h01
  exact h012.C_mul _

lemma D3Poly_isHomogeneous (α : P3c K) : (D3Poly α).IsHomogeneous 8 := by
  rw [D3Poly]
  have h := det_isHomogeneous4 (Mpoly α) (d := 2)
    (fun r s => Mpoly_entry_isHomogeneous α r s)
  have h42 : (4 : ℕ) * 2 = 8 := by norm_num
  rwa [h42] at h

noncomputable def deltaPoly (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K) (i : Fin 4) :
    MvPolynomial PolyIdx2 K :=
  Matrix.det ((Mpoly α).updateRow i (fun s => ellPoly φ s))

lemma deltaPoly_eval (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (i : Fin 4) (b c : M2 K) :
    MvPolynomial.eval (evalPoint2 b c) (deltaPoly α φ i) =
      ((M3Eval α b c).updateRow i
        (fun s => φ (Zpd.tr3 (basisMat4 (R := K) s) b c))).det := by
  rw [deltaPoly, RingHom.map_det]
  have hmap : (MvPolynomial.eval (evalPoint2 b c)).mapMatrix
      ((Mpoly α).updateRow i (fun s => ellPoly φ s)) =
      (M3Eval α b c).updateRow i
        (fun s => φ (Zpd.tr3 (basisMat4 (R := K) s) b c)) := by
    ext r s
    by_cases hr : r = i
    · subst hr
      simp only [Matrix.updateRow_self, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact eval_ellPoly φ b c s
    · simp only [Matrix.updateRow_ne hr, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact eval_Mpoly_apply α b c r s
  rw [hmap]

lemma updateRow_Mpoly_entry_isHomogeneous (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (i : Fin 4) (r s : Fin 4) :
    (((Mpoly α).updateRow i (fun s => ellPoly φ s)) r s).IsHomogeneous 2 := by
  by_cases hr : r = i
  · subst hr
    rw [Matrix.updateRow_self]
    exact ellPoly_isHomogeneous φ s
  · rw [Matrix.updateRow_ne hr]
    exact Mpoly_entry_isHomogeneous α r s

lemma deltaPoly_isHomogeneous (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K) (i : Fin 4) :
    (deltaPoly α φ i).IsHomogeneous 8 := by
  rw [deltaPoly]
  have h := det_isHomogeneous4
    ((Mpoly α).updateRow i (fun s => ellPoly φ s)) (d := 2)
    (fun r s => updateRow_Mpoly_entry_isHomogeneous α φ i r s)
  have h42 : (4 : ℕ) * 2 = 8 := by norm_num
  rwa [h42] at h

lemma M3Eval_apply_tr3 (α : P3c K) (b c : M2 K) (r s : Fin 4) :
    M3Eval α b c r s =
      coord4 (eval3 α (Zpd.tr3 (basisMat4 (R := K) s) b c)) r := by
  rw [M3Eval]
  simp only [vec3_eq_tr3]

lemma ellVec_dot_eq_zero_of_M3_mulVec_eq_zero
    (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K)
    (hφ : ∀ x : Fin 3 → M2 K, eval3 α x = 0 → φ x = 0)
    (b c : M2 K) (v : Fin 4 → K) (hv : M3Eval α b c *ᵥ v = 0) :
    (fun s : Fin 4 => φ (Zpd.tr3 (basisMat4 (R := K) s) b c)) ⬝ᵥ v = 0 := by
  let d : M2 K := ∑ s : Fin 4, v s • basisMat4 (R := K) s
  have hlin := eval3_slot0_sum α b c v
  have hcoord : ∀ r : Fin 4, coord4 (eval3 α (Zpd.tr3 d b c)) r = 0 := by
    intro r
    have hval : coord4 (eval3 α (Zpd.tr3 d b c)) r =
        ∑ s : Fin 4, v s * coord4 (eval3 α
          (Zpd.tr3 (basisMat4 (R := K) s) b c)) r := by
      change coord4 (eval3 α (Zpd.tr3 (∑ s : Fin 4, v s • basisMat4 (R := K) s) b c)) r = _
      rw [hlin, coord4_eq_entry]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [coord4_eq_entry]
    rw [hval]
    calc (∑ s : Fin 4, v s * coord4 (eval3 α
            (Zpd.tr3 (basisMat4 (R := K) s) b c)) r)
        = ∑ s : Fin 4, M3Eval α b c r s * v s := by
          apply Finset.sum_congr rfl
          intro s _
          rw [M3Eval_apply_tr3]
          ring
      _ = (M3Eval α b c *ᵥ v) r := by
          simp only [Matrix.mulVec, dotProduct]
      _ = 0 := congrFun hv r
  have hzero : eval3 α (Zpd.tr3 d b c) = 0 :=
    eq_zero_of_coord4_zero _ hcoord
  have hφzero : φ (Zpd.tr3 d b c) = 0 := hφ _ hzero
  have hdec := phi_slot0_decomp φ d b c
  rw [hφzero] at hdec
  have hdcoord : ∀ s : Fin 4, coord4 d s = v s := fun s =>
    coord4_sum_smul_basis v s
  have hsum : ∑ s : Fin 4, v s * φ (Zpd.tr3 (basisMat4 (R := K) s) b c) = 0 := by
    calc (∑ s : Fin 4, v s * φ (Zpd.tr3 (basisMat4 (R := K) s) b c))
        = ∑ s : Fin 4, coord4 d s * φ (Zpd.tr3 (basisMat4 (R := K) s) b c) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [hdcoord s]
      _ = 0 := hdec.symm
  calc (fun s : Fin 4 => φ (Zpd.tr3 (basisMat4 (R := K) s) b c)) ⬝ᵥ v
      = ∑ s : Fin 4, φ (Zpd.tr3 (basisMat4 (R := K) s) b c) * v s := by
        simp only [dotProduct]
    _ = ∑ s : Fin 4, v s * φ (Zpd.tr3 (basisMat4 (R := K) s) b c) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = 0 := hsum

lemma deltaPoly_mem_vanishingIdeal (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K) (i : Fin 4)
    (hφ : ∀ x : Fin 3 → M2 K, eval3 α x = 0 → φ x = 0) :
    deltaPoly α φ i ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus K (Ideal.span ({D3Poly α} : Set (MvPolynomial PolyIdx2 K)))) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  let b : M2 K := fun i j => x ((0 : Fin 2), i, j)
  let c : M2 K := fun i j => x ((1 : Fin 2), i, j)
  have hxeq : x = evalPoint2 b c := by
    funext q
    rcases q with ⟨k, i, j⟩
    fin_cases k <;> rfl
  have hDmem : D3Poly α ∈ Ideal.span ({D3Poly α} : Set (MvPolynomial PolyIdx2 K)) :=
    Ideal.subset_span (by simp only [Set.mem_singleton_iff])
  have hDzero_aeval : MvPolynomial.aeval x (D3Poly α) = 0 :=
    (MvPolynomial.mem_zeroLocus_iff).mp hx (D3Poly α) hDmem
  have hDzero_eval : MvPolynomial.eval x (D3Poly α) = 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hDzero_aeval
  have hDval : D3Eval α b c = 0 := by
    have h1 : D3Eval α b c = MvPolynomial.eval (evalPoint2 b c) (D3Poly α) := rfl
    rw [h1, ← hxeq]
    exact hDzero_eval
  have hdet : (M3Eval α b c).det = 0 := by
    rw [← D3Eval_eq_det]
    exact hDval
  have hker : ∀ v : Fin 4 → K, M3Eval α b c *ᵥ v = 0 →
      (fun s : Fin 4 => φ (Zpd.tr3 (basisMat4 (R := K) s) b c)) ⬝ᵥ v = 0 :=
    fun v hv => ellVec_dot_eq_zero_of_M3_mulVec_eq_zero α φ hφ b c v hv
  have hdelta_det : ((M3Eval α b c).updateRow i
      (fun s => φ (Zpd.tr3 (basisMat4 (R := K) s) b c))).det = 0 :=
    det_updateRow_eq_zero_of_det_eq_zero_of_vanishes_ker
      (M3Eval α b c) i
      (fun s => φ (Zpd.tr3 (basisMat4 (R := K) s) b c)) hker hdet
  have hdelta_eval : MvPolynomial.eval x (deltaPoly α φ i) = 0 := by
    rw [hxeq, deltaPoly_eval]
    exact hdelta_det
  simpa only [MvPolynomial.aeval_eq_eval] using hdelta_eval

lemma D3Poly_dvd_deltaPoly [IsAlgClosed K] (α : P3c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K) (i : Fin 4)
    (hsq : Squarefree (D3Poly α))
    (hφ : ∀ x : Fin 3 → M2 K, eval3 α x = 0 → φ x = 0) :
    D3Poly α ∣ deltaPoly α φ i := by
  have hmem := deltaPoly_mem_vanishingIdeal α φ i hφ
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  rw [Ideal.mem_radical_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  have hpow : D3Poly α ∣ (deltaPoly α φ i) ^ n := by
    rwa [Ideal.mem_span_singleton] at hn
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero] at hpow
    exact (isUnit_of_dvd_one hpow).dvd
  · exact (hsq.dvd_pow_iff_dvd hn0).mp hpow

lemma exists_const_of_homogeneous_dvd' {σ : Type*} {D Δ : MvPolynomial σ K}
    {d : ℕ} (hD : D.IsHomogeneous d) (hDne : D ≠ 0)
    (hΔ : Δ.IsHomogeneous d) (hdvd : D ∣ Δ) :
    ∃ c : K, Δ = C c * D := by
  obtain ⟨q, rfl⟩ := hdvd
  by_cases hq : q = 0
  · refine ⟨0, ?_⟩
    rw [hq, mul_zero, map_zero, zero_mul]
  · have hprodne : D * q ≠ 0 := mul_ne_zero hDne hq
    have hdeg_mul : (D * q).totalDegree = D.totalDegree + q.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hDne hq
    have hDdeg : D.totalDegree = d := hD.totalDegree hDne
    have hΔdeg : (D * q).totalDegree = d := hΔ.totalDegree hprodne
    have hqdeg : q.totalDegree = 0 := by
      have h12 : (d : ℕ) = d + q.totalDegree := by
        calc (d : ℕ) = (D * q).totalDegree := hΔdeg.symm
          _ = D.totalDegree + q.totalDegree := hdeg_mul
          _ = d + q.totalDegree := by rw [hDdeg]
      have h13 : (d : ℕ) + q.totalDegree = d + 0 := by
        simpa only [Nat.add_zero] using h12.symm
      exact Nat.add_left_cancel h13
    have hqC : q = C (q.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hqdeg
    refine ⟨q.coeff 0, ?_⟩
    calc D * q = D * C (q.coeff 0) := congrArg (fun z => D * z) hqC
      _ = C (q.coeff 0) * D := mul_comm _ _

lemma coord4_eval3_tr3_eq (α : P3c K) (a b c : M2 K) (r : Fin 4) :
    coord4 (eval3 α (Zpd.tr3 a b c)) r =
      ∑ s : Fin 4, coord4 a s * M3Eval α b c r s := by
  have hvec : Zpd.tr3 a b c =
      Zpd.tr3 (∑ s : Fin 4, coord4 a s • basisMat4 (R := K) s) b c :=
    congrArg (fun X : M2 K => Zpd.tr3 X b c) (basis4_decomp a)
  rw [hvec, eval3_slot0_sum]
  rw [coord4_eq_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [M3Eval_apply_tr3, coord4_eq_entry]

lemma squarefree3_aux [IsAlgClosed K] (α : P3c K)
    (hsq : Squarefree (D3Poly α)) :
    ∀ φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K,
      (∀ x : Fin 3 → M2 K, eval3 α x = 0 → φ x = 0) →
      ∃ τ : M2 K →ₗ[K] K, ∀ x : Fin 3 → M2 K, φ x = τ (eval3 α x) := by
  have : Infinite K := inferInstance
  intro φ hφ
  have hDne : D3Poly α ≠ 0 := hsq.ne_zero
  have hc : ∀ i : Fin 4, ∃ c : K, deltaPoly α φ i = C c * D3Poly α := by
    intro i
    exact exists_const_of_homogeneous_dvd' (D3Poly_isHomogeneous α) hDne
      (deltaPoly_isHomogeneous α φ i) (D3Poly_dvd_deltaPoly α φ i hsq hφ)
  choose c hcval using hc
  let P : Fin 4 → MvPolynomial PolyIdx2 K := fun s =>
    ellPoly φ s - ∑ r : Fin 4, C (c r) * Mpoly α r s
  have hP0 : ∀ s : Fin 4, P s = 0 := by
    intro s
    have hmulzero : D3Poly α * P s = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hDx : MvPolynomial.eval x (D3Poly α) = 0
      · rw [hDx, zero_mul]
      · let b : M2 K := fun i j => x ((0 : Fin 2), i, j)
        let cM : M2 K := fun i j => x ((1 : Fin 2), i, j)
        have hxeq : x = evalPoint2 b cM := by
          funext q
          rcases q with ⟨k, i, j⟩
          fin_cases k <;> rfl
        let M : Matrix (Fin 4) (Fin 4) K := M3Eval α b cM
        let l : Fin 4 → K := fun s => φ (Zpd.tr3 (basisMat4 (R := K) s) b cM)
        have hDm : MvPolynomial.eval x (D3Poly α) = M.det := by
          rw [hxeq]
          change D3Eval α b cM = M.det
          exact D3Eval_eq_det α b cM
        have hdet : M.det ≠ 0 := by
          rw [← hDm]
          exact hDx
        have hz : ∀ i : Fin 4, (l ᵥ* M⁻¹) i = c i := by
          intro i
          have hci := congrArg (MvPolynomial.eval x) (hcval i)
          have hleft : MvPolynomial.eval x (deltaPoly α φ i) =
              (M.updateRow i l).det := by
            rw [hxeq]
            exact deltaPoly_eval α φ i b cM
          have hright : MvPolynomial.eval x (C (c i) * D3Poly α) =
              c i * M.det := by
            rw [map_mul, MvPolynomial.eval_C, hDm]
          have hEq : (M.updateRow i l).det = c i * M.det := by
            rw [← hleft, hci, hright]
          have hcram := det_updateRow_eq_det_mul_vecMul_inv M i l hdet
          have h2 : M.det * (l ᵥ* M⁻¹) i = M.det * c i := by
            rw [← hcram, hEq, mul_comm]
          exact mul_left_cancel₀ hdet h2
        have hell_s : MvPolynomial.eval x (ellPoly φ s) = l s := by
          rw [hxeq]
          exact eval_ellPoly φ b cM s
        have hsum_eval : MvPolynomial.eval x
            (∑ r : Fin 4, C (c r) * Mpoly α r s) =
            ∑ r : Fin 4, c r * M r s := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [map_mul, MvPolynomial.eval_C]
          have hT : MvPolynomial.eval x (Mpoly α r s) = M r s := by
            rw [hxeq]
            exact eval_Mpoly_apply α b cM r s
          rw [hT]
        have hl_eq : l s = ∑ r : Fin 4, c r * M r s := by
          have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
          have hzM : (l ᵥ* M⁻¹) ᵥ* M = l := by
            calc (l ᵥ* M⁻¹) ᵥ* M = l ᵥ* (M⁻¹ * M) := by rw [Matrix.vecMul_vecMul]
              _ = l ᵥ* (1 : Matrix (Fin 4) (Fin 4) K) := by
                    rw [Matrix.nonsing_inv_mul M hunit]
              _ = l := by rw [Matrix.vecMul_one]
          have hls : l s = ∑ r : Fin 4, (l ᵥ* M⁻¹) r * M r s := by
            conv_lhs => rw [← hzM]
            simp only [Matrix.vecMul, dotProduct]
          rw [hls]
          apply Finset.sum_congr rfl
          intro r _
          rw [hz r]
        have hPeval : MvPolynomial.eval x (P s) = 0 := by
          change MvPolynomial.eval x
            (ellPoly φ s - ∑ r : Fin 4, C (c r) * Mpoly α r s) = 0
          rw [map_sub, hell_s, hsum_eval, hl_eq, sub_self]
        rw [hPeval, mul_zero]
    exact (mul_eq_zero.mp hmulzero).resolve_left hDne
  have hell_poly : ∀ s : Fin 4,
      ellPoly φ s = ∑ r : Fin 4, C (c r) * Mpoly α r s := by
    intro s
    exact sub_eq_zero.mp (hP0 s)
  have hell_eval : ∀ (b cM : M2 K) (s : Fin 4),
      φ (Zpd.tr3 (basisMat4 (R := K) s) b cM) =
        ∑ r : Fin 4, c r * M3Eval α b cM r s := by
    intro b cM s
    have h := congrArg (MvPolynomial.eval (evalPoint2 b cM)) (hell_poly s)
    simpa only [map_sum, map_mul, MvPolynomial.eval_C, eval_Mpoly_apply,
      eval_ellPoly] using h
  let τ : M2 K →ₗ[K] K :=
    { toFun := fun X => ∑ r : Fin 4, c r * coord4 X r
      map_add' := by
        intro X Y
        simp only [coord4_eq_entry, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t X
        simp only [coord4_eq_entry, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp only [RingHom.id_apply]
        ring }
  refine ⟨τ, ?_⟩
  intro x
  have hxvec : x = Zpd.tr3 (x 0) (x 1) (x 2) := by
    funext t
    fin_cases t <;> rfl
  rw [hxvec]
  set a : M2 K := x 0
  set b : M2 K := x 1
  set cM : M2 K := x 2
  have hφdec : φ (Zpd.tr3 a b cM) =
      ∑ s : Fin 4, coord4 a s * (∑ r : Fin 4, c r * M3Eval α b cM r s) := by
    rw [phi_slot0_decomp]
    apply Finset.sum_congr rfl
    intro s _
    rw [hell_eval b cM s]
  calc φ (Zpd.tr3 a b cM)
      = ∑ s : Fin 4, coord4 a s * (∑ r : Fin 4, c r * M3Eval α b cM r s) := hφdec
    _ = ∑ s : Fin 4, ∑ r : Fin 4, coord4 a s * (c r * M3Eval α b cM r s) := by
        simp only [Finset.mul_sum]
    _ = ∑ r : Fin 4, ∑ s : Fin 4, c r * (coord4 a s * M3Eval α b cM r s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = ∑ r : Fin 4, c r * (∑ s : Fin 4, coord4 a s * M3Eval α b cM r s) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
    _ = ∑ r : Fin 4, c r * coord4 (eval3 α (Zpd.tr3 a b cM)) r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [coord4_eval3_tr3_eq]
    _ = τ (eval3 α (Zpd.tr3 a b cM)) := rfl

lemma isFZPD3_of_eval3 (α : P3c K)
    (h : ∀ φ : MultilinearMap (RingHom.id K) (fun _ : Fin 3 => M2 K) K,
      (∀ x : Fin 3 → M2 K, eval3 α x = 0 → φ x = 0) →
      ∃ τ : M2 K →ₗ[K] K, ∀ x : Fin 3 → M2 K, φ x = τ (eval3 α x)) :
    IsFZPD3 α := by
  rw [Zpd.FZPDM2.M7.isFZPD3_iff_toML3]
  intro φ hφ
  obtain ⟨τ, hτ⟩ := h φ (by
    intro x hx
    apply hφ
    rw [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
    exact hx)
  refine ⟨τ, fun x => ?_⟩
  rw [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
  exact hτ x

end Zpd.FzpdM2.Squarefree3

namespace Zpd.FzpdM2

/-- Theorem `thm:squarefree` of the paper: over an algebraically closed field,
a ternary form whose determinant polynomial `D(b,c)` is nonzero and squarefree
(with dense rank-three locus, a redundant hypothesis) is `f`-zpd. -/
theorem paper_thm_squarefree : Statement_squarefree := by
  intro F _ _ α _ hsq _
  exact Zpd.FzpdM2.Squarefree3.isFZPD3_of_eval3 α
    (Zpd.FzpdM2.Squarefree3.squarefree3_aux α hsq)

end Zpd.FzpdM2
