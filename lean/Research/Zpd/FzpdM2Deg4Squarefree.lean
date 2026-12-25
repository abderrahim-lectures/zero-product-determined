import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Radical.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

open scoped BigOperators
open Matrix
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.Squarefree4

open Zpd.FzpdM2

variable {K : Type*} [Field K] {σ : Type*}

def row4 : Fin 4 → Fin 2 | 0 => 0 | 1 => 0 | 2 => 1 | _ => 1
def col4 : Fin 4 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | _ => 1

lemma coord4_eq_entry {R : Type*} [CommSemiring R]
    (X : Matrix (Fin 2) (Fin 2) R) (r : Fin 4) :
    coord4 X r = X (row4 r) (col4 r) := by fin_cases r <;> rfl

lemma basis4_decomp (a : M2 K) :
    a = ∑ r : Fin 4, coord4 a r • basisMat4 (R := K) r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coord4, row4, col4, basisMat4, Fin.sum_univ_four, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]

lemma coord4_basisMat4 (r s : Fin 4) :
    coord4 (basisMat4 (R := K) s) r = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;> simp [coord4, row4, col4, basisMat4]

lemma basisMat4_entry (r s : Fin 4) :
    (basisMat4 (R := K) s) (row4 r) (col4 r) = if r = s then 1 else 0 := by
  rw [← coord4_eq_entry (basisMat4 (R := K) s) r, coord4_basisMat4]

lemma update_tr4_0 (a b c d x : M2 K) :
    Function.update (Zpd.M2Deg4.tr4 a b c d) 0 x = Zpd.M2Deg4.tr4 x b c d := by
  funext t; fin_cases t <;> simp [Zpd.M2Deg4.tr4]
lemma update_tr4_1 (a b c d x : M2 K) :
    Function.update (Zpd.M2Deg4.tr4 a b c d) 1 x = Zpd.M2Deg4.tr4 a x c d := by
  funext t; fin_cases t <;> simp [Zpd.M2Deg4.tr4]
lemma update_tr4_2 (a b c d x : M2 K) :
    Function.update (Zpd.M2Deg4.tr4 a b c d) 2 x = Zpd.M2Deg4.tr4 a b x d := by
  funext t; fin_cases t <;> simp [Zpd.M2Deg4.tr4]
lemma update_tr4_3 (a b c d x : M2 K) :
    Function.update (Zpd.M2Deg4.tr4 a b c d) 3 x = Zpd.M2Deg4.tr4 a b c x := by
  funext t; fin_cases t <;> simp [Zpd.M2Deg4.tr4]

lemma multilinear_expand4
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (a b c d : M2 K) :
    φ (Zpd.M2Deg4.tr4 a b c d) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        φ (Zpd.M2Deg4.tr4 (basisMat4 (R := K) i) (basisMat4 j)
            (basisMat4 k) (basisMat4 l)) *
          (coord4 a i * coord4 b j * coord4 c k * coord4 d l) := by
  -- expand slot 0
  have h0 : φ (Zpd.M2Deg4.tr4 a b c d) =
      ∑ i : Fin 4, φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i) b c d) := by
    have h := MultilinearMap.map_update_sum (f := φ) (t := Finset.univ) (i := 0)
      (g := fun i : Fin 4 => coord4 a i • basisMat4 (R := K) i)
      (m := Zpd.M2Deg4.tr4 0 b c d)
    have hleft : Zpd.M2Deg4.tr4 a b c d =
        Function.update (Zpd.M2Deg4.tr4 (0 : M2 K) b c d) 0
          (∑ i ∈ Finset.univ, coord4 a i • basisMat4 (R := K) i) := by
      rw [← basis4_decomp a, update_tr4_0]
    rw [hleft, h]
    simpa only [update_tr4_0] using h
  rw [h0]
  apply Finset.sum_congr rfl; intro i _
  have h1 : φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i) b c d) =
      ∑ j : Fin 4, φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j) c d) := by
    have h := MultilinearMap.map_update_sum (f := φ) (t := Finset.univ) (i := 1)
      (g := fun j : Fin 4 => coord4 b j • basisMat4 (R := K) j)
      (m := Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i) 0 c d)
    have hleft : Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i) b c d =
        Function.update (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i) 0 c d) 1
          (∑ j ∈ Finset.univ, coord4 b j • basisMat4 (R := K) j) := by
      rw [← basis4_decomp b, update_tr4_1]
    rw [hleft, h]
    simpa only [update_tr4_1] using h
  rw [h1]
  apply Finset.sum_congr rfl; intro j _
  have h2 : φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j) c d) =
      ∑ k : Fin 4, φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k) d) := by
    have h := MultilinearMap.map_update_sum (f := φ) (t := Finset.univ) (i := 2)
      (g := fun k : Fin 4 => coord4 c k • basisMat4 (R := K) k)
      (m := Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j) 0 d)
    have hleft : Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j) c d =
        Function.update (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
          (coord4 b j • basisMat4 (R := K) j) 0 d) 2
          (∑ k ∈ Finset.univ, coord4 c k • basisMat4 (R := K) k) := by
      rw [← basis4_decomp c, update_tr4_2]
    rw [hleft, h]
    simpa only [update_tr4_2] using h
  rw [h2]
  apply Finset.sum_congr rfl; intro k _
  have h3 : φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k) d) =
      ∑ l : Fin 4, φ (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k)
        (coord4 d l • basisMat4 (R := K) l)) := by
    have h := MultilinearMap.map_update_sum (f := φ) (t := Finset.univ) (i := 3)
      (g := fun l : Fin 4 => coord4 d l • basisMat4 (R := K) l)
      (m := Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k) 0)
    have hleft : Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k) d =
        Function.update (Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
          (coord4 b j • basisMat4 (R := K) j)
          (coord4 c k • basisMat4 (R := K) k) 0) 3
          (∑ l ∈ Finset.univ, coord4 d l • basisMat4 (R := K) l) := by
      rw [← basis4_decomp d, update_tr4_3]
    rw [hleft, h]
    simpa only [update_tr4_3] using h
  rw [h3]
  apply Finset.sum_congr rfl; intro l _
  -- pull out the four scalars
  have hsm := MultilinearMap.map_smul_univ (f := φ) (σ := RingHom.id K)
    (c := fun t : Fin 4 => match t with | 0 => coord4 a i | 1 => coord4 b j | 2 => coord4 c k | _ => coord4 d l)
    (m := Zpd.M2Deg4.tr4 (basisMat4 (R := K) i) (basisMat4 j) (basisMat4 k) (basisMat4 l))
  have hvec : (fun t : Fin 4 => (match t with | 0 => coord4 a i | 1 => coord4 b j | 2 => coord4 c k | _ => coord4 d l) •
      Zpd.M2Deg4.tr4 (basisMat4 (R := K) i) (basisMat4 j) (basisMat4 k) (basisMat4 l) t) =
      Zpd.M2Deg4.tr4 (coord4 a i • basisMat4 (R := K) i)
        (coord4 b j • basisMat4 (R := K) j)
        (coord4 c k • basisMat4 (R := K) k)
        (coord4 d l • basisMat4 (R := K) l) := by
    funext t; fin_cases t <;> simp [Zpd.M2Deg4.tr4]
  rw [hvec] at hsm
  rw [hsm]
  simp only [RingHom.id_apply, Fin.prod_univ_four, smul_eq_mul]
  ring


def evalPoint (a b c : M2 K) : PolyIdx3 → K
  | (0, i, j) => a i j
  | (1, i, j) => b i j
  | (2, i, j) => c i j

/-- Trilinear polynomial representing one coefficient of a 4-linear functional. -/
noncomputable def ellPoly
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K) (s : Fin 4) :
    MvPolynomial PolyIdx3 K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    C (φ (Zpd.M2Deg4.tr4 (basisMat4 (R := K) i) (basisMat4 j)
        (basisMat4 k) (basisMat4 s))) *
      (X ((0 : Fin 3), row4 i, col4 i) *
        X ((1 : Fin 3), row4 j, col4 j) *
        X ((2 : Fin 3), row4 k, col4 k))

lemma eval_ellPoly
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (a b c : M2 K) (s : Fin 4) :
    eval (evalPoint a b c) (ellPoly φ s) =
      φ (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s)) := by
  rw [multilinear_expand4 φ a b c (basisMat4 (R := K) s)]
  rw [ellPoly]
  simp only [map_sum, map_mul, eval_C, eval_X, evalPoint, coord4_eq_entry]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_eq_single s]
  · simp only [basisMat4_entry, ite_true, mul_one]
  · intro l _ hls
    rw [basisMat4_entry, if_neg hls]
    simp only [mul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs


lemma homogeneous_mul_matrix {m n p : Type*} [Fintype n]
    (A : Matrix m n (MvPolynomial σ K)) (B : Matrix n p (MvPolynomial σ K))
    {d e : ℕ} (hA : ∀ i j, (A i j).IsHomogeneous d)
    (hB : ∀ j k, (B j k).IsHomogeneous e) :
    ∀ i k, ((A * B) i k).IsHomogeneous (d + e) := by
  intro i k
  rw [Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro j _
  exact (hA i j).mul (hB j k)

/-- Slot degree for a word matrix in the degree-four polynomial determinant:
the fourth slot is the constant basis matrix (degree 0), the first three are
variable matrices (degree 1). -/
def degSlot4 (k : Fin 4) : ℕ := if k = 3 then 0 else 1

lemma degSlot4_sum_w4 (j : Fin 24) :
    degSlot4 (Zpd.M2Deg4.w4 j 0) + degSlot4 (Zpd.M2Deg4.w4 j 1) +
      degSlot4 (Zpd.M2Deg4.w4 j 2) + degSlot4 (Zpd.M2Deg4.w4 j 3) = 3 := by
  let e : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (Zpd.M2Deg4.w4 j) (Zpd.FZPDM2.w4_bijective j)
  have hsum : (∑ t : Fin 4, degSlot4 (Zpd.M2Deg4.w4 j t)) = ∑ t : Fin 4, degSlot4 t := by
    change (∑ t : Fin 4, degSlot4 (e t)) = _
    rw [Equiv.sum_comp e]
  have h4 : (∑ t : Fin 4, degSlot4 t) = 3 := by
    simp [degSlot4, Fin.sum_univ_four]
  have hleft : (∑ t : Fin 4, degSlot4 (Zpd.M2Deg4.w4 j t)) =
      degSlot4 (Zpd.M2Deg4.w4 j 0) + degSlot4 (Zpd.M2Deg4.w4 j 1) +
        degSlot4 (Zpd.M2Deg4.w4 j 2) + degSlot4 (Zpd.M2Deg4.w4 j 3) := by
    rw [Fin.sum_univ_four]
  rw [← hleft, hsum, h4]

lemma word4R_entry_isHomogeneous
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial σ K))
    (d : Fin 4 → ℕ)
    (hx : ∀ k i j, (x k i j).IsHomogeneous (d k))
    (j : Fin 24) (i l : Fin 2) :
    (word4R j x i l).IsHomogeneous
      (d (Zpd.M2Deg4.w4 j 0) + d (Zpd.M2Deg4.w4 j 1) +
        d (Zpd.M2Deg4.w4 j 2) + d (Zpd.M2Deg4.w4 j 3)) := by
  let a := Zpd.M2Deg4.w4 j 0
  let b := Zpd.M2Deg4.w4 j 1
  let c := Zpd.M2Deg4.w4 j 2
  let e := Zpd.M2Deg4.w4 j 3
  have h1 : ∀ u v, ((x a * x b) u v).IsHomogeneous (d a + d b) :=
    homogeneous_mul_matrix (x a) (x b) (hx a) (hx b)
  have h2 : ∀ u v, (((x a * x b) * x c) u v).IsHomogeneous (d a + d b + d c) :=
    homogeneous_mul_matrix (x a * x b) (x c) h1 (hx c)
  have h3 : ∀ u v, ((((x a * x b) * x c) * x e) u v).IsHomogeneous
      (d a + d b + d c + d e) :=
    homogeneous_mul_matrix ((x a * x b) * x c) (x e) h2 (hx e)
  have heq : word4R j x = (((x a * x b) * x c) * x e) := by
    simp only [word4R, a, b, c, e, mul_assoc]
  rw [heq]
  exact h3 i l



lemma vec4_eq_tr4 {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) = Zpd.M2Deg4.tr4 a b c d := by
  funext t
  fin_cases t <;> rfl

lemma polyMat3Var_homogeneous (k : Fin 3) (i j : Fin 2) :
    (polyMat3Var (K := K) k i j).IsHomogeneous 1 := by
  simp only [polyMat3Var]
  exact MvPolynomial.isHomogeneous_X K (k, i, j)

lemma basisMat4_homogeneous (s : Fin 4) (i j : Fin 2) :
    (basisMat4 (R := MvPolynomial PolyIdx3 K) s i j).IsHomogeneous 0 := by
  simp only [basisMat4]
  split_ifs
  · exact MvPolynomial.isHomogeneous_one PolyIdx3 K
  · exact MvPolynomial.isHomogeneous_zero PolyIdx3 K 0

lemma Tpoly_entry_isHomogeneous (α : P4c K) (r s : Fin 4) :
    ((Tpoly α) r s).IsHomogeneous 3 := by
  let x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx3 K) :=
    Zpd.M2Deg4.tr4 (polyMat3Var (K := K) 0) (polyMat3Var 1) (polyMat3Var 2) (basisMat4 s)
  have hx : ∀ k i j, (x k i j).IsHomogeneous (degSlot4 k) := by
    intro k i j
    fin_cases k
    · exact polyMat3Var_homogeneous 0 i j
    · exact polyMat3Var_homogeneous 1 i j
    · exact polyMat3Var_homogeneous 2 i j
    · exact basisMat4_homogeneous s i j
  have hpoly : (Tpoly α) r s =
      ∑ j : Fin 24, C (α j) * word4R j x (row4 r) (col4 r) := by
    rw [Tpoly, coord4_eq_entry, vec4_eq_tr4]
    simp only [eval4R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [MvPolynomial.algebraMap_eq]
  rw [hpoly]
  apply IsHomogeneous.sum
  intro j _
  have hw := word4R_entry_isHomogeneous x degSlot4 hx j (row4 r) (col4 r)
  have hw3 : (word4R j x (row4 r) (col4 r)).IsHomogeneous 3 := by
    simpa only [degSlot4_sum_w4 j] using hw
  exact hw3.C_mul (α j)


/-- The polynomial representing one coefficient of a 4-linear functional is homogeneous of degree 3. -/
lemma ellPoly_isHomogeneous
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (s : Fin 4) : (ellPoly φ s).IsHomogeneous 3 := by
  rw [ellPoly]
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  have h0 : (X ((0 : Fin 3), row4 i, col4 i) :
      MvPolynomial PolyIdx3 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K ((0 : Fin 3), row4 i, col4 i)
  have h1 : (X ((1 : Fin 3), row4 j, col4 j) :
      MvPolynomial PolyIdx3 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K ((1 : Fin 3), row4 j, col4 j)
  have h2 : (X ((2 : Fin 3), row4 k, col4 k) :
      MvPolynomial PolyIdx3 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K ((2 : Fin 3), row4 k, col4 k)
  have h01 : (X ((0 : Fin 3), row4 i, col4 i) *
      X ((1 : Fin 3), row4 j, col4 j) : MvPolynomial PolyIdx3 K).IsHomogeneous (1 + 1) :=
    h0.mul h1
  have h012 : (X ((0 : Fin 3), row4 i, col4 i) *
      X ((1 : Fin 3), row4 j, col4 j) *
      X ((2 : Fin 3), row4 k, col4 k) : MvPolynomial PolyIdx3 K).IsHomogeneous
        ((1 + 1) + 1) := h01.mul h2
  exact h012.C_mul _

/-- Determinant of a matrix whose entries are homogeneous of degree `d` is homogeneous
of degree `4 d`. -/
lemma det_isHomogeneous4 {σ : Type*} (M : Matrix (Fin 4) (Fin 4) (MvPolynomial σ K))
    {d : ℕ} (h : ∀ r s, (M r s).IsHomogeneous d) :
    (M.det).IsHomogeneous (4 * d) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro τ _
  have hprod : (∏ i : Fin 4, M (τ i) i).IsHomogeneous (4 * d) := by
    rw [Fin.prod_univ_four]
    have h0 := h (τ 0) 0
    have h1 := h (τ 1) 1
    have h2 := h (τ 2) 2
    have h3 := h (τ 3) 3
    have hm01 := h0.mul h1
    have hm012 := hm01.mul h2
    have hm0123 := hm012.mul h3
    convert hm0123 using 1
    ring
  have hsign : (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ K) =
      C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K) := by
    rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K) ((Equiv.Perm.sign τ : ℤˣ) : ℤ)]
  rw [hsign]
  exact hprod.C_mul _



/-- Matrix of the linear map `d ↦ f(a,b,c,d)` in the standard basis. -/
noncomputable def M4 (α : P4c K) (a b c : M2 K) : Matrix (Fin 4) (Fin 4) K :=
  fun r s => coord4 (eval4 α (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s))) r

/-- Coefficient row of a 4-linear functional `φ` in the fourth slot. -/
noncomputable def ellVec (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (a b c : M2 K) : Fin 4 → K :=
  fun s => φ (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s))

lemma eval_eval4R_entry
    (f : PolyIdx3 → K) (α : P4c K)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx3 K)) (r s : Fin 2) :
    MvPolynomial.eval f ((eval4R α x) r s) =
      eval4 α (fun k => Matrix.map (x k) (MvPolynomial.eval f)) r s := by
  simp only [eval4R, eval4, Zpd.M2Deg4.evalP4, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.algebraMap_eq, eval_C]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [word4R, Zpd.M2Deg4.word4, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

lemma eval_polyMat3Var (a b c : M2 K) (k : Fin 3) (i j : Fin 2) :
    MvPolynomial.eval (evalPoint a b c) (polyMat3Var (K := K) k i j) =
      (if k = 0 then a i j else if k = 1 then b i j else c i j) := by
  fin_cases k <;> simp only [polyMat3Var, evalPoint, eval_X, if_true, if_false,
    Fin.reduceEq, Fin.reduceFinMk]

lemma eval_basisMat4 (a b c : M2 K) (s : Fin 4) :
    Matrix.map (basisMat4 (R := MvPolynomial PolyIdx3 K) s)
      (MvPolynomial.eval (evalPoint a b c)) =
      basisMat4 (R := K) s := by
  ext i j
  simp only [Matrix.map_apply, basisMat4]
  split_ifs
  · simp only [map_one]
  · simp only [map_zero]

lemma eval_Tpoly_apply (α : P4c K) (a b c : M2 K) (r s : Fin 4) :
    MvPolynomial.eval (evalPoint a b c) ((Tpoly α) r s) = M4 α a b c r s := by
  rw [Tpoly, coord4_eq_entry, vec4_eq_tr4]
  rw [eval_eval4R_entry]
  rw [M4, coord4_eq_entry]
  have hv : (fun k : Fin 4 => Matrix.map
      (Zpd.M2Deg4.tr4 (polyMat3Var (K := K) 0) (polyMat3Var 1)
        (polyMat3Var 2) (basisMat4 s) k)
      (MvPolynomial.eval (evalPoint a b c))) =
      Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s) := by
    funext k
    fin_cases k
    · ext i j; simp only [Zpd.M2Deg4.tr4, Matrix.map_apply, eval_polyMat3Var,
        Fin.reduceEq, if_true, if_false]
    · ext i j; simp only [Zpd.M2Deg4.tr4, Matrix.map_apply, eval_polyMat3Var,
        Fin.reduceEq, if_true, if_false]
    · ext i j; simp only [Zpd.M2Deg4.tr4, Matrix.map_apply, eval_polyMat3Var,
        Fin.reduceEq, if_true, if_false]
    · ext i j
      simpa only [Zpd.M2Deg4.tr4, Matrix.map_apply] using
        congrFun (congrFun (eval_basisMat4 a b c s) i) j
  rw [hv]

lemma DfEval_eq_det (α : P4c K) (a b c : M2 K) :
    DfEval α a b c = (M4 α a b c).det := by
  change MvPolynomial.eval (evalPoint a b c) (DfPoly α) = (M4 α a b c).det
  rw [DfPoly, RingHom.map_det]
  have hmap : (MvPolynomial.eval (evalPoint a b c)).mapMatrix (Tpoly α) =
      M4 α a b c := by
    ext r s
    exact eval_Tpoly_apply α a b c r s
  rw [hmap]

/-- Determinant polynomial of the row-replaced matrix in the squarefree proof. -/
noncomputable def deltaPoly (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K) (i : Fin 4) :
    MvPolynomial PolyIdx3 K :=
  Matrix.det ((Tpoly α).updateRow i (fun s => ellPoly φ s))

lemma deltaPoly_eval (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (i : Fin 4) (a b c : M2 K) :
    MvPolynomial.eval (evalPoint a b c) (deltaPoly α φ i) =
      ((M4 α a b c).updateRow i (ellVec φ a b c)).det := by
  rw [deltaPoly, RingHom.map_det]
  have hmap : (MvPolynomial.eval (evalPoint a b c)).mapMatrix
      ((Tpoly α).updateRow i (fun s => ellPoly φ s)) =
      (M4 α a b c).updateRow i (ellVec φ a b c) := by
    ext r s
    by_cases hr : r = i
    · subst hr
      simp only [Matrix.updateRow_self, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact eval_ellPoly φ a b c s
    · simp only [Matrix.updateRow_ne hr, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact eval_Tpoly_apply α a b c r s
  rw [hmap]



lemma basisMat4_entry' (r s : Fin 4) :
    (basisMat4 (R := K) r) (row4 s) (col4 s) = if r = s then 1 else 0 := by
  rw [basisMat4_entry s r]
  by_cases h : r = s
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hs : s = r => h hs.symm)]

lemma coord4_sum_smul_basis (v : Fin 4 → K) (s : Fin 4) :
    coord4 (∑ r : Fin 4, v r • basisMat4 (R := K) r) s = v s := by
  rw [coord4_eq_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · rw [basisMat4_entry']
    simp only [ite_true, mul_one]
  · intro r _ hrs
    rw [basisMat4_entry', if_neg hrs]
    simp only [mul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

lemma eq_zero_of_coord4_zero (X : M2 K) (h : ∀ r : Fin 4, coord4 X r = 0) : X = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [coord4, row4, col4] using h 0
  · simpa [coord4, row4, col4] using h 1
  · simpa [coord4, row4, col4] using h 2
  · simpa [coord4, row4, col4] using h 3

lemma eval4_slot3_sum (α : P4c K) (a b c : M2 K) (v : Fin 4 → K) :
    eval4 α (Zpd.M2Deg4.tr4 a b c
      (∑ s : Fin 4, v s • basisMat4 (R := K) s)) =
      ∑ s : Fin 4, v s • eval4 α (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s)) := by
  let f : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) (M2 K) :=
    Zpd.FZPDM2.toML4 (F := K) α
  have hf : ∀ x, f x = eval4 α x := by
    intro x
    exact Zpd.FZPDM2.toML4_apply α x
  have hleft : eval4 α (Zpd.M2Deg4.tr4 a b c
      (∑ s : Fin 4, v s • basisMat4 (R := K) s)) =
      f (Zpd.M2Deg4.tr4 a b c (∑ s : Fin 4, v s • basisMat4 (R := K) s)) :=
    (hf _).symm
  have hright : (∑ s : Fin 4, v s • eval4 α
      (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s))) =
      ∑ s : Fin 4, v s • f (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s)) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [hf]
  rw [hleft, hright]
  have hupd : Zpd.M2Deg4.tr4 a b c
      (∑ s : Fin 4, v s • basisMat4 (R := K) s) =
      Function.update (Zpd.M2Deg4.tr4 a b c (0 : M2 K)) 3
        (∑ s ∈ Finset.univ, v s • basisMat4 (R := K) s) := by
    rw [update_tr4_3]
  rw [hupd, MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MultilinearMap.map_update_smul]
  rw [update_tr4_3]
  simp only [RingHom.id_apply, smul_eq_mul]

lemma phi_slot3_decomp
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (a b c d : M2 K) :
    φ (Zpd.M2Deg4.tr4 a b c d) =
      ∑ s : Fin 4, coord4 d s * φ (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s)) := by
  have hvec : Zpd.M2Deg4.tr4 a b c d =
      Zpd.M2Deg4.tr4 a b c (∑ s : Fin 4, coord4 d s • basisMat4 (R := K) s) :=
    congrArg (fun X : M2 K => Zpd.M2Deg4.tr4 a b c X) (basis4_decomp d)
  rw [hvec]
  have hupd : Zpd.M2Deg4.tr4 a b c
      (∑ s : Fin 4, coord4 d s • basisMat4 (R := K) s) =
      Function.update (Zpd.M2Deg4.tr4 a b c (0 : M2 K)) 3
        (∑ s ∈ Finset.univ, coord4 d s • basisMat4 (R := K) s) := by
    rw [update_tr4_3]
  rw [hupd, MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MultilinearMap.map_update_smul]
  rw [update_tr4_3]
  simp only [RingHom.id_apply, smul_eq_mul]

lemma M4_mulVec_apply (α : P4c K) (a b c : M2 K) (v : Fin 4 → K) (r : Fin 4) :
    (M4 α a b c *ᵥ v) r = ∑ s : Fin 4, M4 α a b c r s * v s := by
  simp only [Matrix.mulVec, dotProduct]

lemma ellVec_dot_eq_zero_of_M4_mulVec_eq_zero
    (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (hφ : ∀ x : Fin 4 → M2 K, eval4 α x = 0 → φ x = 0)
    (a b c : M2 K) (v : Fin 4 → K) (hv : M4 α a b c *ᵥ v = 0) :
    ellVec φ a b c ⬝ᵥ v = 0 := by
  let d : M2 K := ∑ s : Fin 4, v s • basisMat4 (R := K) s
  have hlin := eval4_slot3_sum α a b c v
  have hcoord : ∀ r : Fin 4, coord4 (eval4 α (Zpd.M2Deg4.tr4 a b c d)) r = 0 := by
    intro r
    have hval : coord4 (eval4 α (Zpd.M2Deg4.tr4 a b c d)) r =
        ∑ s : Fin 4, v s * coord4 (eval4 α
          (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s))) r := by
      change coord4 (eval4 α (Zpd.M2Deg4.tr4 a b c d)) r = _
      rw [hlin]
      rw [coord4_eq_entry]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [coord4_eq_entry]
    rw [hval]
    calc (∑ s : Fin 4, v s * coord4 (eval4 α
            (Zpd.M2Deg4.tr4 a b c (basisMat4 (R := K) s))) r)
        = ∑ s : Fin 4, M4 α a b c r s * v s := by
          apply Finset.sum_congr rfl
          intro s _
          rw [M4]
          ring
      _ = (M4 α a b c *ᵥ v) r := by rw [M4_mulVec_apply]
      _ = 0 := congrFun hv r
  have hzero : eval4 α (Zpd.M2Deg4.tr4 a b c d) = 0 :=
    eq_zero_of_coord4_zero _ hcoord
  have hφzero : φ (Zpd.M2Deg4.tr4 a b c d) = 0 := hφ _ hzero
  have hsum : ∑ s : Fin 4, v s * ellVec φ a b c s = 0 := by
    have hdec := phi_slot3_decomp φ a b c d
    rw [hφzero] at hdec
    have heq : ∑ s : Fin 4, v s * ellVec φ a b c s =
        ∑ s : Fin 4, coord4 d s * φ (Zpd.M2Deg4.tr4 a b c
          (basisMat4 (R := K) s)) := by
      apply Finset.sum_congr rfl
      intro s _
      have hc : coord4 d s = v s := by
        change coord4 (∑ t : Fin 4, v t • basisMat4 (R := K) t) s = v s
        exact coord4_sum_smul_basis v s
      rw [hc]
      rfl
    exact heq.trans hdec.symm
  calc ellVec φ a b c ⬝ᵥ v
      = ∑ s : Fin 4, ellVec φ a b c s * v s := by
        simp only [dotProduct]
    _ = ∑ s : Fin 4, v s * ellVec φ a b c s := by
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = 0 := hsum

lemma det_updateRow_eq_zero_of_det_eq_zero_of_vanishes_ker
    (M : Matrix (Fin 4) (Fin 4) K) (i : Fin 4) (l : Fin 4 → K)
    (hker : ∀ v : Fin 4 → K, M.mulVec v = 0 → l ⬝ᵥ v = 0)
    (hdet : M.det = 0) :
    (M.updateRow i l).det = 0 := by
  obtain ⟨v, hvne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  have hlv : l ⬝ᵥ v = 0 := hker v hv
  apply (Matrix.exists_mulVec_eq_zero_iff (M := M.updateRow i l)).mp
  refine ⟨v, hvne, ?_⟩
  ext r
  by_cases hr : r = i
  · subst hr
    simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.zero_apply]
    exact hlv
  · have hrow := congrFun hv r
    simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hr, Pi.zero_apply] at hrow ⊢
    exact hrow


lemma updateRow_Tpoly_entry_isHomogeneous (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K)
    (i : Fin 4) (r s : Fin 4) :
    (((Tpoly α).updateRow i (fun s => ellPoly φ s)) r s).IsHomogeneous 3 := by
  by_cases hr : r = i
  · subst hr
    rw [Matrix.updateRow_self]
    exact ellPoly_isHomogeneous φ s
  · rw [Matrix.updateRow_ne hr]
    exact Tpoly_entry_isHomogeneous α r s

lemma DfPoly_isHomogeneous (α : P4c K) : (DfPoly α).IsHomogeneous 12 := by
  rw [DfPoly]
  have h := det_isHomogeneous4 (Tpoly α) (d := 3)
    (fun r s => Tpoly_entry_isHomogeneous α r s)
  have h43 : (4 : ℕ) * 3 = 12 := by norm_num
  rwa [h43] at h

lemma deltaPoly_isHomogeneous (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K) (i : Fin 4) :
    (deltaPoly α φ i).IsHomogeneous 12 := by
  rw [deltaPoly]
  have h := det_isHomogeneous4
    ((Tpoly α).updateRow i (fun s => ellPoly φ s)) (d := 3)
    (fun r s => updateRow_Tpoly_entry_isHomogeneous α φ i r s)
  have h43 : (4 : ℕ) * 3 = 12 := by norm_num
  rwa [h43] at h

lemma deltaPoly_mem_vanishingIdeal (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K) (i : Fin 4)
    (hφ : ∀ x : Fin 4 → M2 K, eval4 α x = 0 → φ x = 0) :
    deltaPoly α φ i ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus K (Ideal.span ({DfPoly α} : Set (MvPolynomial PolyIdx3 K)))) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  let a : M2 K := fun i j => x ((0 : Fin 3), i, j)
  let b : M2 K := fun i j => x ((1 : Fin 3), i, j)
  let c : M2 K := fun i j => x ((2 : Fin 3), i, j)
  have hxeq : x = evalPoint a b c := by
    funext q
    rcases q with ⟨k, i, j⟩
    fin_cases k <;> rfl
  have hDmem : DfPoly α ∈ Ideal.span ({DfPoly α} : Set (MvPolynomial PolyIdx3 K)) :=
    Ideal.subset_span (by simp only [Set.mem_singleton_iff])
  have hDzero_aeval : MvPolynomial.aeval x (DfPoly α) = 0 :=
    (MvPolynomial.mem_zeroLocus_iff).mp hx (DfPoly α) hDmem
  have hDzero_eval : MvPolynomial.eval x (DfPoly α) = 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hDzero_aeval
  have hDval : DfEval α a b c = 0 := by
    have h1 : DfEval α a b c = MvPolynomial.eval (evalPoint a b c) (DfPoly α) := rfl
    rw [h1, ← hxeq]
    exact hDzero_eval
  have hdet : (M4 α a b c).det = 0 := by
    rw [← DfEval_eq_det]
    exact hDval
  have hker : ∀ v : Fin 4 → K, M4 α a b c *ᵥ v = 0 → ellVec φ a b c ⬝ᵥ v = 0 :=
    fun v hv => ellVec_dot_eq_zero_of_M4_mulVec_eq_zero α φ hφ a b c v hv
  have hdelta_det : ((M4 α a b c).updateRow i (ellVec φ a b c)).det = 0 :=
    det_updateRow_eq_zero_of_det_eq_zero_of_vanishes_ker
      (M4 α a b c) i (ellVec φ a b c) hker hdet
  have hdelta_eval : MvPolynomial.eval x (deltaPoly α φ i) = 0 := by
    rw [hxeq, deltaPoly_eval]
    exact hdelta_det
  simpa only [MvPolynomial.aeval_eq_eval] using hdelta_eval

lemma DfPoly_dvd_deltaPoly [IsAlgClosed K] (α : P4c K)
    (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => M2 K) K) (i : Fin 4)
    (hsq : Squarefree (DfPoly α))
    (hφ : ∀ x : Fin 4 → M2 K, eval4 α x = 0 → φ x = 0) :
    DfPoly α ∣ deltaPoly α φ i := by
  have hmem := deltaPoly_mem_vanishingIdeal α φ i hφ
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  rw [Ideal.mem_radical_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  have hpow : DfPoly α ∣ (deltaPoly α φ i) ^ n := by
    rwa [Ideal.mem_span_singleton] at hn
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero] at hpow
    exact (isUnit_of_dvd_one hpow).dvd
  · exact (hsq.dvd_pow_iff_dvd hn0).mp hpow

lemma exists_const_of_homogeneous_dvd {σ : Type*} {D Δ : MvPolynomial σ K}
    (hD : D.IsHomogeneous 12) (hDne : D ≠ 0)
    (hΔ : Δ.IsHomogeneous 12) (hdvd : D ∣ Δ) :
    ∃ c : K, Δ = C c * D := by
  obtain ⟨q, rfl⟩ := hdvd
  by_cases hq : q = 0
  · refine ⟨0, ?_⟩
    rw [hq, mul_zero, map_zero, zero_mul]
  · have hprodne : D * q ≠ 0 := mul_ne_zero hDne hq
    have hdeg_mul : (D * q).totalDegree = D.totalDegree + q.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hDne hq
    have hDdeg : D.totalDegree = 12 := hD.totalDegree hDne
    have hΔdeg : (D * q).totalDegree = 12 := hΔ.totalDegree hprodne
    have hqdeg : q.totalDegree = 0 := by
      have h12 : (12 : ℕ) = 12 + q.totalDegree := by
        calc (12 : ℕ) = (D * q).totalDegree := hΔdeg.symm
          _ = D.totalDegree + q.totalDegree := hdeg_mul
          _ = 12 + q.totalDegree := by rw [hDdeg]
      have h13 : (12 : ℕ) + q.totalDegree = 12 + 0 := by
        simpa only [Nat.add_zero] using h12.symm
      exact Nat.add_left_cancel h13
    have hqC : q = C (q.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hqdeg
    refine ⟨q.coeff 0, ?_⟩
    calc D * q = D * C (q.coeff 0) := congrArg (fun z => D * z) hqC
      _ = C (q.coeff 0) * D := mul_comm _ _

lemma det_updateRow_eq_det_mul_vecMul_inv
    (M : Matrix (Fin 4) (Fin 4) K) (i : Fin 4) (l : Fin 4 → K)
    (hdet : M.det ≠ 0) :
    (M.updateRow i l).det = M.det * (l ᵥ* M⁻¹) i := by
  let z : Fin 4 → K := l ᵥ* M⁻¹
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hzM : z ᵥ* M = l := by
    calc z ᵥ* M = l ᵥ* (M⁻¹ * M) := by rw [Matrix.vecMul_vecMul]
      _ = l ᵥ* (1 : Matrix (Fin 4) (Fin 4) K) := by rw [Matrix.nonsing_inv_mul M hunit]
      _ = l := by rw [Matrix.vecMul_one]
  have hl_sum : l = ∑ r : Fin 4, z r • M r := by
    funext s
    rw [← hzM]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc (M.updateRow i l).det
      = (M.updateRow i (∑ r : Fin 4, z r • M r)).det := by rw [hl_sum]
    _ = z i • M.det := Matrix.det_updateRow_sum M i z
    _ = M.det * (l ᵥ* M⁻¹) i := by
        simp only [z, smul_eq_mul, mul_comm]


lemma coord4_eval4_tr4_eq (α : P4c K) (a b c d : M2 K) (r : Fin 4) :
    coord4 (eval4 α (Zpd.M2Deg4.tr4 a b c d)) r =
      ∑ s : Fin 4, coord4 d s * M4 α a b c r s := by
  have hvec : Zpd.M2Deg4.tr4 a b c d =
      Zpd.M2Deg4.tr4 a b c (∑ s : Fin 4, coord4 d s • basisMat4 (R := K) s) :=
    congrArg (fun X : M2 K => Zpd.M2Deg4.tr4 a b c X) (basis4_decomp d)
  rw [hvec, eval4_slot3_sum]
  rw [coord4_eq_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [M4, coord4_eq_entry]

lemma deg4_squarefree_aux [IsAlgClosed K] (α : P4c K)
    (hsq : Squarefree (DfPoly α)) : IsFZPD4 α := by
  haveI : Infinite K := inferInstance
  intro φ hφ
  have hDne : DfPoly α ≠ 0 := hsq.ne_zero
  have hc : ∀ i : Fin 4, ∃ c : K, deltaPoly α φ i = C c * DfPoly α := by
    intro i
    exact exists_const_of_homogeneous_dvd (DfPoly_isHomogeneous α) hDne
      (deltaPoly_isHomogeneous α φ i) (DfPoly_dvd_deltaPoly α φ i hsq hφ)
  choose c hcval using hc
  let P : Fin 4 → MvPolynomial PolyIdx3 K := fun s =>
    ellPoly φ s - ∑ r : Fin 4, C (c r) * Tpoly α r s
  have hP0 : ∀ s : Fin 4, P s = 0 := by
    intro s
    have hmulzero : DfPoly α * P s = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hDx : MvPolynomial.eval x (DfPoly α) = 0
      · rw [hDx, zero_mul]
      · let a : M2 K := fun i j => x ((0 : Fin 3), i, j)
        let b : M2 K := fun i j => x ((1 : Fin 3), i, j)
        let cM : M2 K := fun i j => x ((2 : Fin 3), i, j)
        have hxeq : x = evalPoint a b cM := by
          funext q
          rcases q with ⟨k, i, j⟩
          fin_cases k <;> rfl
        let M : Matrix (Fin 4) (Fin 4) K := M4 α a b cM
        let l : Fin 4 → K := ellVec φ a b cM
        have hDm : MvPolynomial.eval x (DfPoly α) = M.det := by
          rw [hxeq]
          change DfEval α a b cM = M.det
          exact DfEval_eq_det α a b cM
        have hdet : M.det ≠ 0 := by
          rw [← hDm]
          exact hDx
        have hz : ∀ i : Fin 4, (l ᵥ* M⁻¹) i = c i := by
          intro i
          have hci := congrArg (MvPolynomial.eval x) (hcval i)
          have hleft : MvPolynomial.eval x (deltaPoly α φ i) =
              (M.updateRow i l).det := by
            rw [hxeq]
            exact deltaPoly_eval α φ i a b cM
          have hright : MvPolynomial.eval x (C (c i) * DfPoly α) =
              c i * M.det := by
            rw [map_mul, MvPolynomial.eval_C]
            rw [hDm]
          have hEq : (M.updateRow i l).det = c i * M.det := by
            rw [← hleft, hci, hright]
          have hcram := det_updateRow_eq_det_mul_vecMul_inv M i l hdet
          have h2 : M.det * (l ᵥ* M⁻¹) i = M.det * c i := by
            rw [← hcram, hEq, mul_comm]
          exact mul_left_cancel₀ hdet h2
        have hell_s : MvPolynomial.eval x (ellPoly φ s) = l s := by
          rw [hxeq]
          exact eval_ellPoly φ a b cM s
        have hsum_eval : MvPolynomial.eval x
            (∑ r : Fin 4, C (c r) * Tpoly α r s) =
            ∑ r : Fin 4, c r * M r s := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [map_mul, MvPolynomial.eval_C]
          have hT : MvPolynomial.eval x (Tpoly α r s) = M r s := by
            rw [hxeq]
            exact eval_Tpoly_apply α a b cM r s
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
            (ellPoly φ s - ∑ r : Fin 4, C (c r) * Tpoly α r s) = 0
          rw [map_sub, hell_s, hsum_eval, hl_eq, sub_self]
        rw [hPeval, mul_zero]
    exact (mul_eq_zero.mp hmulzero).resolve_left hDne
  have hell_poly : ∀ s : Fin 4,
      ellPoly φ s = ∑ r : Fin 4, C (c r) * Tpoly α r s := by
    intro s
    exact sub_eq_zero.mp (hP0 s)
  have hell_eval : ∀ (a b cM : M2 K) (s : Fin 4),
      φ (Zpd.M2Deg4.tr4 a b cM (basisMat4 (R := K) s)) =
        ∑ r : Fin 4, c r * M4 α a b cM r s := by
    intro a b cM s
    have h := congrArg (MvPolynomial.eval (evalPoint a b cM)) (hell_poly s)
    simpa only [map_sum, map_mul, MvPolynomial.eval_C, eval_Tpoly_apply,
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
  have hxvec : x = Zpd.M2Deg4.tr4 (x 0) (x 1) (x 2) (x 3) := by
    funext t
    fin_cases t <;> rfl
  rw [hxvec]
  set a : M2 K := x 0
  set b : M2 K := x 1
  set cM : M2 K := x 2
  set d : M2 K := x 3
  have hφdec : φ (Zpd.M2Deg4.tr4 a b cM d) =
      ∑ s : Fin 4, coord4 d s * (∑ r : Fin 4, c r * M4 α a b cM r s) := by
    rw [phi_slot3_decomp]
    apply Finset.sum_congr rfl
    intro s _
    rw [hell_eval a b cM s]
  calc φ (Zpd.M2Deg4.tr4 a b cM d)
      = ∑ s : Fin 4, coord4 d s * (∑ r : Fin 4, c r * M4 α a b cM r s) := hφdec
    _ = ∑ s : Fin 4, ∑ r : Fin 4, coord4 d s * (c r * M4 α a b cM r s) := by
        simp only [Finset.mul_sum]
    _ = ∑ r : Fin 4, ∑ s : Fin 4, c r * (coord4 d s * M4 α a b cM r s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = ∑ r : Fin 4, c r * (∑ s : Fin 4, coord4 d s * M4 α a b cM r s) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
    _ = ∑ r : Fin 4, c r * coord4 (eval4 α (Zpd.M2Deg4.tr4 a b cM d)) r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [coord4_eval4_tr4_eq]
    _ = τ (eval4 α (Zpd.M2Deg4.tr4 a b cM d)) := rfl

/-- Theorem `thm:deg4-squarefree` of the paper: over an algebraically closed
field, a quartic form with nonzero coefficient sum and squarefree determinant
polynomial is `f`-zpd. -/
theorem paper_thm_deg4_squarefree : Zpd.FzpdM2.Statement_deg4_squarefree := by
  intro K _ _ α _ hsq
  exact deg4_squarefree_aux α hsq

end Zpd.FzpdM2.Squarefree4
