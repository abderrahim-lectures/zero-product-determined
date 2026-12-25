import Research.Zpd.Dim7Certificates
import Research.Zpd.Dim7Bridge
import Research.Zpd.Dim7Exact
import Research.Zpd.Dim7TypeB
import Research.Zpd.Dim7TypeC
import Research.Zpd.Dim7Table
import Research.Zpd.Dim7LeftRight

/-!
# Exact `m(A)` values for the thirteen explicit seven-dimensional models

This module proves Theorem `thm:main` for the thirteen explicit `Alg7`
models `R2, R3a, R3b, R3c, R3d, R4i, R4p, R6, Nall, Nmn, Nml, Nnl, Ndist`:
`mAlg` is `41` for `R2, R3b, R3c, R3d, Nall, Nmn, Nml, Nnl, Ndist` and
`40` for `R3a, R4i, R4p, R6`.  The proof transports the exact normal-form
values of `Dim7Exact` (`thm:typeA/B/C`) through the adapted-basis bridge
`Dim7Bridge.mAlg_eq_mA_betaMat` and the kernel certificates of
`Dim7Certificates`.  It also records the `IsIso`-transport corollaries.
-/

open Matrix
open scoped Matrix BigOperators

namespace ZpdDim7ModelMain

open Zpd.Dim7
open ZpdDim7Cert

variable {K : Type*} [Field K]

/-! ## General bridge lemmas -/

/-- A linear equivalence on `V7 K` induced by a permutation of `Fin 7`. -/
noncomputable def eLin (e : Fin 7 ≃ Fin 7) : V7 K ≃ₗ[K] V7 K :=
  permLinEquiv (K := K) (fun i => e i) (fun i => e.symm i)
    (fun i => by simp) (fun i => by simp)

lemma eLin_bvec (e : Fin 7 ≃ Fin 7) (j : Fin 7) :
    eLin (K := K) e (bvec j) = bvec (e j) :=
  permLinEquiv_bvec (K := K) (fun i => e i) (fun i => e.symm i)
    (fun i => by simp) (fun i => by simp) j

/-- Concrete values of `topVec` at `0, 1, 2`. -/
lemma topVec_zero : ZpdDim7Bridge.topVec (K := K) 0 = bvec 0 := rfl
lemma topVec_one : ZpdDim7Bridge.topVec (K := K) 1 = bvec 1 := rfl
lemma topVec_two : ZpdDim7Bridge.topVec (K := K) 2 = bvec 2 := rfl

/-- Evaluation formula for `Dim7Certificates.beta6`. -/
lemma beta6_apply (A : Alg7 K) (x0 x1 x2 y0 y1 y2 : V7 K)
    (M : ZpdDim7.M3 K) :
    ZpdDim7Cert.beta6 A x0 x1 x2 y0 y1 y2 M =
      M 0 0 • A.mul x0 y0 + M 0 1 • A.mul x0 y1 + M 0 2 • A.mul x0 y2 +
      M 1 0 • A.mul x1 y0 + M 1 1 • A.mul x1 y1 + M 1 2 • A.mul x1 y2 +
      M 2 0 • A.mul x2 y0 + M 2 1 • A.mul x2 y1 + M 2 2 • A.mul x2 y2 := rfl

/-- `Dim7Bridge.betaMat` evaluated on the chosen top vectors equals `beta6`. -/
lemma betaMat_eq_beta6 (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (x0 x1 x2 y0 y1 y2 : V7 K)
    (hx0 : bX (bvec 0) = x0) (hx1 : bX (bvec 1) = x1) (hx2 : bX (bvec 2) = x2)
    (hy0 : bY (bvec 0) = y0) (hy1 : bY (bvec 1) = y1) (hy2 : bY (bvec 2) = y2) :
    ZpdDim7Bridge.betaMat A bX bY =
      ZpdDim7Cert.beta6 A x0 x1 x2 y0 y1 y2 := by
  apply LinearMap.ext
  intro M
  change (∑ i : Fin 3, ∑ j : Fin 3,
      M i j • A.mul (bX (ZpdDim7Bridge.topVec (K := K) i))
        (bY (ZpdDim7Bridge.topVec (K := K) j))) = _
  simp only [Fin.sum_univ_three, topVec_zero, topVec_one, topVec_two,
    hx0, hx1, hx2, hy0, hy1, hy2]
  rw [beta6_apply]
  abel

/-- Reflexivity of left-right equivalence from an equality of subspaces. -/
lemma lr_of_eq {N L : Submodule K (ZpdDim7.M3 K)} (h : L = N) :
    ZpdDim7.LeftRightEquiv N L := by
  subst h
  refine ⟨1, 1, by simp only [Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true],
    by simp only [Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true], ?_⟩
  intro M
  change M ∈ L ↔ (1 : ZpdDim7.M3 K) * M * 1 ∈ L
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- Transfer of the model value from a left-right equivalent normal form. -/
lemma mAlg_eq_of_kernel_cert (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ i : Fin 7, 3 ≤ i.val → bY (bvec i) ∈ AnnR A)
    (x0 x1 x2 y0 y1 y2 : V7 K)
    (hx0 : bX (bvec 0) = x0) (hx1 : bX (bvec 1) = x1) (hx2 : bX (bvec 2) = x2)
    (hy0 : bY (bvec 0) = y0) (hy1 : bY (bvec 1) = y1) (hy2 : bY (bvec 2) = y2)
    (N : Submodule K (ZpdDim7.M3 K))
    (hlr : ZpdDim7.LeftRightEquiv N
      (LinearMap.ker (ZpdDim7Cert.beta6 A x0 x1 x2 y0 y1 y2)))
    {n : ℕ} (hn : ZpdDim7Exact.mA N = n) : mAlg A = n := by
  rw [ZpdDim7Bridge.mAlg_eq_mA_betaMat A bX bY hX0 hY0,
    betaMat_eq_beta6 A bX bY x0 x1 x2 y0 y1 y2 hx0 hx1 hx2 hy0 hy1 hy2]
  have h1 : ZpdDim7Exact.mA N =
      ZpdDim7Exact.mA (LinearMap.ker (ZpdDim7Cert.beta6 A x0 x1 x2 y0 y1 y2)) :=
    ZpdDim7Exact.mA_of_leftRightEquiv hlr
  rw [← h1, hn]


/-! ## Model `R2` -/

lemma nR2_eq : (R2 (K := K)).n = nR2 := rfl

lemma annL_R2 (r : Fin 7) (hr : r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R2 (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR2_eq]; rfl)

lemma annR_R2 (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R2 (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR2_eq]; fin_cases i <;> rfl)

noncomputable def bX_R2 : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 1 3)).trans (Equiv.swap 2 4))
noncomputable def bY_R2 : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_R2_0 : bX_R2 (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 1 3)).trans (Equiv.swap 2 4)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R2_1 : bX_R2 (K := K) (bvec 1) = bvec 3 := by
  change eLin (K := K) (((Equiv.swap 1 3)).trans (Equiv.swap 2 4)) (bvec 1) = bvec 3
  rw [eLin_bvec]; rfl
lemma bX_R2_2 : bX_R2 (K := K) (bvec 2) = bvec 4 := by
  change eLin (K := K) (((Equiv.swap 1 3)).trans (Equiv.swap 2 4)) (bvec 2) = bvec 4
  rw [eLin_bvec]; rfl
lemma bY_R2_0 : bY_R2 (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R2_1 : bY_R2 (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R2_2 : bY_R2 (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `R3a` -/

lemma nR3a_eq : (R3a (K := K)).n = nR3a := rfl

lemma annL_R3a (r : Fin 7) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R3a (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR3a_eq]; rfl)

lemma annR_R3a (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R3a (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR3a_eq]; fin_cases i <;> rfl)

noncomputable def bX_R3a : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))
noncomputable def bY_R3a : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_R3a_0 : bX_R3a (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R3a_1 : bX_R3a (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_R3a_2 : bX_R3a (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_R3a_0 : bY_R3a (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R3a_1 : bY_R3a (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R3a_2 : bY_R3a (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `R3b` -/

lemma nR3b_eq : (R3b (K := K)).n = nR3b := rfl

lemma annL_R3b (r : Fin 7) (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R3b (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR3b_eq]; rfl)

lemma annR_R3b (c : Fin 7) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) :
    bvec c ∈ AnnR (R3b (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR3b_eq]; fin_cases i <;> rfl)

noncomputable def bX_R3b : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3))
noncomputable def bY_R3b : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((((Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 5 4))
lemma bX_R3b_0 : bX_R3b (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R3b_1 : bX_R3b (K := K) (bvec 1) = bvec 2 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 1) = bvec 2
  rw [eLin_bvec]; rfl
lemma bX_R3b_2 : bX_R3b (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_R3b_0 : bY_R3b (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((((Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 5 4)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R3b_1 : bY_R3b (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (((((Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 5 4)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R3b_2 : bY_R3b (K := K) (bvec 2) = bvec 6 := by
  change eLin (K := K) (((((Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 5 4)) (bvec 2) = bvec 6
  rw [eLin_bvec]; rfl

/-! ## Model `R3c` -/

lemma nR3c_eq : (R3c (K := K)).n = nR3c := rfl

lemma annL_R3c (r : Fin 7) (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5) :
    bvec r ∈ AnnL (R3c (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR3c_eq]; rfl)

lemma annR_R3c (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R3c (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR3c_eq]; fin_cases i <;> rfl)

noncomputable def bX_R3c : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((((Equiv.swap 1 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4))
noncomputable def bY_R3c : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_R3c_0 : bX_R3c (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((((Equiv.swap 1 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R3c_1 : bX_R3c (K := K) (bvec 1) = bvec 3 := by
  change eLin (K := K) (((((Equiv.swap 1 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) (bvec 1) = bvec 3
  rw [eLin_bvec]; rfl
lemma bX_R3c_2 : bX_R3c (K := K) (bvec 2) = bvec 6 := by
  change eLin (K := K) (((((Equiv.swap 1 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) (bvec 2) = bvec 6
  rw [eLin_bvec]; rfl
lemma bY_R3c_0 : bY_R3c (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R3c_1 : bY_R3c (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R3c_2 : bY_R3c (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `R3d` -/

lemma nR3d_eq : (R3d (K := K)).n = nR3d := rfl

lemma annL_R3d (r : Fin 7) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R3d (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR3d_eq]; rfl)

lemma annR_R3d (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R3d (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR3d_eq]; fin_cases i <;> rfl)

noncomputable def bX_R3d : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))
noncomputable def bY_R3d : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_R3d_0 : bX_R3d (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R3d_1 : bX_R3d (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_R3d_2 : bX_R3d (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_R3d_0 : bY_R3d (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R3d_1 : bY_R3d (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R3d_2 : bY_R3d (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `R4i` -/

lemma nR4i_eq : (R4i (K := K)).n = nR4i := rfl

lemma annL_R4i (r : Fin 7) (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R4i (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR4i_eq]; rfl)

lemma annR_R4i (c : Fin 7) (hc : c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R4i (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR4i_eq]; fin_cases i <;> rfl)

noncomputable def bX_R4i : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3))
noncomputable def bY_R4i : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2))
lemma bX_R4i_0 : bX_R4i (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R4i_1 : bX_R4i (K := K) (bvec 1) = bvec 2 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 1) = bvec 2
  rw [eLin_bvec]; rfl
lemma bX_R4i_2 : bX_R4i (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_R4i_0 : bY_R4i (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R4i_1 : bY_R4i (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R4i_2 : bY_R4i (K := K) (bvec 2) = bvec 4 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 2) = bvec 4
  rw [eLin_bvec]; rfl

/-! ## Model `R4p` -/

lemma nR4p_eq : (R4p (K := K)).n = nR4p := rfl

lemma annL_R4p (r : Fin 7) (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R4p (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR4p_eq]; rfl)

lemma annR_R4p (c : Fin 7) (hc : c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R4p (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR4p_eq]; fin_cases i <;> rfl)

noncomputable def bX_R4p : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3))
noncomputable def bY_R4p : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))
lemma bX_R4p_0 : bX_R4p (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R4p_1 : bX_R4p (K := K) (bvec 1) = bvec 2 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 1) = bvec 2
  rw [eLin_bvec]; rfl
lemma bX_R4p_2 : bX_R4p (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_R4p_0 : bY_R4p (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R4p_1 : bY_R4p (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R4p_2 : bY_R4p (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl

/-! ## Model `R6` -/

lemma nR6_eq : (R6 (K := K)).n = nR6 := rfl

lemma annL_R6 (r : Fin 7) (hr : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (R6 (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nR6_eq]; rfl)

lemma annR_R6 (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (R6 (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nR6_eq]; fin_cases i <;> rfl)

noncomputable def bX_R6 : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
noncomputable def bY_R6 : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_R6_0 : bX_R6 (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_R6_1 : bX_R6 (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_R6_2 : bX_R6 (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl
lemma bY_R6_0 : bY_R6 (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_R6_1 : bY_R6 (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_R6_2 : bY_R6 (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `Nall` -/

lemma nNall_eq : (Nall (K := K)).n = nNall := rfl

lemma annL_Nall (r : Fin 7) (hr : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (Nall (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nNall_eq]; rfl)

lemma annR_Nall (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (Nall (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nNall_eq]; fin_cases i <;> rfl)

noncomputable def bX_Nall : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
noncomputable def bY_Nall : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
lemma bX_Nall_0 : bX_Nall (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_Nall_1 : bX_Nall (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_Nall_2 : bX_Nall (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl
lemma bY_Nall_0 : bY_Nall (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_Nall_1 : bY_Nall (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_Nall_2 : bY_Nall (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `Nmn` -/

lemma nNmn_eq : (Nmn (K := K)).n = nNmn := rfl

lemma annL_Nmn (r : Fin 7) (hr : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (Nmn (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nNmn_eq]; rfl)

lemma annR_Nmn (c : Fin 7) (hc : c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (Nmn (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nNmn_eq]; fin_cases i <;> rfl)

noncomputable def bX_Nmn : V7 K ≃ₗ[K] V7 K := eLin (K := K) (Equiv.refl (Fin 7))
noncomputable def bY_Nmn : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))
lemma bX_Nmn_0 : bX_Nmn (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_Nmn_1 : bX_Nmn (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_Nmn_2 : bX_Nmn (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl
lemma bY_Nmn_0 : bY_Nmn (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_Nmn_1 : bY_Nmn (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_Nmn_2 : bY_Nmn (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl

/-! ## Model `Nml` -/

lemma nNml_eq : (Nml (K := K)).n = nNml := rfl

lemma annL_Nml (r : Fin 7) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (Nml (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nNml_eq]; rfl)

lemma annR_Nml (c : Fin 7) (hc : c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (Nml (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nNml_eq]; fin_cases i <;> rfl)

noncomputable def bX_Nml : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))
noncomputable def bY_Nml : V7 K ≃ₗ[K] V7 K := eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2))
lemma bX_Nml_0 : bX_Nml (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_Nml_1 : bX_Nml (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_Nml_2 : bX_Nml (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_Nml_0 : bY_Nml (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_Nml_1 : bY_Nml (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_Nml_2 : bY_Nml (K := K) (bvec 2) = bvec 4 := by
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 2) = bvec 4
  rw [eLin_bvec]; rfl

/-! ## Model `Nnl` -/

lemma nNnl_eq : (Nnl (K := K)).n = nNnl := rfl

lemma annL_Nnl (r : Fin 7) (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (Nnl (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nNnl_eq]; rfl)

lemma annR_Nnl (c : Fin 7) (hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :
    bvec c ∈ AnnR (Nnl (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl | rfl <;> (intro i l; rw [nNnl_eq]; fin_cases i <;> rfl)

noncomputable def bX_Nnl : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((((Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2))
noncomputable def bY_Nnl : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 0 1))
lemma bX_Nnl_0 : bX_Nnl (K := K) (bvec 0) = bvec 1 := by
  change eLin (K := K) ((((Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 0) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_Nnl_1 : bX_Nnl (K := K) (bvec 1) = bvec 0 := by
  change eLin (K := K) ((((Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 1) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_Nnl_2 : bX_Nnl (K := K) (bvec 2) = bvec 4 := by
  change eLin (K := K) ((((Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec 2) = bvec 4
  rw [eLin_bvec]; rfl
lemma bY_Nnl_0 : bY_Nnl (K := K) (bvec 0) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 0 1)) (bvec 0) = bvec 1
  rw [eLin_bvec]; rfl
lemma bY_Nnl_1 : bY_Nnl (K := K) (bvec 1) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 0 1)) (bvec 1) = bvec 0
  rw [eLin_bvec]; rfl
lemma bY_Nnl_2 : bY_Nnl (K := K) (bvec 2) = bvec 2 := by
  change eLin (K := K) ((Equiv.swap 0 1)) (bvec 2) = bvec 2
  rw [eLin_bvec]; rfl

/-! ## Model `Ndist` -/

lemma nNdist_eq : (Ndist (K := K)).n = nNdist := rfl

lemma annL_Ndist (r : Fin 7) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    bvec r ∈ AnnL (Ndist (K := K)) := by
  apply bvec_mem_AnnL_of_row_zero
  rcases hr with rfl | rfl | rfl | rfl <;> (intro j l; rw [nNdist_eq]; rfl)

lemma annR_Ndist (c : Fin 7) (hc : c = 2 ∨ c = 3 ∨ c = 6) :
    bvec c ∈ AnnR (Ndist (K := K)) := by
  apply bvec_mem_AnnR_of_col_zero
  rcases hc with rfl | rfl | rfl <;> (intro i l; rw [nNdist_eq]; fin_cases i <;> rfl)

lemma annR_Ndist_diff : bvec 4 - bvec 5 ∈ AnnR (Ndist (K := K)) := by
  rw [mem_AnnR_iff_bvec]
  intro i
  show (Ndist (K := K)).mulBilin (bvec i) (bvec 4 - bvec 5) = 0
  rw [map_sub]
  change (Ndist (K := K)).mul (bvec i) (bvec 4) -
    (Ndist (K := K)).mul (bvec i) (bvec 5) = 0
  ext l
  rw [Pi.sub_apply, Pi.zero_apply, mul_bvec_bvec_apply, mul_bvec_bvec_apply, nNdist_eq]
  fin_cases i <;> fin_cases l <;>
    (simp only [nNdist] <;> norm_num)

noncomputable def bX_Ndist : V7 K ≃ₗ[K] V7 K := eLin (K := K) ((Equiv.swap 2 3))

/-- Shear sending `e₄` to `e₄ - e₅` and fixing the other basis vectors. -/
noncomputable def shearNDist : V7 K ≃ₗ[K] V7 K where
  toFun x := fun i => if i = 5 then x 5 - x 4 else x i
  invFun y := fun i => if i = 5 then y 5 + y 4 else y i
  map_add' x y := by
    funext i
    by_cases hi : i = 5
    · subst i
      simp only [Pi.add_apply, if_true]
      first | rfl | ring
    · simp only [hi, if_false, Pi.add_apply]
  map_smul' c x := by
    funext i
    by_cases hi : i = 5
    · subst i
      simp only [Pi.smul_apply, smul_eq_mul, if_true, RingHom.id_apply]
      first | rfl | ring
    · simp only [hi, if_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
  left_inv x := by
    funext i
    by_cases hi : i = 5
    · subst i
      have h45 : (4 : Fin 7) ≠ 5 := by norm_num
      simp only [if_true, if_neg h45]
      ring
    · simp only [hi, if_false]
  right_inv y := by
    funext i
    by_cases hi : i = 5
    · subst i
      have h45 : (4 : Fin 7) ≠ 5 := by norm_num
      simp only [if_true, if_neg h45]
      ring
    · simp only [hi, if_false]

noncomputable def bY_Ndist : V7 K ≃ₗ[K] V7 K :=
  (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3))).trans (shearNDist (K := K))

lemma shearNDist_bvec0 : shearNDist (K := K) (bvec 0) = bvec 0 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num
lemma shearNDist_bvec1 : shearNDist (K := K) (bvec 1) = bvec 1 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num
lemma shearNDist_bvec2 : shearNDist (K := K) (bvec 2) = bvec 2 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num
lemma shearNDist_bvec3 : shearNDist (K := K) (bvec 3) = bvec 3 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num
lemma shearNDist_bvec4 : shearNDist (K := K) (bvec 4) = bvec 4 - bvec 5 := by
  ext l; fin_cases l <;>
    simp only [shearNDist, bvec, Pi.single_apply, Pi.sub_apply] <;> norm_num
lemma shearNDist_bvec5 : shearNDist (K := K) (bvec 5) = bvec 5 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num
lemma shearNDist_bvec6 : shearNDist (K := K) (bvec 6) = bvec 6 := by
  ext l; fin_cases l <;> simp only [shearNDist, bvec, Pi.single_apply] <;> norm_num

lemma bX_Ndist_0 : bX_Ndist (K := K) (bvec 0) = bvec 0 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 0) = bvec 0
  rw [eLin_bvec]; rfl
lemma bX_Ndist_1 : bX_Ndist (K := K) (bvec 1) = bvec 1 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 1) = bvec 1
  rw [eLin_bvec]; rfl
lemma bX_Ndist_2 : bX_Ndist (K := K) (bvec 2) = bvec 3 := by
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec 2) = bvec 3
  rw [eLin_bvec]; rfl
lemma bY_Ndist_0 : bY_Ndist (K := K) (bvec 0) = bvec 0 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 0)) = bvec 0
  rw [eLin_bvec]
  exact shearNDist_bvec0
lemma bY_Ndist_1 : bY_Ndist (K := K) (bvec 1) = bvec 1 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 1)) = bvec 1
  rw [eLin_bvec]
  exact shearNDist_bvec1
lemma bY_Ndist_2 : bY_Ndist (K := K) (bvec 2) = bvec 5 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 2)) = bvec 5
  rw [eLin_bvec]
  exact shearNDist_bvec5

lemma hX0_R2 : ∀ i : Fin 7, 3 ≤ i.val → bX_R2 (K := K) (bvec i) ∈ AnnL (R2 (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 1 3)).trans (Equiv.swap 2 4)) (bvec i) ∈ AnnL (R2 (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R2 1 (Or.inl rfl)
  · exact annL_R2 2 (Or.inr (Or.inl rfl))
  · exact annL_R2 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R2 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R2 : ∀ i : Fin 7, 3 ≤ i.val → bY_R2 (K := K) (bvec i) ∈ AnnR (R2 (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (R2 (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R2 3 (Or.inl rfl)
  · exact annR_R2 4 (Or.inr (Or.inl rfl))
  · exact annR_R2 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R2 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R2 : mAlg (R2 (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (R2 (K := K)) bX_R2 bY_R2 hX0_R2 hY0_R2
    (bvec 0) (bvec 3) (bvec 4) (bvec 0) (bvec 1) (bvec 2)
    bX_R2_0 bX_R2_1 bX_R2_2 bY_R2_0 bY_R2_1 bY_R2_2
    (ZpdDim7.KA (K := K)) (lr_of_eq (K := K) (kernel_R2_from_alg7 (K := K))) ?_
  · rw [ZpdDim7Exact.KA_eq_paper]
    exact (ZpdDim7Exact.thm_typeA (K := K)).1

lemma hX0_R3a : ∀ i : Fin 7, 3 ≤ i.val → bX_R3a (K := K) (bvec i) ∈ AnnL (R3a (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnL (R3a (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R3a 2 (Or.inl rfl)
  · exact annL_R3a 4 (Or.inr (Or.inl rfl))
  · exact annL_R3a 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R3a 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R3a : ∀ i : Fin 7, 3 ≤ i.val → bY_R3a (K := K) (bvec i) ∈ AnnR (R3a (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (R3a (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R3a 3 (Or.inl rfl)
  · exact annR_R3a 4 (Or.inr (Or.inl rfl))
  · exact annR_R3a 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R3a 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R3a : mAlg (R3a (K := K)) = 40 := by
  apply mAlg_eq_of_kernel_cert (R3a (K := K)) bX_R3a bY_R3a hX0_R3a hY0_R3a
    (bvec 0) (bvec 1) (bvec 3) (bvec 0) (bvec 1) (bvec 2)
    bX_R3a_0 bX_R3a_1 bX_R3a_2 bY_R3a_0 bY_R3a_1 bY_R3a_2
    (ZpdDim7.KB (K := K)) (kernel_R3a_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KB_eq_paper]
    exact ZpdDim7Exact.thm_typeB (K := K)

lemma hX0_R3b : ∀ i : Fin 7, 3 ≤ i.val → bX_R3b (K := K) (bvec i) ∈ AnnL (R3b (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec i) ∈ AnnL (R3b (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R3b 1 (Or.inl rfl)
  · exact annL_R3b 4 (Or.inr (Or.inl rfl))
  · exact annL_R3b 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R3b 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R3b : ∀ i : Fin 7, 3 ≤ i.val → bY_R3b (K := K) (bvec i) ∈ AnnR (R3b (K := K)) := by
  intro i hi
  change eLin (K := K) (((((Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 5 4)) (bvec i) ∈ AnnR (R3b (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R3b 2 (Or.inl rfl)
  · exact annR_R3b 3 (Or.inr (Or.inl rfl))
  · exact annR_R3b 4 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R3b 5 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R3b : mAlg (R3b (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (R3b (K := K)) bX_R3b bY_R3b hX0_R3b hY0_R3b
    (bvec 0) (bvec 2) (bvec 3) (bvec 0) (bvec 1) (bvec 6)
    bX_R3b_0 bX_R3b_1 bX_R3b_2 bY_R3b_0 bY_R3b_1 bY_R3b_2
    (ZpdDim7.KAp (K := K)) (lr_of_eq (K := K) (kernel_R3b_from_alg7 (K := K))) ?_
  · rw [ZpdDim7Exact.KAp_eq_paper]
    exact (ZpdDim7Exact.thm_typeA (K := K)).2.1

lemma hX0_R3c : ∀ i : Fin 7, 3 ≤ i.val → bX_R3c (K := K) (bvec i) ∈ AnnL (R3c (K := K)) := by
  intro i hi
  change eLin (K := K) (((((Equiv.swap 1 3)).trans (Equiv.swap 2 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 5 4)) (bvec i) ∈ AnnL (R3c (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R3c 1 (Or.inl rfl)
  · exact annL_R3c 2 (Or.inr (Or.inl rfl))
  · exact annL_R3c 4 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R3c 5 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R3c : ∀ i : Fin 7, 3 ≤ i.val → bY_R3c (K := K) (bvec i) ∈ AnnR (R3c (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (R3c (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R3c 3 (Or.inl rfl)
  · exact annR_R3c 4 (Or.inr (Or.inl rfl))
  · exact annR_R3c 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R3c 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R3c : mAlg (R3c (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (R3c (K := K)) bX_R3c bY_R3c hX0_R3c hY0_R3c
    (bvec 0) (bvec 3) (bvec 6) (bvec 0) (bvec 1) (bvec 2)
    bX_R3c_0 bX_R3c_1 bX_R3c_2 bY_R3c_0 bY_R3c_1 bY_R3c_2
    (ZpdDim7.KApp (K := K)) (lr_of_eq (K := K) (kernel_R3c_from_alg7 (K := K))) ?_
  · rw [ZpdDim7Exact.KApp_eq_paper]
    exact (ZpdDim7Exact.thm_typeA (K := K)).2.2

lemma hX0_R3d : ∀ i : Fin 7, 3 ≤ i.val → bX_R3d (K := K) (bvec i) ∈ AnnL (R3d (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnL (R3d (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R3d 2 (Or.inl rfl)
  · exact annL_R3d 4 (Or.inr (Or.inl rfl))
  · exact annL_R3d 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R3d 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R3d : ∀ i : Fin 7, 3 ≤ i.val → bY_R3d (K := K) (bvec i) ∈ AnnR (R3d (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (R3d (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R3d 3 (Or.inl rfl)
  · exact annR_R3d 4 (Or.inr (Or.inl rfl))
  · exact annR_R3d 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R3d 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R3d : mAlg (R3d (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (R3d (K := K)) bX_R3d bY_R3d hX0_R3d hY0_R3d
    (bvec 0) (bvec 1) (bvec 3) (bvec 0) (bvec 1) (bvec 2)
    bX_R3d_0 bX_R3d_1 bX_R3d_2 bY_R3d_0 bY_R3d_1 bY_R3d_2
    (ZpdDim7.KC (K := K)) (kernel_R3d_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

lemma hX0_R4i : ∀ i : Fin 7, 3 ≤ i.val → bX_R4i (K := K) (bvec i) ∈ AnnL (R4i (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec i) ∈ AnnL (R4i (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R4i 1 (Or.inl rfl)
  · exact annL_R4i 4 (Or.inr (Or.inl rfl))
  · exact annL_R4i 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R4i 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R4i : ∀ i : Fin 7, 3 ≤ i.val → bY_R4i (K := K) (bvec i) ∈ AnnR (R4i (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec i) ∈ AnnR (R4i (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R4i 2 (Or.inl rfl)
  · exact annR_R4i 3 (Or.inr (Or.inl rfl))
  · exact annR_R4i 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R4i 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R4i : mAlg (R4i (K := K)) = 40 := by
  apply mAlg_eq_of_kernel_cert (R4i (K := K)) bX_R4i bY_R4i hX0_R4i hY0_R4i
    (bvec 0) (bvec 2) (bvec 3) (bvec 0) (bvec 1) (bvec 4)
    bX_R4i_0 bX_R4i_1 bX_R4i_2 bY_R4i_0 bY_R4i_1 bY_R4i_2
    (ZpdDim7.KB (K := K)) (kernel_R4i_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KB_eq_paper]
    exact ZpdDim7Exact.thm_typeB (K := K)

lemma hX0_R4p : ∀ i : Fin 7, 3 ≤ i.val → bX_R4p (K := K) (bvec i) ∈ AnnL (R4p (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 1 2)).trans (Equiv.swap 1 3)) (bvec i) ∈ AnnL (R4p (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R4p 1 (Or.inl rfl)
  · exact annL_R4p 4 (Or.inr (Or.inl rfl))
  · exact annL_R4p 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R4p 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R4p : ∀ i : Fin 7, 3 ≤ i.val → bY_R4p (K := K) (bvec i) ∈ AnnR (R4p (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnR (R4p (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R4p 2 (Or.inl rfl)
  · exact annR_R4p 4 (Or.inr (Or.inl rfl))
  · exact annR_R4p 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R4p 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R4p : mAlg (R4p (K := K)) = 40 := by
  apply mAlg_eq_of_kernel_cert (R4p (K := K)) bX_R4p bY_R4p hX0_R4p hY0_R4p
    (bvec 0) (bvec 2) (bvec 3) (bvec 0) (bvec 1) (bvec 3)
    bX_R4p_0 bX_R4p_1 bX_R4p_2 bY_R4p_0 bY_R4p_1 bY_R4p_2
    (ZpdDim7.KB (K := K)) (kernel_R4p_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KB_eq_paper]
    exact ZpdDim7Exact.thm_typeB (K := K)

lemma hX0_R6 : ∀ i : Fin 7, 3 ≤ i.val → bX_R6 (K := K) (bvec i) ∈ AnnL (R6 (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnL (R6 (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_R6 3 (Or.inl rfl)
  · exact annL_R6 4 (Or.inr (Or.inl rfl))
  · exact annL_R6 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_R6 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_R6 : ∀ i : Fin 7, 3 ≤ i.val → bY_R6 (K := K) (bvec i) ∈ AnnR (R6 (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (R6 (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_R6 3 (Or.inl rfl)
  · exact annR_R6 4 (Or.inr (Or.inl rfl))
  · exact annR_R6 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_R6 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_R6 : mAlg (R6 (K := K)) = 40 := by
  apply mAlg_eq_of_kernel_cert (R6 (K := K)) bX_R6 bY_R6 hX0_R6 hY0_R6
    (bvec 0) (bvec 1) (bvec 2) (bvec 0) (bvec 1) (bvec 2)
    bX_R6_0 bX_R6_1 bX_R6_2 bY_R6_0 bY_R6_1 bY_R6_2
    (ZpdDim7.KB (K := K)) (lr_of_eq (K := K) (kernel_R6_from_alg7 (K := K))) ?_
  · rw [ZpdDim7Exact.KB_eq_paper]
    exact ZpdDim7Exact.thm_typeB (K := K)

lemma hX0_Nall : ∀ i : Fin 7, 3 ≤ i.val → bX_Nall (K := K) (bvec i) ∈ AnnL (Nall (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnL (Nall (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_Nall 3 (Or.inl rfl)
  · exact annL_Nall 4 (Or.inr (Or.inl rfl))
  · exact annL_Nall 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_Nall 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_Nall : ∀ i : Fin 7, 3 ≤ i.val → bY_Nall (K := K) (bvec i) ∈ AnnR (Nall (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnR (Nall (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_Nall 3 (Or.inl rfl)
  · exact annR_Nall 4 (Or.inr (Or.inl rfl))
  · exact annR_Nall 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_Nall 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_Nall : mAlg (Nall (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (Nall (K := K)) bX_Nall bY_Nall hX0_Nall hY0_Nall
    (bvec 0) (bvec 1) (bvec 2) (bvec 0) (bvec 1) (bvec 2)
    bX_Nall_0 bX_Nall_1 bX_Nall_2 bY_Nall_0 bY_Nall_1 bY_Nall_2
    (ZpdDim7.KC (K := K)) (kernel_Nall_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

lemma hX0_Nmn : ∀ i : Fin 7, 3 ≤ i.val → bX_Nmn (K := K) (bvec i) ∈ AnnL (Nmn (K := K)) := by
  intro i hi
  change eLin (K := K) (Equiv.refl (Fin 7)) (bvec i) ∈ AnnL (Nmn (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_Nmn 3 (Or.inl rfl)
  · exact annL_Nmn 4 (Or.inr (Or.inl rfl))
  · exact annL_Nmn 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_Nmn 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_Nmn : ∀ i : Fin 7, 3 ≤ i.val → bY_Nmn (K := K) (bvec i) ∈ AnnR (Nmn (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnR (Nmn (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_Nmn 2 (Or.inl rfl)
  · exact annR_Nmn 4 (Or.inr (Or.inl rfl))
  · exact annR_Nmn 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_Nmn 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_Nmn : mAlg (Nmn (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (Nmn (K := K)) bX_Nmn bY_Nmn hX0_Nmn hY0_Nmn
    (bvec 0) (bvec 1) (bvec 2) (bvec 0) (bvec 1) (bvec 3)
    bX_Nmn_0 bX_Nmn_1 bX_Nmn_2 bY_Nmn_0 bY_Nmn_1 bY_Nmn_2
    (ZpdDim7.KC (K := K)) (kernel_Nmn_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

lemma hX0_Nml : ∀ i : Fin 7, 3 ≤ i.val → bX_Nml (K := K) (bvec i) ∈ AnnL (Nml (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnL (Nml (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_Nml 2 (Or.inl rfl)
  · exact annL_Nml 4 (Or.inr (Or.inl rfl))
  · exact annL_Nml 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_Nml 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_Nml : ∀ i : Fin 7, 3 ≤ i.val → bY_Nml (K := K) (bvec i) ∈ AnnR (Nml (K := K)) := by
  intro i hi
  change eLin (K := K) (((Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec i) ∈ AnnR (Nml (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_Nml 2 (Or.inl rfl)
  · exact annR_Nml 3 (Or.inr (Or.inl rfl))
  · exact annR_Nml 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_Nml 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_Nml : mAlg (Nml (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (Nml (K := K)) bX_Nml bY_Nml hX0_Nml hY0_Nml
    (bvec 0) (bvec 1) (bvec 3) (bvec 0) (bvec 1) (bvec 4)
    bX_Nml_0 bX_Nml_1 bX_Nml_2 bY_Nml_0 bY_Nml_1 bY_Nml_2
    (ZpdDim7.KC (K := K)) (kernel_Nml_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

lemma hX0_Nnl : ∀ i : Fin 7, 3 ≤ i.val → bX_Nnl (K := K) (bvec i) ∈ AnnL (Nnl (K := K)) := by
  intro i hi
  change eLin (K := K) ((((Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)) (bvec i) ∈ AnnL (Nnl (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_Nnl 2 (Or.inl rfl)
  · exact annL_Nnl 3 (Or.inr (Or.inl rfl))
  · exact annL_Nnl 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_Nnl 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_Nnl : ∀ i : Fin 7, 3 ≤ i.val → bY_Nnl (K := K) (bvec i) ∈ AnnR (Nnl (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 0 1)) (bvec i) ∈ AnnR (Nnl (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annR_Nnl 3 (Or.inl rfl)
  · exact annR_Nnl 4 (Or.inr (Or.inl rfl))
  · exact annR_Nnl 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annR_Nnl 6 (Or.inr (Or.inr (Or.inr rfl)))

theorem mAlg_Nnl : mAlg (Nnl (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (Nnl (K := K)) bX_Nnl bY_Nnl hX0_Nnl hY0_Nnl
    (bvec 1) (bvec 0) (bvec 4) (bvec 1) (bvec 0) (bvec 2)
    bX_Nnl_0 bX_Nnl_1 bX_Nnl_2 bY_Nnl_0 bY_Nnl_1 bY_Nnl_2
    (ZpdDim7.KC (K := K)) (kernel_Nnl_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

lemma bY_Ndist_bvec3 : bY_Ndist (K := K) (bvec 3) = bvec 2 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 3)) = bvec 2
  rw [eLin_bvec]; exact shearNDist_bvec2
lemma bY_Ndist_bvec4 : bY_Ndist (K := K) (bvec 4) = bvec 3 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 4)) = bvec 3
  rw [eLin_bvec]; exact shearNDist_bvec3
lemma bY_Ndist_bvec5 : bY_Ndist (K := K) (bvec 5) = bvec 4 - bvec 5 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 5)) = bvec 4 - bvec 5
  rw [eLin_bvec]; exact shearNDist_bvec4
lemma bY_Ndist_bvec6 : bY_Ndist (K := K) (bvec 6) = bvec 6 := by
  change shearNDist (K := K) (eLin (K := K) ((((Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)) (bvec 6)) = bvec 6
  rw [eLin_bvec]; exact shearNDist_bvec6

lemma hX0_Ndist : ∀ i : Fin 7, 3 ≤ i.val → bX_Ndist (K := K) (bvec i) ∈ AnnL (Ndist (K := K)) := by
  intro i hi
  change eLin (K := K) ((Equiv.swap 2 3)) (bvec i) ∈ AnnL (Ndist (K := K))
  rw [eLin_bvec]
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact annL_Ndist 2 (Or.inl rfl)
  · exact annL_Ndist 4 (Or.inr (Or.inl rfl))
  · exact annL_Ndist 5 (Or.inr (Or.inr (Or.inl rfl)))
  · exact annL_Ndist 6 (Or.inr (Or.inr (Or.inr rfl)))

lemma hY0_Ndist : ∀ i : Fin 7, 3 ≤ i.val → bY_Ndist (K := K) (bvec i) ∈ AnnR (Ndist (K := K)) := by
  intro i hi
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · change bY_Ndist (K := K) (bvec 3) ∈ AnnR (Ndist (K := K))
    rw [bY_Ndist_bvec3]; exact annR_Ndist 2 (Or.inl rfl)
  · change bY_Ndist (K := K) (bvec 4) ∈ AnnR (Ndist (K := K))
    rw [bY_Ndist_bvec4]; exact annR_Ndist 3 (Or.inr (Or.inl rfl))
  · change bY_Ndist (K := K) (bvec 5) ∈ AnnR (Ndist (K := K))
    rw [bY_Ndist_bvec5]; exact annR_Ndist_diff
  · change bY_Ndist (K := K) (bvec 6) ∈ AnnR (Ndist (K := K))
    rw [bY_Ndist_bvec6]; exact annR_Ndist 6 (Or.inr (Or.inr rfl))

theorem mAlg_Ndist : mAlg (Ndist (K := K)) = 41 := by
  apply mAlg_eq_of_kernel_cert (Ndist (K := K)) bX_Ndist bY_Ndist hX0_Ndist hY0_Ndist
    (bvec 0) (bvec 1) (bvec 3) (bvec 0) (bvec 1) (bvec 5)
    bX_Ndist_0 bX_Ndist_1 bX_Ndist_2 bY_Ndist_0 bY_Ndist_1 bY_Ndist_2
    (ZpdDim7.KC (K := K)) (kernel_Ndist_from_alg7 (K := K)) ?_
  · rw [ZpdDim7Exact.KC_eq_paper]
    exact ZpdDim7Exact.thm_typeC (K := K)

/-- The thirteen exact model values bundled. -/
theorem mAlg_models :
    mAlg (R2 (K := K)) = 41 ∧ mAlg (R3a (K := K)) = 40 ∧
      mAlg (R3b (K := K)) = 41 ∧ mAlg (R3c (K := K)) = 41 ∧
      mAlg (R3d (K := K)) = 41 ∧ mAlg (R4i (K := K)) = 40 ∧
      mAlg (R4p (K := K)) = 40 ∧ mAlg (R6 (K := K)) = 40 ∧
      mAlg (Nall (K := K)) = 41 ∧ mAlg (Nmn (K := K)) = 41 ∧
      mAlg (Nml (K := K)) = 41 ∧ mAlg (Nnl (K := K)) = 41 ∧
      mAlg (Ndist (K := K)) = 41 :=
  ⟨mAlg_R2, mAlg_R3a, mAlg_R3b, mAlg_R3c, mAlg_R3d, mAlg_R4i, mAlg_R4p,
    mAlg_R6, mAlg_Nall, mAlg_Nmn, mAlg_Nml, mAlg_Nnl, mAlg_Ndist⟩

/-! ## `IsIso`-transport corollaries -/

theorem mAlg_eq_41_of_iso_R2 {A : Alg7 K} (h : IsIso A (R2 (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_R2]

theorem mAlg_eq_40_of_iso_R3a {A : Alg7 K} (h : IsIso A (R3a (K := K))) :
    mAlg A = 40 := by
  rw [mAlg_eq_of_iso h, mAlg_R3a]

theorem mAlg_eq_41_of_iso_R3b {A : Alg7 K} (h : IsIso A (R3b (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_R3b]

theorem mAlg_eq_41_of_iso_R3c {A : Alg7 K} (h : IsIso A (R3c (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_R3c]

theorem mAlg_eq_41_of_iso_R3d {A : Alg7 K} (h : IsIso A (R3d (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_R3d]

theorem mAlg_eq_40_of_iso_R4i {A : Alg7 K} (h : IsIso A (R4i (K := K))) :
    mAlg A = 40 := by
  rw [mAlg_eq_of_iso h, mAlg_R4i]

theorem mAlg_eq_40_of_iso_R4p {A : Alg7 K} (h : IsIso A (R4p (K := K))) :
    mAlg A = 40 := by
  rw [mAlg_eq_of_iso h, mAlg_R4p]

theorem mAlg_eq_40_of_iso_R6 {A : Alg7 K} (h : IsIso A (R6 (K := K))) :
    mAlg A = 40 := by
  rw [mAlg_eq_of_iso h, mAlg_R6]

theorem mAlg_eq_41_of_iso_Nall {A : Alg7 K} (h : IsIso A (Nall (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_Nall]

theorem mAlg_eq_41_of_iso_Nmn {A : Alg7 K} (h : IsIso A (Nmn (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_Nmn]

theorem mAlg_eq_41_of_iso_Nml {A : Alg7 K} (h : IsIso A (Nml (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_Nml]

theorem mAlg_eq_41_of_iso_Nnl {A : Alg7 K} (h : IsIso A (Nnl (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_Nnl]

theorem mAlg_eq_41_of_iso_Ndist {A : Alg7 K} (h : IsIso A (Ndist (K := K))) :
    mAlg A = 41 := by
  rw [mAlg_eq_of_iso h, mAlg_Ndist]

end ZpdDim7ModelMain
