import Research.Zpd.FzpdM2Char2InvAction

/-!
# The quotient calculation for `cor:char2-invariant`

We compute the conjugation action of `g_t` on the 25-dimensional space `V2base`
through its 39 coordinate constraints.  The five equations with RREF row
indices `0, 6, 10, 16, 27` form a `5 x 5` system on the quotient coordinates
`w 20, ..., w 24` with nonzero factor `t(1+t)` and a unitriangular reduced
system.  The finite row polynomials are verified by kernel reduction.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

variable {F : Type*} [Field F]

/-- In `ZMod 2`, every nonzero element is one. -/
lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hne : a.val ≠ 0 := by
    intro h0
    apply h
    calc a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
      _ = (0 : ZMod 2) := by rw [h0]; norm_num
  have hle : a.val ≤ 1 := Nat.lt_succ_iff.mp hlt
  have hcases := Nat.le_one_iff_eq_zero_or_eq_one.mp hle
  have hval : a.val = 1 := by
    rcases hcases with h0 | h1
    · exact absurd h0 hne
    · exact h1
  calc a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    _ = (1 : ZMod 2) := by rw [hval]; norm_num

/-- In `ZMod 2`, a product `f x * g x` summed over all `x` reduces to the sum
over the nonzero support of `f`. -/
lemma sum_zmod2_mul_eq_sum_filter {n : ℕ} (f g : Fin n → ZMod 2) :
    (∑ x : Fin n, f x * g x) =
      ∑ x ∈ Finset.univ.filter (fun x => f x ≠ 0), g x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun x => f x ≠ 0) (fun x => f x * g x)
  rw [← hsplit]
  have hzero : (∑ x ∈ Finset.univ.filter (fun x => ¬ f x ≠ 0), f x * g x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hfx : f x = 0 := by
      rw [Finset.mem_filter] at hx
      simp only [not_not] at hx
      exact hx.2
    rw [hfx, zero_mul]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  have hfx : f x ≠ 0 := (Finset.mem_filter.mp hx).2
  rw [zmod2_eq_one_of_ne_zero hfx, one_mul]

/-- The supports of the 39 selected constraint rows and the 25 `V₂` basis
columns. -/
noncomputable def suppUz (r : Fin 39) : Finset (Fin 64) :=
  Finset.univ.filter (fun q => uzA r q ≠ 0)

noncomputable def suppV2 (j : Fin 25) : Finset (Fin 64) :=
  Finset.univ.filter (fun q => (v2Row j q : ZMod 2) ≠ 0)

/-- The abstract `ZMod 2` coefficient of `t^k` in the action on row `r` and
basis form `j`. -/
noncomputable def polyCoeff (r : Fin 39) (j : Fin 25) (k : Fin 7) : ZMod 2 :=
  ∑ qout : Fin 64, ∑ qin : Fin 64,
    uzA r qout * (v2Row j qin : ZMod 2) *
      (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)

/-- The support-restricted version used for kernel reduction. -/
noncomputable def polyCoeffFast (r : Fin 39) (j : Fin 25) (k : Fin 7) : ZMod 2 :=
  ∑ qout ∈ suppUz r, ∑ qin ∈ suppV2 j,
    (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)

/-- The abstract coefficient equals the support-restricted coefficient. -/
lemma polyCoeff_eq_fast (r : Fin 39) (j : Fin 25) (k : Fin 7) :
    polyCoeff r j k = polyCoeffFast r j k := by
  unfold polyCoeff polyCoeffFast suppUz suppV2
  trans (∑ qout : Fin 64,
      ∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
        uzA r qout *
          (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0))
  · apply Finset.sum_congr rfl
    intro qout _
    calc
      (∑ qin : Fin 64, uzA r qout * (v2Row j qin : ZMod 2) *
          (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0))
        = ∑ qin : Fin 64, (v2Row j qin : ZMod 2) *
            (uzA r qout *
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)) := by
          apply Finset.sum_congr rfl
          intro qin _
          ring
      _ = ∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
            uzA r qout *
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0) := by
          exact sum_zmod2_mul_eq_sum_filter
            (f := fun qin : Fin 64 => (v2Row j qin : ZMod 2))
            (g := fun qin : Fin 64 => uzA r qout *
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0))
  · calc
      (∑ qout : Fin 64,
        ∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
          uzA r qout *
            (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0))
        = ∑ qout : Fin 64, uzA r qout *
            (∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)) := by
          apply Finset.sum_congr rfl
          intro qout _
          rw [Finset.mul_sum]
      _ = ∑ qout ∈ Finset.univ.filter (fun q : Fin 64 => uzA r q ≠ 0),
            ∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0) := by
          exact sum_zmod2_mul_eq_sum_filter
            (f := fun qout : Fin 64 => uzA r qout)
            (g := fun qout : Fin 64 =>
              ∑ qin ∈ Finset.univ.filter (fun q : Fin 64 => (v2Row j q : ZMod 2) ≠ 0),
                (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0))

/-- The five selected RREF rows. -/
noncomputable def rowSel : Fin 5 → Fin 39 := ![0, 6, 10, 16, 27]

/-- Expected `ZMod 2[t]` row masks for the five selected rows on columns
`0, ..., 24`.  Only columns `20, ..., 24` are possibly nonzero. -/
def expectedMaskNat (i j : ℕ) : ℕ :=
  match i with
  | 0 => if j = 22 ∨ j = 24 then 6 else 0
  | 1 => if j = 20 ∨ j = 22 ∨ j = 24 then 6 else 0
  | 2 => if j = 22 then 10 else if j = 23 ∨ j = 24 then 12 else 0
  | 3 => if j = 22 ∨ j = 23 ∨ j = 24 then 6 else 0
  | 4 => if j = 20 ∨ j = 22 then 12 else
           if j = 21 then 6 else if j = 24 then 10 else 0
  | _ => 0

def expectedMask (i : Fin 5) (j : Fin 25) : ℕ := expectedMaskNat i.val j.val

/-- Kernel-checked finite computation of the five row masks. -/
lemma polyCoeffFast_rowSel_check (i : Fin 5) (j : Fin 25) (k : Fin 7) :
    polyCoeffFast (rowSel i) j k =
      (((expectedMask i j / 2 ^ (k : ℕ)) % 2 : ℕ) : ZMod 2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    exact of_decide_eq_true rfl

/-- The row sum attached to a form `φ`, written with the 25 `V₂` coordinates
of `v2BasisForm j`. -/
noncomputable def rowSum [CharP F 2] (t : F) (r : Fin 39) (j : Fin 25) : F :=
  ∑ qout : Fin 64, uzAF r qout *
    (∑ qin : Fin 64, (v2Row j qin : F) * actCoeff t qout qin)

/-- Expansion of the row sum in the `ZMod 2[t]` coefficients. -/
lemma rowSum_eq_poly [CharP F 2] (t : F) (r : Fin 39) (j : Fin 25) :
    rowSum t r j =
      ∑ k : Fin 7, z2ToF (polyCoeff r j k) * t ^ (k : ℕ) := by
  unfold rowSum
  have hinner : ∀ qout : Fin 64,
      uzAF r qout * (∑ qin : Fin 64, (v2Row j qin : F) * actCoeff t qout qin)
        = ∑ k : Fin 7, ∑ qin : Fin 64,
            z2ToF (uzA r qout * (v2Row j qin : ZMod 2) *
              (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)) *
              t ^ (k : ℕ) := by
    intro qout
    rw [Finset.mul_sum]
    have hterm : ∀ qin : Fin 64,
        uzAF r qout * ((v2Row j qin : F) * actCoeff t qout qin)
          = ∑ k : Fin 7,
              z2ToF (uzA r qout * (v2Row j qin : ZMod 2) *
                (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0)) *
                t ^ (k : ℕ) := by
      intro qin
      rw [actCoeff_eq_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hcast1 : uzAF r qout = z2ToF (F := F) (uzA r qout) := rfl
      have hcast2 : (v2Row j qin : F) = z2ToF (F := F) (v2Row j qin : ZMod 2) :=
        (z2ToF_natCast (v2Row j qin)).symm
      have hif : (if actExpTotal qout qin = some k then (1 : F) else 0)
          = z2ToF (F := F) (if actExpTotal qout qin = some k then (1 : ZMod 2) else 0) := by
        by_cases hc : actExpTotal qout qin = some k <;> simp [hc]
      rw [hcast1, hcast2, hif]
      rw [map_mul, map_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [polyCoeff, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro qout _
  rw [map_sum, Finset.sum_mul]

/-- The polynomial evaluation of a seven-bit mask. -/
noncomputable def polyVal (t : F) (n : ℕ) : F :=
  ∑ k : Fin 7, (((n / 2 ^ (k : ℕ)) % 2 : ℕ) : F) * t ^ (k : ℕ)

lemma polyVal_zero (t : F) : polyVal t 0 = 0 := by
  unfold polyVal
  apply Finset.sum_eq_zero
  intro k _
  simp only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_mul]

lemma polyVal_six (t : F) : polyVal t 6 = t * (1 + t) := by
  unfold polyVal
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (((6 / 2 ^ k) % 2 : ℕ) : F) * t ^ k) 7]
  norm_num [Finset.sum_range_succ]
  ring

lemma polyVal_twelve (t : F) : polyVal t 12 = t * t * (1 + t) := by
  unfold polyVal
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (((12 / 2 ^ k) % 2 : ℕ) : F) * t ^ k) 7]
  norm_num [Finset.sum_range_succ]
  ring

lemma polyVal_ten [CharP F 2] (t : F) : polyVal t 10 = t * (1 + t) * (1 + t) := by
  unfold polyVal
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (((10 / 2 ^ k) % 2 : ℕ) : F) * t ^ k) 7]
  norm_num [Finset.sum_range_succ]
  have hsq : (1 + t) * (1 + t) = 1 + t ^ 2 := by
    calc (1 + t) * (1 + t) = 1 + t + t + t ^ 2 := by ring
      _ = 1 + t ^ 2 := by
          rw [show (1 : F) + t + t + t ^ 2 = (1 + t ^ 2) + (t + t) by ring,
            CharTwo.add_self_eq_zero, add_zero]
  rw [mul_assoc, hsq]
  ring

/-- The row sum of each selected row equals the polynomial evaluation of its
mask. -/
lemma rowSum_rowSel [CharP F 2] (t : F) (i : Fin 5) (j : Fin 25) :
    rowSum t (rowSel i) j = polyVal t (expectedMask i j) := by
  rw [rowSum_eq_poly]
  unfold polyVal
  apply Finset.sum_congr rfl
  intro k _
  rw [polyCoeff_eq_fast, polyCoeffFast_rowSel_check i j k, z2ToF_natCast]

/-- Row sum of the conjugated `v2Comb w` is the linear combination of the
row sums of the basis forms. -/
lemma rowSum_conj_v2Comb [CharP F 2] (t : F) (r : Fin 39) (w : Fin 25 → F) :
    (∑ qout : Fin 64,
        uzAF r qout * coordVec (conjForm3 (gMat t) (gMat t) (v2Comb w)) qout)
      = ∑ j : Fin 25, w j * rowSum t r j := by
  have hcoord : ∀ (j : Fin 25) (qout : Fin 64),
      coordVec (conjForm3 (gMat t) (gMat t) (v2BasisForm j)) qout =
        ∑ qin : Fin 64, (v2Row j qin : F) * actCoeff t qout qin := by
    intro j qout
    rw [coordVec_conj]
    apply Finset.sum_congr rfl
    intro qin _
    rw [coordVec_v2BasisForm]
  have hlin : ∀ qout : Fin 64,
      coordVec (conjForm3 (gMat t) (gMat t) (v2Comb w)) qout =
        ∑ j : Fin 25, w j *
          coordVec (conjForm3 (gMat t) (gMat t) (v2BasisForm j)) qout := by
    intro qout
    have hform : conjForm3 (gMat t) (gMat t) (v2Comb w) =
        ∑ j : Fin 25, w j • conjForm3 (gMat t) (gMat t) (v2BasisForm j) := by
      apply MultilinearMap.ext
      intro x
      simp only [conjForm3_apply, v2Comb, MultilinearMap.sum_apply,
        MultilinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
    rw [hform]
    simp only [coordVec, MultilinearMap.sum_apply, MultilinearMap.smul_apply,
      _root_.smul_apply, smul_eq_mul]
  calc
    (∑ qout : Fin 64,
        uzAF r qout * coordVec (conjForm3 (gMat t) (gMat t) (v2Comb w)) qout)
      = ∑ qout : Fin 64, uzAF r qout *
          (∑ j : Fin 25, w j *
            coordVec (conjForm3 (gMat t) (gMat t) (v2BasisForm j)) qout) := by
        apply Finset.sum_congr rfl
        intro qout _
        rw [hlin]
    _ = ∑ j : Fin 25, w j *
          (∑ qout : Fin 64, uzAF r qout *
            coordVec (conjForm3 (gMat t) (gMat t) (v2BasisForm j)) qout) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro qout _
        ring
    _ = ∑ j : Fin 25, w j * rowSum t r j := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [rowSum]
        apply Finset.sum_congr rfl
        intro qout _
        rw [hcoord]

/-- Characteristic-two additivity cancellation: `x + y = 0` implies `x = y`. -/
lemma eq_of_add_eq_zero_char2 [CharP F 2] {x y : F} (h : x + y = 0) : x = y := by
  calc x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := by rw [add_assoc]
    _ = y := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Solving the five quotient equations when `t ∉ {0,1}`. -/
lemma tail_zero_of_eqs [CharP F 2] (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (x0 x1 x2 x3 x4 : F)
    (h1 : t * (1 + t) * (x2 + x4) = 0)
    (h2 : t * (1 + t) * (x0 + x2 + x4) = 0)
    (h3 : t * (1 + t) * ((1 + t) * x2 + t * x3 + t * x4) = 0)
    (h4 : t * (1 + t) * (x2 + x3 + x4) = 0)
    (h5 : t * (1 + t) * (t * x0 + x1 + t * x2 + (1 + t) * x4) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  have hne1t : (1 : F) + t ≠ 0 := by
    intro hzero
    have h1t : (1 : F) = t := eq_of_add_eq_zero_char2 hzero
    exact ht1 h1t.symm
  have hne : t * (1 + t) ≠ 0 := mul_ne_zero ht0 hne1t
  have e1 : x2 + x4 = 0 := (mul_eq_zero.mp h1).resolve_left hne
  have e2 : x0 + x2 + x4 = 0 := (mul_eq_zero.mp h2).resolve_left hne
  have e3 : (1 + t) * x2 + t * x3 + t * x4 = 0 :=
    (mul_eq_zero.mp h3).resolve_left hne
  have e4 : x2 + x3 + x4 = 0 := (mul_eq_zero.mp h4).resolve_left hne
  have e5 : t * x0 + x1 + t * x2 + (1 + t) * x4 = 0 :=
    (mul_eq_zero.mp h5).resolve_left hne
  have hx4 : x4 = x2 := (eq_of_add_eq_zero_char2 e1).symm
  have hx0 : x0 = 0 := by
    have h := e2
    rw [hx4, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    exact h
  have hx3 : x3 = 0 := by
    have h := e4
    rw [hx4] at h
    rw [add_comm x2 x3, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    exact h
  have hcalc : (1 + t) * x2 + t * x2 = x2 := by
    rw [← add_mul, show (1 : F) + t + t = 1 by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero], one_mul]
  have hx2 : x2 = 0 := by
    have h := e3
    rw [hx3, hx4, mul_zero, add_zero] at h
    rw [hcalc] at h
    exact h
  have hx4' : x4 = 0 := by rw [hx4, hx2]
  have hx1 : x1 = 0 := by
    have h := e5
    rw [hx0, hx2, hx4'] at h
    simpa using h
  exact ⟨hx0, hx1, hx2, hx3, hx4'⟩

end Zpd.FzpdM2.Char2Invariant
