import Research.Zpd.FzpdM2Char2InvQuotient
import Research.Zpd.FzpdM2Char2InvWordIdent

/-!
# Completion of `cor:char2-invariant`

The conjugated five-row quotient calculation from `Char2Quotient` is combined
with the identification of the first twenty semantic `V₂` basis forms with
word contractions from `Char2WordIdent`.  The five quotient equations kill the
last five coefficients of any element of `V₂` whose conjugate again lies in
`V₂`; the remaining twenty terms are word contractions, hence belong to the
word space `W`.  The converse direction uses invariance of `W` under the
conjugation action.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

variable {F : Type*} [Field F] [CharP F 2]

/-- The last five coefficients of a 25-term `V₂` expansion, indexed by
`k = 0, ..., 4` corresponding to the columns `20, ..., 24`. -/
def tailW (w : Fin 25 → F) (k : Fin 5) : F := w (Fin.natAdd 20 k)

/-- The stored expected masks vanish in the first twenty columns. -/
lemma expectedMask_castAdd_eq_zero (i : Fin 5) (j : Fin 20) :
    expectedMask i (Fin.castAdd 5 j) = 0 := by
  -- There are only 5 times 20 concrete cases; each is kernel checked.
  fin_cases i <;> fin_cases j <;> rfl

/-- Split a 25-term semantic expansion into its first twenty word coordinates
and its last five tail coordinates. -/
lemma v2Comb_split (w : Fin 25 → F) :
    v2Comb (F := F) w =
      (∑ j : Fin 20, w (Fin.castAdd 5 j) • v2BasisForm (F := F) (Fin.castAdd 5 j)) +
      ∑ k : Fin 5, tailW w k • v2BasisForm (F := F) (Fin.natAdd 20 k) := by
  -- Unfold both combinations and split `Fin 25 = Fin (20 + 5)`.
  unfold v2Comb tailW
  change (∑ j : Fin (20 + 5), w j • v2BasisForm (F := F) j) =
    (∑ j : Fin 20, w (Fin.castAdd 5 j) • v2BasisForm (F := F) (Fin.castAdd 5 j)) +
      ∑ k : Fin 5, w (Fin.natAdd 20 k) • v2BasisForm (F := F) (Fin.natAdd 20 k)
  rw [Fin.sum_univ_add]

/-- The row sum of a selected row depends only on the last five coefficients
and equals the corresponding sum of mask polynomials. -/
lemma sum_rowSum_split (t : F) (i : Fin 5) (w : Fin 25 → F) :
    (∑ j : Fin 25, w j * rowSum t (rowSel i) j) =
      ∑ k : Fin 5, tailW w k * polyVal t (expectedMask i (Fin.natAdd 20 k)) := by
  -- Split the 25 columns into the first 20 and the last 5.
  change (∑ j : Fin (20 + 5), w j * rowSum t (rowSel i) j) = _
  rw [Fin.sum_univ_add]
  -- The first twenty terms vanish because their masks are zero.
  have hpre : (∑ j : Fin 20,
      w (Fin.castAdd 5 j) * rowSum t (rowSel i) (Fin.castAdd 5 j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [rowSum_rowSel t i (Fin.castAdd 5 j),
      expectedMask_castAdd_eq_zero i j, polyVal_zero, mul_zero]
  rw [hpre, zero_add]
  -- Rewrite each remaining row sum by its mask evaluation.
  apply Finset.sum_congr rfl
  intro k _
  rw [rowSum_rowSel t i (Fin.natAdd 20 k)]
  rfl

/-- The conjugated constraint applied to `v2Comb w` gives the mask sum on the
selected row `rowSel i`. -/
lemma row_sum_eq_zero (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) (i : Fin 5) :
    (∑ k : Fin 5, tailW w k * polyVal t (expectedMask i (Fin.natAdd 20 k))) = 0 := by
  -- Identify the mask sum with the matrix-vector product at `rowSel i`.
  rw [← sum_rowSum_split t i w, ← rowSum_conj_v2Comb t (rowSel i) w]
  have h := congrFun hzero (rowSel i)
  simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using h

/-- The first of the five quotient equations: `t(1+t)(x₂+x₄) = 0`. -/
lemma eq_row0 (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) :
    t * (1 + t) * (tailW w 2 + tailW w 4) = 0 := by
  -- Expand the concrete five-term mask sum.
  have h := row_sum_eq_zero t w hzero 0
  rw [Fin.sum_univ_five] at h
  norm_num [expectedMask, expectedMaskNat] at h
  -- The only nonzero masks are `6 = t(1+t)` in columns 22 and 24.
  simp only [polyVal_zero, polyVal_six, mul_zero, zero_add, add_zero] at h
  calc t * (1 + t) * (tailW w 2 + tailW w 4)
      = tailW w 2 * (t * (1 + t)) + tailW w 4 * (t * (1 + t)) := by ring
    _ = 0 := h

/-- The second quotient equation: `t(1+t)(x₀+x₂+x₄) = 0`. -/
lemma eq_row1 (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) :
    t * (1 + t) * (tailW w 0 + tailW w 2 + tailW w 4) = 0 := by
  have h := row_sum_eq_zero t w hzero 1
  rw [Fin.sum_univ_five] at h
  norm_num [expectedMask, expectedMaskNat] at h
  simp only [polyVal_zero, polyVal_six, mul_zero, zero_add, add_zero] at h
  calc t * (1 + t) * (tailW w 0 + tailW w 2 + tailW w 4)
      = tailW w 0 * (t * (1 + t)) + tailW w 2 * (t * (1 + t)) +
          tailW w 4 * (t * (1 + t)) := by ring
    _ = 0 := h

/-- The third quotient equation:
`t(1+t)((1+t)x₂ + t x₃ + t x₄) = 0`. -/
lemma eq_row2 (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) :
    t * (1 + t) * ((1 + t) * tailW w 2 + t * tailW w 3 + t * tailW w 4) = 0 := by
  have h := row_sum_eq_zero t w hzero 2
  rw [Fin.sum_univ_five] at h
  norm_num [expectedMask, expectedMaskNat] at h
  simp only [polyVal_zero, polyVal_six, polyVal_twelve, mul_zero, zero_add, add_zero] at h
  have h10 := polyVal_ten (F := F) t
  rw [h10] at h
  calc t * (1 + t) * ((1 + t) * tailW w 2 + t * tailW w 3 + t * tailW w 4)
      = tailW w 2 * (t * (1 + t) * (1 + t)) +
          tailW w 3 * (t * t * (1 + t)) +
          tailW w 4 * (t * t * (1 + t)) := by ring
    _ = 0 := by
        -- The three terms above are the expanded mask sum `h`.
        simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h

/-- The fourth quotient equation: `t(1+t)(x₂+x₃+x₄) = 0`. -/
lemma eq_row3 (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) :
    t * (1 + t) * (tailW w 2 + tailW w 3 + tailW w 4) = 0 := by
  have h := row_sum_eq_zero t w hzero 3
  rw [Fin.sum_univ_five] at h
  norm_num [expectedMask, expectedMaskNat] at h
  simp only [polyVal_zero, polyVal_six, mul_zero, zero_add, add_zero] at h
  calc t * (1 + t) * (tailW w 2 + tailW w 3 + tailW w 4)
      = tailW w 2 * (t * (1 + t)) + tailW w 3 * (t * (1 + t)) +
          tailW w 4 * (t * (1 + t)) := by ring
    _ = 0 := h

/-- The fifth quotient equation:
`t(1+t)(t x₀ + x₁ + t x₂ + (1+t)x₄) = 0`. -/
lemma eq_row4 (t : F) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) :
    t * (1 + t) * (t * tailW w 0 + tailW w 1 + t * tailW w 2 +
      (1 + t) * tailW w 4) = 0 := by
  have h := row_sum_eq_zero t w hzero 4
  rw [Fin.sum_univ_five] at h
  norm_num [expectedMask, expectedMaskNat] at h
  simp only [polyVal_zero, polyVal_six, polyVal_twelve, mul_zero, zero_add, add_zero] at h
  have h10 := polyVal_ten (F := F) t
  rw [h10] at h
  calc t * (1 + t) * (t * tailW w 0 + tailW w 1 + t * tailW w 2 +
        (1 + t) * tailW w 4)
      = tailW w 0 * (t * t * (1 + t)) + tailW w 1 * (t * (1 + t)) +
          tailW w 2 * (t * t * (1 + t)) +
          tailW w 4 * (t * (1 + t) * (1 + t)) := by ring
    _ = 0 := by
        simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using h

/-- All five tail coefficients vanish when `t ≠ 0, 1` and the conjugate of
`v2Comb w` lies in `V2base`. -/
lemma tailW_eq_zero (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (w : Fin 25 → F)
    (hzero : uzAF *ᵥ coordVec (conjForm3 (gMat t) (gMat t)
      (v2Comb (F := F) w)) = 0) (k : Fin 5) : tailW w k = 0 := by
  -- Apply the five-equation solver of `Char2Quotient`.
  have hx := tail_zero_of_eqs t ht0 ht1
    (tailW w 0) (tailW w 1) (tailW w 2) (tailW w 3) (tailW w 4)
    (eq_row0 t w hzero) (eq_row1 t w hzero) (eq_row2 t w hzero)
    (eq_row3 t w hzero) (eq_row4 t w hzero)
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2.1
  · exact hx.2.2.2.2

/-- **Corollary `cor:char2-invariant`**: for a characteristic-two field and
`t ∉ {0,1}`, a functional in the base-changed annihilator `V₂` whose conjugate
also lies in `V₂` belongs to the word space `W`. -/
theorem paper_char2_invariant : Zpd.FzpdM2.Statement_char2_invariant := by
  intro F _field _charP t ht0 ht1 v
  constructor
  · rintro ⟨hv, hconj⟩
    -- Expand `v` in the 25-dimensional semantic basis of `V₂`.
    rcases eq_v2Comb hv with ⟨w, rfl⟩
    -- The conjugated form lies in `V₂`, so its constraint vector vanishes.
    have hzero := uzAF_mulVec_coordVec_eq_zero hconj
    -- The quotient equations kill the last five coefficients.
    have htail : tailW w = 0 := by
      funext k
      exact tailW_eq_zero t ht0 ht1 w hzero k
    -- Split `v2Comb w` into its twenty word terms and five tail terms.
    rw [v2Comb_split]
    have hsum : (∑ k : Fin 5, tailW w k •
        v2BasisForm (F := F) (Fin.natAdd 20 k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : tailW w k = 0 := by simpa using congrFun htail k
      rw [hk, zero_smul]
    rw [hsum, add_zero]
    -- Each surviving term is a word contraction and belongs to `WordSpace3`.
    apply Submodule.sum_mem
    intro j _
    rw [v2BasisForm_castAdd_eq j]
    exact Submodule.smul_mem _ _ (wordNewForm_mem j)
  · intro hv
    -- `W` is contained in `V₂` and is stable under conjugation.
    exact ⟨wordSpace_le_V2base hv,
      wordSpace_le_V2base (wordSpace_conj t v hv)⟩

end Zpd.FzpdM2.Char2Invariant

#print axioms Zpd.FzpdM2.Char2Invariant.paper_char2_invariant
