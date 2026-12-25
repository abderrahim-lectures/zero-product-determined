import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3

/-!
# Setup for `lem:orth-triple`

Explicit orthogonal basis `e₀ = E₁₁ - E₂₂`, `e₁ = E₁₂ + E₂₁`,
`e₂ = E₁₂ - E₂₁` of `sl₂(F)` in characteristic not two.
-/

open Matrix

namespace Zpd.FZPDM2.M8

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {F : Type*} [Field F]

/-! ## Trace helper lemmas -/

lemma traceM_E00 (F : Type*) [Field F] : Zpd.FzpdM2.traceM (Zpd.E 0 0 : Zpd.M2 F) = 1 := by
  simp only [Zpd.FzpdM2.traceM, Zpd.E]
  norm_num

lemma traceM_E11 (F : Type*) [Field F] : Zpd.FzpdM2.traceM (Zpd.E 1 1 : Zpd.M2 F) = 1 := by
  simp only [Zpd.FzpdM2.traceM, Zpd.E]
  norm_num

lemma traceM_E01 (F : Type*) [Field F] : Zpd.FzpdM2.traceM (Zpd.E 0 1 : Zpd.M2 F) = 0 := by
  simp only [Zpd.FzpdM2.traceM, Zpd.E]
  norm_num

lemma traceM_E10 (F : Type*) [Field F] : Zpd.FzpdM2.traceM (Zpd.E 1 0 : Zpd.M2 F) = 0 := by
  simp only [Zpd.FzpdM2.traceM, Zpd.E]
  norm_num

/-- `(0,0)` and `(1,1)` entries of a traceless matrix add to zero. -/
lemma trace_zero_entry_sum (x : Sl2 F) : x.1 0 0 + x.1 1 1 = 0 := by
  have hx := x.2
  simp only [Sl2, LinearMap.mem_ker, Zpd.FzpdM2.traceLM_apply,
    Zpd.FzpdM2.traceM] at hx
  exact hx

/-! ## The three basis vectors of `sl₂(F)` -/

/-- `e₀ = E₁₁ - E₂₂` as a traceless matrix. -/
def eb0 : Sl2 F := ⟨(Zpd.E 0 0 - Zpd.E 1 1 : Zpd.M2 F), by
  change Zpd.FzpdM2.traceM (Zpd.E 0 0 - Zpd.E 1 1) = 0
  simp only [Zpd.FzpdM2.traceM, Matrix.sub_apply, Zpd.E]
  norm_num⟩

/-- `e₁ = E₁₂ + E₂₁` as a traceless matrix. -/
def eb1 : Sl2 F := ⟨(Zpd.E 0 1 + Zpd.E 1 0 : Zpd.M2 F), by
  change Zpd.FzpdM2.traceM (Zpd.E 0 1 + Zpd.E 1 0) = 0
  simp only [Zpd.FzpdM2.traceM, Matrix.add_apply, Zpd.E]
  norm_num⟩

/-- `e₂ = E₁₂ - E₂₁` as a traceless matrix. -/
def eb2 : Sl2 F := ⟨(Zpd.E 0 1 - Zpd.E 1 0 : Zpd.M2 F), by
  change Zpd.FzpdM2.traceM (Zpd.E 0 1 - Zpd.E 1 0) = 0
  simp only [Zpd.FzpdM2.traceM, Matrix.sub_apply, Zpd.E]
  norm_num⟩

/-- The basis vector indexed by `Fin 3`. -/
def eb : Fin 3 → Sl2 F := ![eb0, eb1, eb2]

@[simp] lemma eb_zero : eb (F := F) 0 = eb0 := rfl
@[simp] lemma eb_one : eb (F := F) 1 = eb1 := rfl
@[simp] lemma eb_two : eb (F := F) 2 = eb2 := rfl

/-- Linear combination of `eb0, eb1, eb2` with coefficients `v : Fin 3 → F`. -/
noncomputable def linComb (v : Fin 3 → F) : Sl2 F :=
  v 0 • eb0 + v 1 • eb1 + v 2 • eb2

/-- The matrix entries of `linComb v`: `[[v₀, v₁ + v₂], [v₁ - v₂, -v₀]]`. -/
@[simp] lemma linComb_val (v : Fin 3 → F) :
    (linComb v).1 = !![v 0, v 1 + v 2; v 1 - v 2, -v 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [linComb, Submodule.coe_add, Submodule.coe_smul, eb0, eb1, eb2,
      Zpd.E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      smul_eq_mul, Matrix.of_apply, ite_true, ite_false, and_self, and_true,
      and_false, true_and, false_and] <;>
    ring

/-- Coordinates `(p, q, r)` of a traceless matrix in the basis `eb0, eb1, eb2`. -/
noncomputable def coords (x : Sl2 F) : Fin 3 → F :=
  ![x.1 0 0, (x.1 0 1 + x.1 1 0) * (2 : F)⁻¹, (x.1 0 1 - x.1 1 0) * (2 : F)⁻¹]

@[simp] lemma coords_zero (x : Sl2 F) : coords x 0 = x.1 0 0 := rfl
@[simp] lemma coords_one (x : Sl2 F) :
    coords x 1 = (x.1 0 1 + x.1 1 0) * (2 : F)⁻¹ := rfl
@[simp] lemma coords_two (x : Sl2 F) :
    coords x 2 = (x.1 0 1 - x.1 1 0) * (2 : F)⁻¹ := rfl

/-- Expansion of a traceless matrix in the basis `eb0, eb1, eb2`. -/
lemma eq_linComb_coords (h2 : (2 : F) ≠ 0) (x : Sl2 F) : linComb (coords x) = x := by
  apply Subtype.ext
  rw [linComb_val]
  have htr : x.1 1 1 = - x.1 0 0 := by
    have hx := trace_zero_entry_sum x
    linear_combination hx
  have h2inv : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      coords_zero, coords_one, coords_two, htr, Matrix.of_apply]
  all_goals
    field_simp
    ring

/-- Coordinates of `linComb v` are `v` (in characteristic not two). -/
lemma coords_linComb (h2 : (2 : F) ≠ 0) (v : Fin 3 → F) :
    coords (linComb v) = v := by
  have h2inv : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  funext i
  fin_cases i <;>
    simp only [coords_zero, coords_one, coords_two, linComb_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      Matrix.of_apply]
  all_goals
    field_simp
    ring

/-- The bilinear form `g` in the basis `eb0, eb1, eb2` is
`g(x,y) = 2 (p_x p_y + q_x q_y - r_x r_y)`. -/
lemma sl2g_coords (h2 : (2 : F) ≠ 0) (x y : Sl2 F) :
    sl2g x y = 2 * (coords x 0 * coords y 0 + coords x 1 * coords y 1 -
      coords x 2 * coords y 2) := by
  have hx : x.1 1 1 = - x.1 0 0 := by
    have h := trace_zero_entry_sum x; linear_combination h
  have hy : y.1 1 1 = - y.1 0 0 := by
    have h := trace_zero_entry_sum y; linear_combination h
  have h2inv : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have h4inv : (2 : F)⁻¹ * (2 : F)⁻¹ * 4 = 1 := by
    calc (2 : F)⁻¹ * (2 : F)⁻¹ * 4
        = ((2 : F)⁻¹ * 2) * ((2 : F)⁻¹ * 2) := by ring
      _ = 1 := by rw [h2inv]; ring
  simp only [sl2g, coords_zero, coords_one, coords_two, Zpd.FzpdM2.traceM,
    Matrix.mul_apply, Fin.sum_univ_two]
  rw [hx, hy]
  field_simp
  ring

end Zpd.FZPDM2.M8
