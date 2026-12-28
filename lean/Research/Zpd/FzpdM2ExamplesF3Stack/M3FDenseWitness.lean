import M3FDensePolyProof

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fdensecoeff (ZMod 3)

/-- Decoding the entry vector of an arbitrary matrix tuple returns that tuple. -/
lemma matrixOfVar_varOf (x : Fin 4 → M2 F3) : matrixOfVar (varOf x) = x := by
  funext s i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;> rfl

/-- The raw word expansions reduce to the canonical output polynomials modulo three. -/
lemma EpolyRaw_eq (v : Fin 16 → F3) (r : Fin 4) :
    (match r with | 0 => EpolyRaw0 v | 1 => EpolyRaw1 v | 2 => EpolyRaw2 v | 3 => EpolyRaw3 v) =
    (match r with | 0 => Epoly0 v | 1 => Epoly1 v | 2 => Epoly2 v | 3 => Epoly3 v) := by
  fin_cases r <;>
    simp only [EpolyRaw0, EpolyRaw1, EpolyRaw2, EpolyRaw3,
      Epoly0, Epoly1, Epoly2, Epoly3] <;>
    reduce_mod_char! <;> ring

/-- The stored perpendicular witness vanishes on every zero of `fdense`. -/
lemma witness0_zero {x : Fin 4 → M2 F3} (hx : eval4 α x = 0) :
    formOfTerms witness0 x = 0 := by
  let v : Fin 16 → F3 := varOf x
  have hxv : (fun s => matrixOfVar v s) = x := matrixOfVar_varOf x
  have hraw : ∀ r : Fin 4, (match r with | 0 => EpolyRaw0 v | 1 => EpolyRaw1 v | 2 => EpolyRaw2 v | 3 => EpolyRaw3 v) = 0 := by
    intro r
    have hentry := eval4_fdense_entry v r
    rw [hxv, hx] at hentry
    exact hentry.symm.trans (by rfl)
  have hcanon : ∀ r : Fin 4, (match r with | 0 => Epoly0 v | 1 => Epoly1 v | 2 => Epoly2 v | 3 => Epoly3 v) = 0 := by
    intro r
    rw [← EpolyRaw_eq v r]
    exact hraw r
  have h4 : v 4 ^ 3 - v 4 = 0 := by
    generalize v 4 = a
    fin_cases a <;> rfl
  have h7 : v 7 ^ 3 - v 7 = 0 := by
    generalize v 7 = a
    fin_cases a <;> rfl
  have hid := dense_poly_identity_zero v
  have h0 := hcanon 0
  have h1 := hcanon 1
  have h2 := hcanon 2
  have h3 := hcanon 3
  simp only [h4, h7, mul_zero, add_zero, h0, h1, h2, h3] at hid
  rw [formOfTerms_witness0_eq_Wpoly]
  exact hid

end Zpd.FzpdM2.ExamplesF3.FDense
