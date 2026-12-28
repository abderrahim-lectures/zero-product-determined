import PolyIdTest2
import FzpdM2ExamplesF3FDenseData
import Research.Zpd.FzpdM2ExamplesF3Base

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

/-- Stored perpendicular witness 0, in matrix-entry coordinates. -/
def witness0 : Terms := [(⟨9, by norm_num⟩, 1), (⟨27, by norm_num⟩, 2), (⟨33, by norm_num⟩, 1), (⟨36, by norm_num⟩, 1), (⟨39, by norm_num⟩, 1), (⟨66, by norm_num⟩, 2), (⟨72, by norm_num⟩, 2), (⟨75, by norm_num⟩, 2), (⟨90, by norm_num⟩, 1), (⟨105, by norm_num⟩, 1), (⟨108, by norm_num⟩, 1), (⟨111, by norm_num⟩, 1), (⟨132, by norm_num⟩, 1), (⟨135, by norm_num⟩, 1), (⟨141, by norm_num⟩, 1), (⟨144, by norm_num⟩, 1), (⟨147, by norm_num⟩, 1), (⟨159, by norm_num⟩, 2), (⟨165, by norm_num⟩, 1), (⟨198, by norm_num⟩, 2), (⟨216, by norm_num⟩, 1), (⟨219, by norm_num⟩, 1), (⟨222, by norm_num⟩, 1), (⟨237, by norm_num⟩, 1)]

/-- Slot and row-major entry index of a variable in `Fin 16`. -/
def varSlot (i : Fin 16) : Fin 4 := ⟨i.val / 4, by have := i.isLt; omega⟩
def varEntry (i : Fin 16) : Fin 4 := ⟨i.val % 4, by have := i.isLt; omega⟩

/-- The 16 matrix entries of a tuple of four matrices. -/
def varOf (x : Fin 4 → M2 F3) : Fin 16 → F3 :=
  fun i => coord4 (x (varSlot i)) (varEntry i)

/-- The tuple of matrices determined by 16 entries. -/
def matrixOfVar (v : Fin 16 → F3) (s : Fin 4) : M2 F3 :=
  fun i j => v ⟨4 * s.val + 2 * i.val + j.val, by omega⟩

lemma varOf_matrixOfVar (v : Fin 16 → F3) : varOf (matrixOfVar v) = v := by
  funext i; fin_cases i <;> rfl


def EpolyRaw0 (x : Fin 16 → F3) : F3 := (33) * (x 0 * x 4 * x 8 * x 12) + (9) * (x 1 * x 6 * x 8 * x 12) + (9) * (x 0 * x 5 * x 10 * x 12) + (2) * (x 1 * x 7 * x 10 * x 12) + (8) * (x 0 * x 4 * x 9 * x 14) + (6) * (x 1 * x 6 * x 9 * x 14) + (3) * (x 0 * x 5 * x 11 * x 14) + (2) * (x 1 * x 7 * x 11 * x 14) + (9) * (x 0 * x 5 * x 8 * x 14) + (4) * (x 1 * x 7 * x 8 * x 14) + (9) * (x 0 * x 4 * x 10 * x 13) + (5) * (x 1 * x 6 * x 10 * x 13) + (4) * (x 0 * x 5 * x 10 * x 15) + (4) * (x 1 * x 7 * x 10 * x 15) + (6) * (x 1 * x 4 * x 10 * x 12) + (8) * (x 0 * x 6 * x 9 * x 12) + (2) * (x 1 * x 6 * x 11 * x 12) + (5) * (x 1 * x 5 * x 10 * x 14) + (2) * (x 0 * x 7 * x 9 * x 14) + (2) * (x 1 * x 4 * x 11 * x 14) + (8) * (x 0 * x 6 * x 8 * x 13) + (2) * (x 0 * x 6 * x 9 * x 15) + (2) * (x 1 * x 6 * x 11 * x 15) + (8) * (x 1 * x 4 * x 8 * x 14) + (3) * (x 1 * x 6 * x 8 * x 15) + (4) * (x 0 * x 7 * x 10 * x 13) + (2) * (x 1 * x 4 * x 10 * x 15) + (3) * (x 0 * x 6 * x 11 * x 13) + (8) * (x 2 * x 5 * x 8 * x 12) + (2) * (x 3 * x 5 * x 10 * x 12) + (6) * (x 2 * x 5 * x 9 * x 14) + (2) * (x 3 * x 5 * x 11 * x 14) + (3) * (x 3 * x 5 * x 8 * x 14) + (6) * (x 2 * x 5 * x 10 * x 13) + (2) * (x 3 * x 5 * x 10 * x 15) + (9) * (x 2 * x 4 * x 9 * x 12) + (3) * (x 2 * x 5 * x 11 * x 12) + (2) * (x 3 * x 4 * x 9 * x 14) + (8) * (x 2 * x 4 * x 8 * x 13) + (4) * (x 2 * x 4 * x 9 * x 15) + (4) * (x 2 * x 5 * x 11 * x 15) + (2) * (x 2 * x 5 * x 8 * x 15) + (2) * (x 3 * x 4 * x 10 * x 13) + (3) * (x 2 * x 4 * x 11 * x 13) + (3) * (x 3 * x 6 * x 9 * x 12) + (4) * (x 3 * x 7 * x 9 * x 14) + (5) * (x 2 * x 6 * x 9 * x 13) + (3) * (x 3 * x 6 * x 9 * x 15) + (4) * (x 2 * x 7 * x 9 * x 12) + (2) * (x 2 * x 7 * x 9 * x 15) + (3) * (x 3 * x 6 * x 8 * x 13) + (2) * (x 2 * x 7 * x 8 * x 13) + (2) * (x 3 * x 7 * x 10 * x 13) + (2) * (x 3 * x 6 * x 11 * x 13) + (4) * (x 2 * x 7 * x 11 * x 13)

def EpolyRaw1 (x : Fin 16 → F3) : F3 := (8) * (x 0 * x 4 * x 8 * x 13) + (6) * (x 1 * x 6 * x 8 * x 13) + (4) * (x 0 * x 5 * x 10 * x 13) + (5) * (x 1 * x 7 * x 10 * x 13) + (2) * (x 0 * x 4 * x 9 * x 15) + (6) * (x 1 * x 6 * x 9 * x 15) + (3) * (x 0 * x 5 * x 11 * x 15) + (8) * (x 1 * x 7 * x 11 * x 15) + (8) * (x 0 * x 4 * x 9 * x 12) + (6) * (x 1 * x 6 * x 9 * x 12) + (6) * (x 0 * x 5 * x 9 * x 14) + (6) * (x 1 * x 7 * x 9 * x 14) + (3) * (x 0 * x 4 * x 11 * x 13) + (6) * (x 1 * x 6 * x 11 * x 13) + (6) * (x 1 * x 4 * x 10 * x 13) + (6) * (x 0 * x 6 * x 9 * x 13) + (3) * (x 0 * x 5 * x 8 * x 15) + (5) * (x 1 * x 5 * x 10 * x 15) + (2) * (x 0 * x 7 * x 9 * x 15) + (7) * (x 0 * x 5 * x 8 * x 12) + (6) * (x 1 * x 5 * x 10 * x 12) + (6) * (x 1 * x 5 * x 11 * x 14) + (2) * (x 0 * x 7 * x 8 * x 13) + (6) * (x 1 * x 4 * x 9 * x 14) + (3) * (x 0 * x 5 * x 11 * x 12) + (3) * (x 0 * x 7 * x 11 * x 13) + (5) * (x 1 * x 5 * x 8 * x 14) + (2) * (x 0 * x 7 * x 9 * x 12) + (6) * (x 2 * x 5 * x 8 * x 13) + (6) * (x 3 * x 5 * x 10 * x 13) + (6) * (x 2 * x 5 * x 9 * x 15) + (2) * (x 1 * x 4 * x 11 * x 15) + (8) * (x 3 * x 5 * x 11 * x 15) + (4) * (x 2 * x 5 * x 9 * x 12) + (5) * (x 3 * x 5 * x 9 * x 14) + (4) * (x 2 * x 5 * x 11 * x 13) + (5) * (x 2 * x 4 * x 9 * x 13) + (3) * (x 1 * x 4 * x 8 * x 15) + (3) * (x 3 * x 4 * x 9 * x 15) + (10) * (x 1 * x 4 * x 8 * x 12) + (3) * (x 3 * x 4 * x 8 * x 13) + (2) * (x 1 * x 4 * x 11 * x 12) + (3) * (x 3 * x 4 * x 11 * x 13) + (4) * (x 3 * x 4 * x 9 * x 12) + (6) * (x 3 * x 6 * x 9 * x 13) + (3) * (x 1 * x 7 * x 8 * x 15) + (9) * (x 3 * x 7 * x 9 * x 15) + (5) * (x 2 * x 7 * x 9 * x 13) + (3) * (x 3 * x 5 * x 8 * x 15) + (3) * (x 1 * x 7 * x 8 * x 12) + (3) * (x 3 * x 7 * x 8 * x 13) + (3) * (x 3 * x 5 * x 8 * x 12) + (2) * (x 1 * x 7 * x 11 * x 12) + (8) * (x 3 * x 7 * x 11 * x 13) + (3) * (x 3 * x 5 * x 11 * x 12) + (3) * (x 3 * x 7 * x 9 * x 12)

def EpolyRaw2 (x : Fin 16 → F3) : F3 := (8) * (x 2 * x 4 * x 8 * x 12) + (3) * (x 3 * x 6 * x 8 * x 12) + (6) * (x 2 * x 5 * x 10 * x 12) + (2) * (x 3 * x 7 * x 10 * x 12) + (5) * (x 2 * x 4 * x 9 * x 14) + (4) * (x 3 * x 6 * x 9 * x 14) + (6) * (x 2 * x 5 * x 11 * x 14) + (8) * (x 3 * x 7 * x 11 * x 14) + (6) * (x 2 * x 5 * x 8 * x 14) + (3) * (x 3 * x 7 * x 8 * x 14) + (6) * (x 2 * x 4 * x 10 * x 13) + (6) * (x 3 * x 6 * x 10 * x 13) + (6) * (x 2 * x 5 * x 10 * x 15) + (8) * (x 3 * x 7 * x 10 * x 15) + (2) * (x 3 * x 4 * x 10 * x 12) + (5) * (x 2 * x 6 * x 9 * x 12) + (3) * (x 3 * x 6 * x 11 * x 12) + (6) * (x 3 * x 5 * x 10 * x 14) + (6) * (x 2 * x 7 * x 9 * x 14) + (2) * (x 3 * x 4 * x 11 * x 14) + (6) * (x 2 * x 6 * x 8 * x 13) + (6) * (x 2 * x 6 * x 9 * x 15) + (7) * (x 3 * x 6 * x 11 * x 15) + (3) * (x 3 * x 4 * x 8 * x 14) + (3) * (x 3 * x 6 * x 8 * x 15) + (6) * (x 2 * x 7 * x 10 * x 13) + (2) * (x 3 * x 4 * x 10 * x 15) + (5) * (x 2 * x 6 * x 11 * x 13) + (8) * (x 0 * x 6 * x 8 * x 12) + (2) * (x 2 * x 7 * x 8 * x 12) + (6) * (x 1 * x 6 * x 10 * x 12) + (6) * (x 0 * x 6 * x 9 * x 14) + (6) * (x 1 * x 6 * x 11 * x 14) + (4) * (x 1 * x 6 * x 8 * x 14) + (5) * (x 0 * x 6 * x 10 * x 13) + (4) * (x 1 * x 6 * x 10 * x 15) + (3) * (x 0 * x 7 * x 10 * x 12) + (3) * (x 2 * x 7 * x 11 * x 12) + (5) * (x 1 * x 7 * x 10 * x 14) + (3) * (x 0 * x 7 * x 11 * x 14) + (10) * (x 2 * x 7 * x 11 * x 15) + (3) * (x 0 * x 7 * x 8 * x 14) + (2) * (x 2 * x 7 * x 8 * x 15) + (4) * (x 0 * x 7 * x 10 * x 15) + (9) * (x 0 * x 4 * x 10 * x 12) + (3) * (x 2 * x 4 * x 11 * x 12) + (6) * (x 0 * x 5 * x 10 * x 14) + (5) * (x 1 * x 4 * x 10 * x 14) + (3) * (x 0 * x 6 * x 11 * x 12) + (3) * (x 0 * x 4 * x 11 * x 14) + (3) * (x 2 * x 4 * x 11 * x 15) + (3) * (x 0 * x 6 * x 11 * x 15) + (8) * (x 0 * x 4 * x 8 * x 14) + (2) * (x 2 * x 4 * x 8 * x 15) + (3) * (x 0 * x 6 * x 8 * x 15) + (3) * (x 0 * x 4 * x 10 * x 15)

def EpolyRaw3 (x : Fin 16 → F3) : F3 := (2) * (x 2 * x 4 * x 8 * x 13) + (3) * (x 3 * x 6 * x 8 * x 13) + (6) * (x 2 * x 5 * x 10 * x 13) + (8) * (x 3 * x 7 * x 10 * x 13) + (2) * (x 2 * x 4 * x 9 * x 15) + (9) * (x 3 * x 6 * x 9 * x 15) + (9) * (x 2 * x 5 * x 11 * x 15) + (33) * (x 3 * x 7 * x 11 * x 15) + (4) * (x 2 * x 4 * x 9 * x 12) + (4) * (x 3 * x 6 * x 9 * x 12) + (5) * (x 2 * x 5 * x 9 * x 14) + (9) * (x 3 * x 7 * x 9 * x 14) + (4) * (x 2 * x 4 * x 11 * x 13) + (9) * (x 3 * x 6 * x 11 * x 13) + (2) * (x 3 * x 4 * x 10 * x 13) + (5) * (x 2 * x 6 * x 9 * x 13) + (2) * (x 2 * x 5 * x 8 * x 15) + (8) * (x 3 * x 5 * x 10 * x 15) + (6) * (x 2 * x 7 * x 9 * x 15) + (2) * (x 2 * x 5 * x 8 * x 12) + (2) * (x 3 * x 5 * x 10 * x 12) + (8) * (x 3 * x 5 * x 11 * x 14) + (2) * (x 2 * x 7 * x 8 * x 13) + (4) * (x 3 * x 4 * x 9 * x 14) + (3) * (x 2 * x 5 * x 11 * x 12) + (8) * (x 2 * x 7 * x 11 * x 13) + (3) * (x 3 * x 5 * x 8 * x 14) + (2) * (x 2 * x 7 * x 9 * x 12) + (2) * (x 0 * x 6 * x 8 * x 13) + (6) * (x 1 * x 6 * x 10 * x 13) + (2) * (x 0 * x 6 * x 9 * x 15) + (8) * (x 1 * x 6 * x 11 * x 15) + (2) * (x 0 * x 6 * x 9 * x 12) + (6) * (x 1 * x 6 * x 9 * x 14) + (3) * (x 0 * x 6 * x 11 * x 13) + (2) * (x 0 * x 7 * x 10 * x 13) + (3) * (x 1 * x 6 * x 8 * x 15) + (9) * (x 1 * x 7 * x 10 * x 15) + (4) * (x 1 * x 6 * x 8 * x 12) + (4) * (x 1 * x 7 * x 10 * x 12) + (8) * (x 1 * x 7 * x 11 * x 14) + (2) * (x 0 * x 7 * x 9 * x 14) + (2) * (x 1 * x 6 * x 11 * x 12) + (3) * (x 1 * x 7 * x 8 * x 14) + (4) * (x 0 * x 4 * x 10 * x 13) + (3) * (x 0 * x 5 * x 10 * x 15) + (3) * (x 0 * x 5 * x 10 * x 12) + (5) * (x 1 * x 5 * x 10 * x 14) + (4) * (x 1 * x 4 * x 10 * x 15) + (2) * (x 1 * x 4 * x 10 * x 12) + (3) * (x 0 * x 5 * x 11 * x 14) + (2) * (x 1 * x 4 * x 11 * x 14) + (2) * (x 0 * x 4 * x 9 * x 14) + (2) * (x 0 * x 5 * x 8 * x 14) + (4) * (x 1 * x 4 * x 8 * x 14)

lemma eval4_fdense_entry (v : Fin 16 → F3) (r : Fin 4) :
    coord4 (eval4 (fdensecoeff F3) (fun s => matrixOfVar v s)) r =
      (match r with | 0 => EpolyRaw0 v | 1 => EpolyRaw1 v | 2 => EpolyRaw2 v | 3 => EpolyRaw3 v) := by
  fin_cases r <;>
  norm_num [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24, Zpd.M2Deg4.word4,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, fdensecoeff, coord4_eq_entry, row4, col4,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, matrixOfVar, EpolyRaw0, EpolyRaw1, EpolyRaw2, EpolyRaw3]
  all_goals ring

/-- Evaluation of a coordinate form on ordinary matrices is the corresponding
product of matrix entries. -/
lemma coordForm_apply_matrix (q : Fin 256) (x : Fin 4 → M2 F3) :
    coordForm q x = ∏ s : Fin 4, coord4 (x s) (digit4 q s) := by
  rw [coordForm, MultilinearMap.compLinearMap_apply]
  simp only [MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_four]
  rfl

/-- Evaluation of a sparse term list on ordinary matrices. -/
lemma formOfTerms_apply_matrix (ts : Terms) (x : Fin 4 → M2 F3) :
    formOfTerms ts x =
      (ts.map fun qc => (qc.2 : F3) * (∏ s : Fin 4, coord4 (x s) (digit4 qc.1 s))).sum := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      simp only [formOfTerms, List.map, List.sum_cons, add_apply, _root_.smul_apply,
        coordForm_apply_matrix, ih, nsmul_eq_mul]

lemma formOfTerms_witness0_eq_Wpoly (x : Fin 4 → M2 F3) :
    formOfTerms witness0 x = Wpoly (varOf x) := by
  rw [formOfTerms_apply_matrix]
  simp only [Wpoly, witness0, List.map, List.sum_cons, List.sum_nil, varOf, varSlot, varEntry,
    coord4_eq_entry, row4, col4, digit4, Fin.prod_univ_four]
  norm_num [Nat.mod_mod]
  ring

end Zpd.FzpdM2.ExamplesF3.FDense
