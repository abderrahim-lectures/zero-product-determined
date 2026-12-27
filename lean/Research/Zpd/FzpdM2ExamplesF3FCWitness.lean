import Research.Zpd.FzpdM2ExamplesF3FCEval

/-! Direct commutator certificate for the stored perpendicular `fC` witness. -/
open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fCcoeff (ZMod 3)

/-- The exact 16 coordinate terms of the stored `fC` witness. -/
def witness0 : Terms := [(⟨97, by norm_num⟩, 2), (⟨98, by norm_num⟩, 1),
  (⟨100, by norm_num⟩, 1), (⟨103, by norm_num⟩, 2), (⟨104, by norm_num⟩, 2),
  (⟨107, by norm_num⟩, 1), (⟨109, by norm_num⟩, 1), (⟨110, by norm_num⟩, 2),
  (⟨145, by norm_num⟩, 1), (⟨146, by norm_num⟩, 2), (⟨148, by norm_num⟩, 2),
  (⟨151, by norm_num⟩, 1), (⟨152, by norm_num⟩, 1), (⟨155, by norm_num⟩, 2),
  (⟨157, by norm_num⟩, 2), (⟨158, by norm_num⟩, 1)]

/-- On coded matrices the stored witness is the paper's commutator formula. -/
lemma witness0_formula_coded (x : Fin 4 → Vec3) :
    (evalTerms witness0 x : F3) =
      (comm (matOfVec (x 0)) (matOfVec (x 1))) 1 1 *
        ((comm (matOfVec (x 2)) (matOfVec (x 3))) 0 1 +
          (comm (matOfVec (x 2)) (matOfVec (x 3))) 1 0) := by
  simp only [witness0, evalTerms, cast_add3, cast_mul3, coordCode,
    comm, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [digit4]
  simp only [matOfVec, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  reduce_mod_char!
  ring

/-- The stored sparse form has the commutator evaluation formula on every tuple. -/
lemma formOfTerms_witness0 (x : Fin 4 → M2 F3) :
    formOfTerms witness0 x =
      (comm (x 0) (x 1)) 1 1 *
        ((comm (x 2) (x 3)) 0 1 + (comm (x 2) (x 3)) 1 0) := by
  let xc : Fin 4 → Vec3 := fun s => vecOfMat (x s)
  have hx : (fun s => matOfVec (xc s)) = x := by
    funext s
    exact matOfVec_vecOfMat (x s)
  rw [← hx, formOfTerms_apply_coded]
  exact witness0_formula_coded xc

/-- Commutators are traceless. -/
lemma trace_comm (a b : M2 F3) : traceM (comm a b) = 0 := by
  simp only [traceM, comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- In characteristic three, the commutator witness vanishes on a zero product
of two traceless `2 × 2` matrices.  After using the trace identities there are
only six entries; the finite `ZMod 3` cases are discharged exactly. -/
lemma comm_witness_zero_of_mul_eq_zero (A B : M2 F3)
    (htA : traceM A = 0) (htB : traceM B = 0) (hprod : A * B = 0) :
    A 1 1 * (B 0 1 + B 1 0) = 0 := by
  have hA0 : A 0 0 = -A 1 1 := by
    simp only [traceM] at htA
    linear_combination htA
  have hB0 : B 0 0 = -B 1 1 := by
    simp only [traceM] at htB
    linear_combination htB
  have h00 := congrArg (fun M : M2 F3 => M 0 0) hprod
  have h01 := congrArg (fun M : M2 F3 => M 0 1) hprod
  have h10 := congrArg (fun M : M2 F3 => M 1 0) hprod
  have h11 := congrArg (fun M : M2 F3 => M 1 1) hprod
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h01 h10 h11
  rw [hA0] at h00 h01
  rw [hB0] at h00 h10
  generalize A 0 1 = a at h00 h01 h10 h11
  generalize A 1 0 = b at h00 h01 h10 h11
  generalize A 1 1 = c at h00 h01 h10 h11 ⊢
  generalize B 0 1 = d at h00 h01 h10 h11 ⊢
  generalize B 1 0 = e at h00 h01 h10 h11 ⊢
  generalize B 1 1 = f at h00 h01 h10 h11
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    first | rfl | contradiction

/-- The stored witness vanishes on every zero of `fC`. -/
lemma witness0_zero {x : Fin 4 → M2 F3} (hx : eval4 α x = 0) :
    formOfTerms witness0 x = 0 := by
  rw [formOfTerms_witness0]
  rw [eval4_fC_comm] at hx
  exact comm_witness_zero_of_mul_eq_zero _ _ (trace_comm _ _) (trace_comm _ _) hx

end Zpd.FzpdM2.ExamplesF3.FC
