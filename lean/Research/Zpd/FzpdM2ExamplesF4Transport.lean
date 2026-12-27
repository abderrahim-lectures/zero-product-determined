import Research.Zpd.FzpdM2ExamplesF4Upper
import Mathlib.FieldTheory.Perfect

/-!
# Transport to every four-element field

This module transports the dimensions and negativity through a field isomorphism.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Module

namespace Zpd.FzpdM2.ExamplesF4

open F4Arithmetic F4Arithmetic.F4 ExamplesF4Code

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The primitive element of the concrete model satisfies its defining equation. -/
lemma omega_root_F4 : (omega : F4) ^ 2 + omega + 1 = 0 := by
  exact of_decide_eq_true rfl

/-- A four-element field in characteristic two is isomorphic to the concrete model. -/
noncomputable def f4RingEquivCard (F : Type*) [Field F] [CharP F 2] [Fintype F]
    (hcard : Fintype.card F = 4) : F4 ≃+* F := by
  refine FiniteField.ringEquivOfCardEq ?_
  rw [F4.card_F4, hcard]

/-- Two roots of `X²+X+1` in characteristic two differ by `0` or `1`. -/
lemma eq_or_eq_add_one_of_roots {F : Type*} [Field F] [CharP F 2]
    {η ω : F} (hη : η ^ 2 + η + 1 = 0) (hω : ω ^ 2 + ω + 1 = 0) :
    η = ω ∨ η = ω + 1 := by
  have hfactor : (η + ω) * (η + ω + 1) = 0 := by
    calc
      (η + ω) * (η + ω + 1) = (η ^ 2 + η + 1) + (ω ^ 2 + ω + 1) := by
        ring_nf
        reduce_mod_char!
      _ = 0 := by rw [hη, hω, add_zero]
  rcases mul_eq_zero.mp hfactor with h | h
  · exact Or.inl ((CharTwo.add_eq_zero (R := F)).mp h)
  · have ht : η + ω = 1 := (CharTwo.add_eq_zero (R := F)).mp h
    refine Or.inr ?_
    calc
      η = (η + ω) + ω := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 + ω := by rw [ht]
      _ = ω + 1 := add_comm _ _

/-- Squaring exchanges the two roots of `X²+X+1`. -/
lemma square_other_root {F : Type*} [Field F] [CharP F 2]
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (ω + 1) ^ 2 = ω := by
  have hω1 : ω ^ 2 + ω = 1 := (CharTwo.add_eq_zero (R := F)).mp hω
  have hωsq : ω ^ 2 = ω + 1 := by
    calc
      ω ^ 2 = (ω ^ 2 + ω) + ω := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 + ω := by rw [hω1]
      _ = ω + 1 := add_comm _ _
  calc
    (ω + 1) ^ 2 = (ω + 1) * (ω + 1) := by rw [pow_two]
    _ = ω ^ 2 + 1 := by ring_nf; reduce_mod_char!
    _ = ω := by rw [hωsq]; ring_nf; reduce_mod_char!

/-- A ring isomorphism can be chosen to send the concrete `ω` to any specified root. -/
lemma exists_f4RingEquiv {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (hcard : Fintype.card F = 4) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ e : F4 ≃+* F, e omega = ω := by
  let e0 := f4RingEquivCard F hcard
  have hη : (e0 omega) ^ 2 + e0 omega + 1 = 0 := by
    simpa only [map_pow, map_add, map_one, map_zero] using congrArg e0 omega_root_F4
  rcases eq_or_eq_add_one_of_roots hη hω with h | h
  · exact ⟨e0, h⟩
  · refine ⟨e0.trans (frobeniusEquiv F 2), ?_⟩
    change (e0 omega) ^ 2 = ω
    rw [h]
    exact square_other_root hω

/-- `mapP4c` preserves the binary coefficient vector `f_S`. -/
lemma mapP4c_fScoeff {F : Type*} [Field F] (e : F4 ≃+* F) :
    F4Arithmetic.F4.mapP4c e (fScoeff F4) = fScoeff F := by
  funext j
  fin_cases j <;> simp [F4Arithmetic.F4.mapP4c, fScoeff]

/-- `mapP4c` sends the concrete perturbation to the perturbation at `e ω`. -/
lemma mapP4c_fSprimecoeff {F : Type*} [Field F] (e : F4 ≃+* F) :
    F4Arithmetic.F4.mapP4c e (fSprimecoeff F4 omega) = fSprimecoeff F (e omega) := by
  funext j
  fin_cases j <;> simp [F4Arithmetic.F4.mapP4c, fSprimecoeff, fScoeff]

/-- Evaluation commutes with a ring isomorphism on coefficients and matrix inputs. -/
lemma evalMap_mapP4c {F : Type*} [Field F] (e : F4 ≃+* F) (α : P4c F4)
    (x : Fin 4 → M2 F4) :
    evalMap (coeffP4 (F4Arithmetic.F4.mapP4c e α))
        (fun s => Zpd.M2Paper.mapM2 e.toRingHom (x s)) =
      Zpd.M2Paper.mapM2 e.toRingHom (evalMap (coeffP4 α) x) := by
  rw [evalMap_coeffP4_apply, evalMap_coeffP4_apply, F4Arithmetic.F4.mapP4c_eq_mapCoeff4]
  exact Zpd.M2Paper.evalP4_mapCoeff e.toRingHom α x

/-- Map a quadruple of concrete matrices along a ring isomorphism. -/
def mapTuple {F : Type*} [Field F] (e : F4 ≃+* F) (x : Fin 4 → CM) : Fin 4 → M2 F :=
  fun s => Zpd.M2Paper.mapM2 e.toRingHom (decodeM (x s))

/-- The mapped `f_S` table entries remain zeros. -/
lemma evalMap_mapped_fsZ {F : Type*} [Field F] (e : F4 ≃+* F) (i : Fin 251) :
    evalMap (coeffP4 (fScoeff F)) (mapTuple e (fsZ i)) = 0 := by
  unfold mapTuple
  rw [← mapP4c_fScoeff e, evalMap_mapP4c, evalMap_fsZ, Zpd.M2Paper.mapM2_zero]

/-- The mapped `f_S'` table entries remain zeros. -/
lemma evalMap_mapped_fpZ {F : Type*} [Field F] (e : F4 ≃+* F) (i : Fin 251) :
    evalMap (coeffP4 (fSprimecoeff F (e omega))) (mapTuple e (fpZ i)) = 0 := by
  unfold mapTuple
  rw [← mapP4c_fSprimecoeff e, evalMap_mapP4c, evalMap_fpZ, Zpd.M2Paper.mapM2_zero]

/-- Transport a sparse coordinate form along a ring isomorphism. -/
noncomputable def formAMap {F : Type*} [Field F] (e : F4 ≃+* F)
    (supp : List (Fin 256 × C)) : WGen F 4 :=
  supp.foldr (fun p acc => e (F4.decode p.2) • stdForm F p.1 + acc) 0

/-- Standard coordinate monomials commute with the ring isomorphism. -/
lemma stdForm_mapTuple {F : Type*} [Field F] (e : F4 ≃+* F) (q : Fin 256)
    (z : Fin 4 → CM) :
    stdForm F q (mapTuple e z) = e (stdForm F4 q (fun s => decodeM (z s))) := by
  have he : ∀ (r s : Fin 4), eLM F r (mapTuple e z s) = e (F4.decode (z s r)) := by
    intro r s
    fin_cases r <;> rfl
  rw [stdForm_apply, stdForm_decodeM]
  simp only [he, coordCode, decode_cm, map_mul]

/-- Sparse-form evaluation commutes with the ring isomorphism. -/
lemma formAMap_apply {F : Type*} [Field F] (e : F4 ≃+* F)
    (supp : List (Fin 256 × C)) (z : Fin 4 → CM) :
    formAMap e supp (mapTuple e z) = e (formA supp (fun s => decodeM (z s))) := by
  induction supp with
  | nil => simp only [formAMap, formA, List.foldr, zero_apply, map_zero]
  | cons p ps ih =>
      change (e (F4.decode p.2) • stdForm F p.1 + formAMap e ps) (mapTuple e z) =
        e ((F4.decode p.2 • stdForm F4 p.1 + formA ps) (fun s => decodeM (z s)))
      simp only [add_apply, _root_.smul_apply, stdForm_mapTuple, ih,
        smul_eq_mul, map_add, map_mul]

/-- Diagonal pairing for the mapped `f_S` triangular forms. -/
lemma mapped_fs_diag {F : Type*} [Field F] (e : F4 ≃+* F) (j : Fin 251) :
    formAMap e (fsForms j) (mapTuple e (fsZ j)) = 1 := by
  rw [formAMap_apply, fs_diag, map_one]

/-- Off-diagonal pairing for the mapped `f_S` triangular forms. -/
lemma mapped_fs_off {F : Type*} [Field F] (e : F4 ≃+* F) (j i : Fin 251) (hji : j < i) :
    formAMap e (fsForms j) (mapTuple e (fsZ i)) = 0 := by
  rw [formAMap_apply, fs_off j i hji, map_zero]

/-- Diagonal pairing for the mapped `f_S'` triangular forms. -/
lemma mapped_fp_diag {F : Type*} [Field F] (e : F4 ≃+* F) (j : Fin 251) :
    formAMap e (fpForms j) (mapTuple e (fpZ j)) = 1 := by
  rw [formAMap_apply, fp_diag, map_one]

/-- Off-diagonal pairing for the mapped `f_S'` triangular forms. -/
lemma mapped_fp_off {F : Type*} [Field F] (e : F4 ≃+* F) (j i : Fin 251) (hji : j < i) :
    formAMap e (fpForms j) (mapTuple e (fpZ i)) = 0 := by
  rw [formAMap_apply, fp_off j i hji, map_zero]

/-- The mapped `f_S` zero evaluations are linearly independent. -/
lemma linearIndependent_mapped_fsZ {F : Type*} [Field F] (e : F4 ≃+* F) :
    LinearIndependent F (fun i : Fin 251 => evAt (mapTuple e (fsZ i))) :=
  linearIndependent_evAt_of_triangular _ _ (mapped_fs_diag e)
    (fun i j h => mapped_fs_off e j i h)

/-- The mapped `f_S'` zero evaluations are linearly independent. -/
lemma linearIndependent_mapped_fpZ {F : Type*} [Field F] (e : F4 ≃+* F) :
    LinearIndependent F (fun i : Fin 251 => evAt (mapTuple e (fpZ i))) :=
  linearIndependent_evAt_of_triangular _ _ (mapped_fp_diag e)
    (fun i j h => mapped_fp_off e j i h)

/-- The transported lower bound for `f_S`. -/
lemma finrank_Ef_fs_ge_of_ringEquiv {F : Type*} [Field F] (e : F4 ≃+* F) :
    251 ≤ finrank F (Ef (coeffP4 (fScoeff F))) :=
  finrank_Ef_ge_of_independent _ _ (evalMap_mapped_fsZ e) (linearIndependent_mapped_fsZ e)

/-- The transported lower bound for `f_S'`. -/
lemma finrank_Ef_fp_ge_of_ringEquiv {F : Type*} [Field F] (e : F4 ≃+* F) :
    251 ≤ finrank F (Ef (coeffP4 (fSprimecoeff F (e omega)))) :=
  finrank_Ef_ge_of_independent _ _ (evalMap_mapped_fpZ e) (linearIndependent_mapped_fpZ e)

end Zpd.FzpdM2.ExamplesF4
