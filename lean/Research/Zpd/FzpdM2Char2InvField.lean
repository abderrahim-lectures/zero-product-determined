import Research.Zpd.FzpdM2Char2InvCertCheck
import Research.Zpd.FzpdM2Char2InvTransformCheck
import Research.Zpd.FzpdM2Char2InvLegacy

/-!
# Semantic universal-zero constraints over a characteristic-two field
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

variable {F : Type*} [Field F] [CharP F 2]

/-- The canonical ring map from `ZMod 2` to a characteristic-two field. -/
noncomputable def z2ToF : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F

/-- The universal-zero matrix and kernel certificate over `F`. -/
noncomputable def uzAF : Matrix (Fin 39) (Fin 64) F := uzA.map z2ToF
noncomputable def uzCertF : Zpd.FzpdM2Certs.KernelCert (F := F) 39 64 25 where
  B := uzCert.B.map z2ToF
  C := uzCert.C.map z2ToF
  Y := uzCert.Y.map z2ToF

/-- The selected actual rows and their RREF transform over `F`. -/
noncomputable def uzSelectedF : Matrix (Fin 39) (Fin 64) F := uzSelectedZ2.map z2ToF
noncomputable def uzTransformF : Matrix (Fin 39) (Fin 39) F := uzTransformZ2.map z2ToF

lemma z2ToF_natCast (n : Nat) : z2ToF (n : ZMod 2) = (n : F) := by
  exact map_natCast z2ToF n

lemma uzAF_entry (i : Fin 39) (q : Fin 64) :
    uzAF i q = (entryN uzRREF i.val q.val : F) := by
  simp only [uzAF, uzA, z2Mat, Matrix.map_apply, z2ToF_natCast]

lemma uzSelectedF_entry (i : Fin 39) (q : Fin 64) :
    uzSelectedF i q = (entryN uzSelected i.val q.val : F) := by
  simp only [uzSelectedF, uzSelectedZ2, z2Mat, Matrix.map_apply, z2ToF_natCast]

lemma uzCertF_B_entry (q : Fin 64) (j : Fin 25) :
    uzCertF.B q j = (entryN certBData q.val j.val : F) := by
  simp only [uzCertF, uzCert, z2Mat, Matrix.map_apply, z2ToF_natCast]

/-- The kernel certificate remains valid after mapping to `F`. -/
lemma uzCert_check_F : uzCertF.Check (F := F) 39 64 25 uzAF := by
  rcases uzCert_check with ⟨hcb, hab, hya⟩
  refine ⟨?_, ?_, ?_⟩
  · change uzCert.C.map (z2ToF (F := F)) * uzCert.B.map (z2ToF (F := F)) =
      (1 : Matrix (Fin 25) (Fin 25) F)
    rw [← Matrix.map_mul (f := z2ToF (F := F)), hcb]
    simp only [Matrix.map_one, map_zero, map_one]
  · change uzA.map (z2ToF (F := F)) * uzCert.B.map (z2ToF (F := F)) =
      (0 : Matrix (Fin 39) (Fin 25) F)
    rw [← Matrix.map_mul (f := z2ToF (F := F)), hab]
    simp only [Matrix.map_zero, map_zero]
  · change 1 - uzCert.B.map (z2ToF (F := F)) * uzCert.C.map (z2ToF (F := F)) =
      uzCert.Y.map (z2ToF (F := F)) * uzA.map (z2ToF (F := F))
    rw [← Matrix.map_mul (f := z2ToF (F := F)),
      ← Matrix.map_mul (f := z2ToF (F := F))]
    have h := congrArg (fun M : Matrix (Fin 64) (Fin 64) (ZMod 2) =>
      M.map (z2ToF (F := F))) hya
    have hsub : (1 - uzCert.B * uzCert.C).map (z2ToF (F := F)) =
        1 - (uzCert.B * uzCert.C).map (z2ToF (F := F)) := by
      simpa only [Matrix.map_one, map_zero, map_one] using
        (Matrix.map_sub (z2ToF (F := F))
          (fun a b => (z2ToF (F := F)).map_sub a b)
          (1 : Matrix (Fin 64) (Fin 64) (ZMod 2)) (uzCert.B * uzCert.C))
    exact hsub.symm.trans h

/-- The selected-to-RREF identity remains valid after mapping to `F`. -/
lemma uzRREF_eq_transform_F : (uzAF : Matrix (Fin 39) (Fin 64) F) =
    uzTransformF * uzSelectedF := by
  change uzA.map (z2ToF (F := F)) =
    uzTransformZ2.map (z2ToF (F := F)) * uzSelectedZ2.map (z2ToF (F := F))
  rw [← Matrix.map_mul (f := z2ToF (F := F)), uzRREF_eq_transform]

/-- A selected binary universal-zero triple, cast into `F`. -/
def selectedTriple (i : Fin 39) : Fin 3 → M2 F :=
  castTriple (uzTriples.getD i.val [])

lemma matZ_eq_zero_of_even_entries (a : List Int)
    (h : ∀ r : Fin 4, a.getD r.val 0 % 2 = 0) : matZ (F := F) a = 0 := by
  ext i j
  have he := matZ_entry (F := F) a (finProdFinEquiv (i, j))
  rw [entryOfNat_finProd] at he
  have hz : ((a.getD (finProdFinEquiv (i, j)).val 0 : Int) : F) = 0 := by
    apply (CharP.intCast_eq_zero_iff F 2 _).2
    exact Int.dvd_iff_emod_eq_zero.mpr (h (finProdFinEquiv (i, j)))
  exact he.trans hz

/-- Every selected triple is a universal zero over `F`. -/
lemma selectedTriple_universalZero (i : Fin 39) :
    UniversalZero3 (selectedTriple (F := F) i) := by
  intro wi
  have h := (allFin_true_iff 39 (fun i => allFin 6 (fun wi =>
    let pi := perms3.getD wi.val (0, 1, 2)
    allFin 4 (fun r => decide ((selectedWordProd i.val pi).getD r.val 0 % 2 = 0))))).mp
      selectedUnivZeroCheck_true i
  have hw := (allFin_true_iff 6 (fun wi =>
    let pi := perms3.getD wi.val (0, 1, 2)
    allFin 4 (fun r => decide ((selectedWordProd i.val pi).getD r.val 0 % 2 = 0)))).mp h wi
  have hr := (allFin_true_iff 4 (fun r =>
    decide ((selectedWordProd i.val (perms3.getD wi.val (0, 1, 2))).getD r.val 0 % 2 = 0))).mp hw
  change Zpd.wordEval F (Zpd.w wi) (castTriple (uzTriples.getD i.val [])) = 0
  rw [← wordEval_cast]
  apply matZ_eq_zero_of_even_entries
  intro r
  exact of_decide_eq_true (hr r)

/-- Every entry of every selected triple is zero or one. -/
lemma selectedTriple_binary (i : Fin 39) :
    ∀ k r s, selectedTriple (F := F) i k r s = 0 ∨
      selectedTriple (F := F) i k r s = 1 := by
  intro k r s
  have h := (allFin_true_iff 39 (fun i => allFin 3 (fun s =>
    allFin 4 (fun r => decide ((selectedMat i.val s.val).getD r.val 0 = 0 ∨
      (selectedMat i.val s.val).getD r.val 0 = 1))))).mp selectedBitCheck_true i
  have hs := (allFin_true_iff 3 (fun s =>
    allFin 4 (fun r => decide ((selectedMat i.val s.val).getD r.val 0 = 0 ∨
      (selectedMat i.val s.val).getD r.val 0 = 1)))).mp h k
  have hr := (allFin_true_iff 4 (fun r =>
    decide ((selectedMat i.val k.val).getD r.val 0 = 0 ∨
      (selectedMat i.val k.val).getD r.val 0 = 1))).mp hs
  have he := matZ_entry (F := F) (selectedMat i.val k.val) (finProdFinEquiv (r, s))
  rw [entryOfNat_finProd] at he
  change (matZ (selectedMat i.val k.val)) r s = 0 ∨ (matZ (selectedMat i.val k.val)) r s = 1
  rw [he]
  rcases of_decide_eq_true (hr (finProdFinEquiv (r, s))) with h0 | h1
  · rw [h0]
    exact Or.inl (Int.cast_zero)
  · rw [h1]
    exact Or.inr (Int.cast_one)

/-- Pure coordinates on a selected triple agree with the stored row. -/
lemma pureCoord_selectedTriple (i : Fin 39) (q : Fin 64) :
    pureCoord q.val (selectedTriple (F := F) i) = (entryN uzSelected i.val q.val : F) := by
  have h := (allFin_true_iff 39 (fun i => allFin 64 (fun q =>
    decide (entry uzSelected i.val q.val = selectedT i.val q.val)))).mp
      selectedTensorCheck_true i
  have hq := (allFin_true_iff 64 (fun q =>
    decide (entry uzSelected i.val q.val = selectedT i.val q.val))).mp h q
  have heq : selectedT i.val q.val = entry uzSelected i.val q.val :=
    (of_decide_eq_true hq).symm
  rw [show (entryN uzSelected i.val q.val : F) = (selectedT i.val q.val : F) by
    rw [heq]
    exact (Int.cast_natCast (R := F) _).symm]
  simp only [pureCoord, coordForm_apply, Fin.prod_univ_three, selectedT,
    selectedTriple, castTriple, matZ_entry_ofNat, selectedMat, Int.cast_mul,
    Nat.mod_mod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.val_zero, Nat.div_one]
  norm_num

/-- `V2base` implies all selected universal-zero constraints. -/
lemma selected_mulVec_coordVec_eq_zero {v : WGen F 3} (hv : v ∈ V2base F) :
    uzSelectedF *ᵥ coordVec v = 0 := by
  funext i
  have hz := (mem_V2base.mp hv) (selectedTriple i) (selectedTriple_binary i)
    (selectedTriple_universalZero i)
  rw [apply_eq_sum_coordVec] at hz
  simp only [Matrix.mulVec, dotProduct, uzSelectedF_entry, Pi.zero_apply]
  rw [← hz]
  apply Finset.sum_congr rfl
  intro q _
  rw [pureCoord_selectedTriple]
  exact mul_comm _ _

/-- `V2base` implies all RREF universal-zero constraints. -/
lemma uzAF_mulVec_coordVec_eq_zero {v : WGen F 3} (hv : v ∈ V2base F) :
    uzAF *ᵥ coordVec v = 0 := by
  rw [uzRREF_eq_transform_F]
  calc
    (uzTransformF * uzSelectedF) *ᵥ coordVec v =
        uzTransformF *ᵥ (uzSelectedF *ᵥ coordVec v) :=
      (Matrix.mulVec_mulVec (coordVec v) uzTransformF uzSelectedF).symm
    _ = 0 := by
      rw [selected_mulVec_coordVec_eq_zero hv, Matrix.mulVec_zero]

/-- Every form in `V2base` has a 25-coefficient expansion. -/
lemma exists_coordVec_v2_expansion {v : WGen F 3} (hv : v ∈ V2base F) :
    ∃ w : Fin 25 → F, coordVec v = uzCertF.B *ᵥ w := by
  exact (Zpd.FzpdM2Certs.kernel_eq_range_of_check uzCert_check_F (coordVec v)).mp
    (uzAF_mulVec_coordVec_eq_zero hv)

/-- The coordinate rows of the semantic `V₂` basis. -/
def v2Row (j : Fin 25) (q : Fin 64) : Nat := entryN v2Rows j.val q.val

lemma uzCertF_B_eq_v2Row (q : Fin 64) (j : Fin 25) :
    uzCertF.B q j = (v2Row j q : F) := by
  rw [uzCertF_B_entry]
  change (entryN certBData q.val j.val : F) = (entryN v2Rows j.val q.val : F)
  apply congrArg (fun n : Nat => (n : F))
  fin_cases q <;> fin_cases j <;> exact of_decide_eq_true rfl

/-- The trilinear form attached to one semantic `V₂` basis row. -/
noncomputable def v2BasisForm (j : Fin 25) : WGen F 3 :=
  ∑ q : Fin 64, (v2Row j q : F) • pureCoord q

lemma coordVec_v2BasisForm (j : Fin 25) (q : Fin 64) :
    coordVec (v2BasisForm (F := F) j) q = (v2Row j q : F) := by
  simp only [v2BasisForm, coordVec, sum_apply, _root_.smul_apply, smul_eq_mul,
    pureCoord_unitTriple]
  rw [Finset.sum_eq_single q]
  · simp only [ite_true, mul_one]
  · intro p _ hpq
    simp only [if_neg hpq, mul_zero]
  · intro hqmem
    exact absurd (Finset.mem_univ q) hqmem

/-- A linear combination of the 25 semantic basis forms. -/
noncomputable def v2Comb (w : Fin 25 → F) : WGen F 3 :=
  ∑ j : Fin 25, w j • v2BasisForm j

lemma coordVec_v2Comb (w : Fin 25 → F) :
    coordVec (v2Comb (F := F) w) = uzCertF.B *ᵥ w := by
  funext q
  simp only [v2Comb, coordVec, sum_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [show v2BasisForm j (unitTriple q) = (v2Row j q : F) from
    coordVec_v2BasisForm j q, uzCertF_B_eq_v2Row]
  exact mul_comm _ _

/-- The 25-coefficient expansion is an expansion of the form itself. -/
lemma eq_v2Comb {v : WGen F 3} (hv : v ∈ V2base F) :
    ∃ w : Fin 25 → F, v = v2Comb w := by
  rcases exists_coordVec_v2_expansion hv with ⟨w, hw⟩
  refine ⟨w, coordVec_injective ?_⟩
  rw [coordVec_v2Comb]
  exact hw

end Zpd.FzpdM2.Char2Invariant
