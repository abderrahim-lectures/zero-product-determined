import Research.Zpd.F2V0CertCore

/-! # Exhaustive projected-zero and separator certificates over `ZMod 2`

A sparse form on the 81 nonscalar coordinate monomials is zero-preserving as
soon as it vanishes on the zero tuples among the `8^4` projected inputs.  The
checker below is total natural-number arithmetic.  Its semantic bridge uses
scalar-blindness to project an arbitrary input and the restricted-coordinate
projection of the sparse form.  A second, small evaluation separator proves
that the form is outside `U_f`, without computing the output rank.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.F2V0Negative

local notation "F2" => ZMod 2

/-- A sparse family of restricted coordinate monomials. -/
abbrev WTerms := List (Fin 81 × Nat)

/-- The multilinear form attached to restricted monomials. -/
noncomputable def wForm : WTerms → WGen F2 4
  | [] => 0
  | (q, c) :: ts => c • wCoordForm q + wForm ts

/-- Packed evaluation of a restricted sparse form. -/
def evalWTerms : WTerms → (Fin 4 → VecB) → Nat
  | [], _ => 0
  | (q, c) :: ts, x => if c = 0 then evalWTerms ts x else
      add2 (mul2 c (wCoordCode q x)) (evalWTerms ts x)

/-- Sparse restricted evaluation agrees with its arithmetic implementation. -/
lemma wForm_bmat (ts : WTerms) (x : Fin 4 → VecB) :
    wForm ts (fun s => bmat (x s)) = (evalWTerms ts x : F2) := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      by_cases hc : c = 0
      · subst c
        simp only [evalWTerms, if_pos rfl, ite_true, wForm, Nat.cast_zero,
          zero_smul, zero_add, ih]
      · simp only [evalWTerms, if_neg hc, wForm, add_apply, _root_.smul_apply,
          wCoordForm_bmat, cast_add2, cast_mul2, ih, nsmul_eq_mul]

/-- Cast sparse evaluation is the sum of its individually cast terms. -/
lemma cast_evalWTerms (ts : WTerms) (x : Fin 4 → VecB) :
    (evalWTerms ts x : F2) =
      (ts.map (fun qc => (qc.2 : F2) * (wCoordCode qc.1 x : F2))).sum := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      by_cases hc : c = 0
      · subst c
        simp only [evalWTerms, if_pos rfl, ite_true, List.map_cons, Nat.cast_zero,
          zero_mul, List.sum_cons, zero_add, ih]
      · simp only [evalWTerms, if_neg hc, List.map_cons, List.sum_cons,
          cast_add2, cast_mul2, ih]

/-- Evaluation of an `ofFn` sparse family is its finite sum. -/
lemma evalWTerms_ofFn (c : Fin 81 → Nat) (x : Fin 4 → VecB) :
    (evalWTerms (List.ofFn (fun q => (q, c q))) x : F2) =
      ∑ q, (c q : F2) * (wCoordCode q x : F2) := by
  rw [cast_evalWTerms, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro q _
  rfl

/-- Cast restricted-coordinate evaluation is the product of the four coordinates. -/
lemma cast_wCoordCode (q : Fin 81) (x : Fin 4 → VecB) :
    (wCoordCode q x : F2) = ∏ s, (x s (digitW q s).succ : F2) := by
  simp only [wCoordCode, cast_mul2, Fin.prod_univ_four]

/-- The nonscalar part of a matrix, relative to `(I,E₀₁,E₁₀,E₁₁)`. -/
def nonscalar (X : M2 F2) : M2 F2 := X - coord4 X 0 • 1

/-- Replace every matrix by its nonscalar part. -/
def project (x : Fin 4 → M2 F2) : Fin 4 → M2 F2 := fun s => nonscalar (x s)

/-- Adding a scalar matrix in one slot does not change a scalar-blind form. -/
lemma eval4_update_add_scalar {α : P4c F2} (hα : MemV0 F2 α)
    (x : Fin 4 → M2 F2) (i : Fin 4) (c : F2) :
    eval4 α (Function.update x i (x i + c • (1 : M2 F2))) = eval4 α x := by
  have hz : eval4 α (Function.update x i (c • (1 : M2 F2))) = 0 := by
    have hm := (Zpd.FZPDM2.toML4 (F := F2) α).map_update_smul x i c (1 : M2 F2)
    have he : eval4 α (Function.update x i (1 : M2 F2)) = 0 := by
      apply (Zpd.FZPDM2.V0F3.memV0_iff_eval_with_one α).mp hα i
      simp only [Function.update_self]
    have he' : Zpd.FZPDM2.toML4 (F := F2) α (Function.update x i (1 : M2 F2)) = 0 := by
      rw [Zpd.FZPDM2.toML4_apply]
      exact he
    rw [he', smul_zero] at hm
    simpa only [Zpd.FZPDM2.toML4_apply, eval4_eq_evalP4] using hm
  have hm := (Zpd.FZPDM2.toML4 (F := F2) α).map_update_add x i (x i) (c • (1 : M2 F2))
  have hz' : Zpd.FZPDM2.toML4 (F := F2) α (Function.update x i (c • (1 : M2 F2))) = 0 := by
    rw [Zpd.FZPDM2.toML4_apply]
    exact hz
  rw [hz', add_zero] at hm
  simpa only [Function.update_eq_self, Zpd.FZPDM2.toML4_apply,
    eval4_eq_evalP4] using hm

/-- Subtracting a scalar matrix in one slot does not change a scalar-blind form. -/
lemma eval4_update_nonscalar {α : P4c F2} (hα : MemV0 F2 α)
    (x : Fin 4 → M2 F2) (i : Fin 4) :
    eval4 α (Function.update x i (nonscalar (x i))) = eval4 α x := by
  have h := eval4_update_add_scalar hα x i (-coord4 (x i) 0)
  simpa only [nonscalar, sub_eq_add_neg, neg_smul] using h

/-- Evaluation of a scalar-blind form depends only on the nonscalar parts. -/
lemma eval4_project {α : P4c F2} (hα : MemV0 F2 α) (x : Fin 4 → M2 F2) :
    eval4 α (project x) = eval4 α x := by
  let x1 := Function.update x 0 (nonscalar (x 0))
  let x2 := Function.update x1 1 (nonscalar (x1 1))
  let x3 := Function.update x2 2 (nonscalar (x2 2))
  let x4 := Function.update x3 3 (nonscalar (x3 3))
  have h0 : eval4 α x1 = eval4 α x := eval4_update_nonscalar hα x 0
  have h1 : eval4 α x2 = eval4 α x1 := eval4_update_nonscalar hα x1 1
  have h2 : eval4 α x3 = eval4 α x2 := eval4_update_nonscalar hα x2 2
  have h3 : eval4 α x4 = eval4 α x3 := eval4_update_nonscalar hα x3 3
  have hx : x4 = project x := by
    funext s
    fin_cases s <;> simp [x4, x3, x2, x1, project, Function.update]
  rw [← hx, h3, h2, h1, h0]

/-- Nonidentity coordinates do not see the scalar summand. -/
lemma bcoordLM_nonscalar (r : Fin 3) (X : M2 F2) :
    bcoordLM r.succ (nonscalar X) = bcoordLM r.succ X := by
  fin_cases r <;>
    simp [bcoordLM, nonscalar, entryLM2, coord4]

/-- Restricted coordinate monomials depend only on nonscalar parts. -/
lemma wCoordForm_project (q : Fin 81) (x : Fin 4 → M2 F2) :
    wCoordForm q (project x) = wCoordForm q x := by
  simp only [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, project]
  apply Finset.prod_congr rfl
  intro s _
  exact bcoordLM_nonscalar (digitW q s) (x s)

/-- Restricted sparse forms depend only on nonscalar parts. -/
lemma wForm_project (ts : WTerms) (x : Fin 4 → M2 F2) :
    wForm ts (project x) = wForm ts x := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      simp only [wForm, add_apply, _root_.smul_apply, wCoordForm_project, ih]

/-- Three-dimensional vectors coding a matrix in the nonscalar complement. -/
abbrev WVecB := Fin 3 → F2

/-- Decode a nonscalar coordinate vector. -/
def bmatW (a : WVecB) : M2 F2 :=
  bmat ![0, (a 0).val, (a 1).val, (a 2).val]

/-- Pack a semantic nonscalar vector for the natural-number evaluator. -/
def wcode (a : WVecB) : VecB := ![0, (a 0).val, (a 1).val, (a 2).val]

/-- Decoding a nonscalar vector agrees with its packed representation. -/
lemma bmatW_eq (a : WVecB) : bmatW a = bmat (wcode a) := rfl

/-- Read nonscalar coordinates from an arbitrary matrix. -/
def wVecOfMat (X : M2 F2) : WVecB :=
  ![coord4 X 1, coord4 X 2, coord4 X 3 - coord4 X 0]

/-- Decoding nonscalar coordinates returns the nonscalar part. -/
lemma bmatW_wVecOfMat (X : M2 F2) : bmatW (wVecOfMat X) = nonscalar X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bmatW, wVecOfMat, bmat, stdOfB, matOfVec2, nonscalar, coord4,
      ZMod.natCast_zmod_val, cast_add2, sub_eq_add_neg]

/-- Enumerate the eight binary nonscalar coordinate vectors. -/
def decodeW (n : Fin 8) : WVecB :=
  ![((n.val / 4 % 2 : Nat) : F2), ((n.val / 2 % 2 : Nat) : F2),
    ((n.val % 2 : Nat) : F2)]

/-- The eight-code enumeration is onto. -/
lemma decodeW_surjective : Function.Surjective decodeW :=
  of_decide_eq_true rfl

/-- A restricted monomial point in the three nonidentity coordinates. -/
def monomialPoint (q : Fin 81) : Fin 4 → M2 F2 :=
  fun s => bmat (basisVec2 (digitW q s).succ)

/-- Packed matrices of a restricted monomial point. -/
def monomialCode (q : Fin 81) : Fin 4 → VecB :=
  fun s => stdOfB (basisVec2 (digitW q s).succ)

/-- Natural-number output coordinates at a restricted monomial point. -/
def evalUCode (ac : Fin 24 → Nat) (r : Fin 4) (q : Fin 81) : Nat :=
  evalVec2 ac (monomialCode q) r

/-- Natural-number sparse-form values at a restricted monomial point. -/
def evalPhiCode (ts : WTerms) (q : Fin 81) : Nat :=
  evalWTerms ts (fun s => basisVec2 (digitW q s).succ)

/-- Output-coordinate evaluation agrees with the packed evaluator at entry level. -/
lemma ufBasis_monomial_entry {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (r : Fin 4) (q : Fin 81) :
    ufBasis α r (monomialPoint q) =
      entryLM2 r (matOfVec2 (evalVec2 ac (monomialCode q))) := by
  rw [ufBasis, LinearMap.compMultilinearMap_apply, evalMap_coeffP4_apply]
  rw [matOfVec2_evalVec2 ac hac, eval4_eq_evalP4]
  rfl

/-- Output-coordinate evaluation agrees with the packed natural-number code. -/
lemma ufBasis_monomial {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (r : Fin 4) (q : Fin 81) :
    ufBasis α r (monomialPoint q) = (evalUCode ac r q : F2) := by
  rw [ufBasis_monomial_entry hac]
  fin_cases r <;> rfl

/-- Sparse-form evaluation agrees with the packed evaluator. -/
lemma wForm_monomial (ts : WTerms) (q : Fin 81) :
    wForm ts (monomialPoint q) = (evalPhiCode ts q : F2) := by
  exact wForm_bmat ts (fun s => basisVec2 (digitW q s).succ)

/-- An evaluation functional killing the output coordinates but not `φ`
proves that `φ` is outside `U_f`. -/
lemma not_mem_Uf_of_evaluation_separator {N : ℕ} {α : P4c F2} {φ : WGen F2 4}
    (Z : Fin N → Fin 4 → M2 F2) (c : Fin N → F2)
    (hU : ∀ r, ∑ i, c i * ufBasis α r (Z i) = 0)
    (hφ : ∑ i, c i * φ (Z i) ≠ 0) : φ ∉ Uf (coeffP4 α) := by
  intro hmem
  have hspan := Uf_le_span_ufBasis α hmem
  have hkill : (∑ i, c i • evAt (Z i)) φ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro ψ ⟨r, rfl⟩
      simp only [LinearMap.sum_apply, _root_.smul_apply, smul_eq_mul, evAt_apply]
      exact hU r
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro d a _ ha
      rw [map_smul, ha, smul_zero]
  have hne : (∑ i, c i • evAt (Z i)) φ ≠ 0 := by
    simp only [LinearMap.sum_apply, _root_.smul_apply, smul_eq_mul, evAt_apply]
    exact hφ
  exact hne hkill

/-- A zero-preserving restricted form with an evaluation separator refutes `f`-zpd. -/
theorem not_isFZPD4_of_zeroPreserving_separator {N : ℕ} {α : P4c F2} {φ : WGen F2 4}
    (hzero : ∀ x, eval4 α x = 0 → φ x = 0)
    (Z : Fin N → Fin 4 → M2 F2) (c : Fin N → F2)
    (hU : ∀ r, ∑ i, c i * ufBasis α r (Z i) = 0)
    (hφ : ∑ i, c i * φ (Z i) ≠ 0) : ¬ IsFZPD4 α :=
  not_isFZPD4_of_zeroPreserving_not_mem hzero
    (not_mem_Uf_of_evaluation_separator Z c hU hφ)

/-- One projected tuple passes if a zero quartic forces the sparse form to zero. -/
def zeroPreservingCode (ac : Fin 24 → Nat) (ts : WTerms)
    (a b c d : VecB) : Bool :=
  if evalVec2 ac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d] = zeroVecB then
    if evalWTerms ts ![a, b, c, d] = 0 then true else false
  else true

/-- Packed addition returns reduced binary coordinates. -/
lemma addVec2_mod_two (a b : VecB) (r : Fin 4) :
    addVec2 a b r % 2 = addVec2 a b r := by
  fin_cases r <;> simp [addVec2, add2]

/-- Every coordinate returned by the packed evaluator is reduced modulo two. -/
lemma evalVec2_mod_two (ac : Fin 24 → Nat) (x : Fin 4 → VecB) (r : Fin 4) :
    evalVec2 ac x r % 2 = evalVec2 ac x r := by
  fin_cases r <;> simp only [evalVec2, addVec2_mod_two]

/-- A semantic zero forces the packed, already-reduced output to be exactly zero. -/
lemma evalVec2_eq_zeroVecB_of_eval4 {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (a b c d : VecB)
    (hx : eval4 α ![bmat a, bmat b, bmat c, bmat d] = 0) :
    evalVec2 ac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d] = zeroVecB := by
  have h := matOfVec2_evalVec2 ac hac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d]
  have hvec : (fun s => matOfVec2 (![stdOfB a, stdOfB b, stdOfB c, stdOfB d] s)) =
      ![bmat a, bmat b, bmat c, bmat d] := by
    funext s
    fin_cases s <;> rfl
  rw [hvec, hx] at h
  funext r
  have hc := congrArg (fun X : M2 F2 => coord4 X r) h
  have hz : ((evalVec2 ac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d] r : Nat) : F2) = 0 := by
    fin_cases r <;> exact hc
  have heven : Even (evalVec2 ac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d] r) :=
    ZMod.natCast_eq_zero_iff_even.mp hz
  have hmod := evalVec2_mod_two ac ![stdOfB a, stdOfB b, stdOfB c, stdOfB d] r
  rw [← hmod]
  fin_cases r <;> exact Nat.even_iff.mp heven

/-- Soundness of the one-tuple projected-zero checker. -/
lemma zeroPreservingCode_spec {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (ts : WTerms) (a b c d : VecB)
    (h : zeroPreservingCode ac ts a b c d = true)
    (hx : eval4 α ![bmat a, bmat b, bmat c, bmat d] = 0) :
    wForm ts ![bmat a, bmat b, bmat c, bmat d] = 0 := by
  have he := evalVec2_eq_zeroVecB_of_eval4 hac a b c d hx
  have hc := h
  rw [zeroPreservingCode, if_pos he] at hc
  by_cases hp : evalWTerms ts ![a, b, c, d] = 0
  · have hb := wForm_bmat ts ![a, b, c, d]
    rw [hp] at hb
    have hvec : (fun s => bmat (![a, b, c, d] s)) = ![bmat a, bmat b, bmat c, bmat d] := by
      funext s
      fin_cases s <;> rfl
    rw [hvec] at hb
    exact hb
  · rw [if_neg hp] at hc
    cases hc

/-- Exhaustively check all `8^4` projected nonscalar tuples. -/
def restrictedCheck (ac : Fin 24 → Nat) (ts : WTerms) : Bool :=
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      (List.finRange 8).all fun k =>
        (List.finRange 8).all fun l =>
          zeroPreservingCode ac ts (wcode (decodeW i)) (wcode (decodeW j))
            (wcode (decodeW k)) (wcode (decodeW l))

/-- The exhaustive checker applies to every semantic projected tuple. -/
lemma restrictedCheck_spec {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (ts : WTerms)
    (h : restrictedCheck ac ts = true) (a b c d : WVecB)
    (hx : eval4 α ![bmatW a, bmatW b, bmatW c, bmatW d] = 0) :
    wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
  obtain ⟨i, rfl⟩ := decodeW_surjective a
  obtain ⟨j, rfl⟩ := decodeW_surjective b
  obtain ⟨k, rfl⟩ := decodeW_surjective c
  obtain ⟨l, rfl⟩ := decodeW_surjective d
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  have hk := (List.all_eq_true.mp hj) k (List.mem_finRange k)
  have hl := (List.all_eq_true.mp hk) l (List.mem_finRange l)
  exact zeroPreservingCode_spec hac ts _ _ _ _ hl hx

/-- A successful finite check makes the sparse form zero-preserving everywhere. -/
theorem zeroPreserving_of_restrictedCheck {α : P4c F2} {ac : Fin 24 → Nat}
    (hα : MemV0 F2 α) (hac : ∀ j, (ac j : F2) = α j) (ts : WTerms)
    (h : restrictedCheck ac ts = true) (x : Fin 4 → M2 F2)
    (hx : eval4 α x = 0) : wForm ts x = 0 := by
  have hxp : eval4 α (project x) = 0 := by
    rw [eval4_project hα]
    exact hx
  let a := wVecOfMat (x 0)
  let b := wVecOfMat (x 1)
  let c := wVecOfMat (x 2)
  let d := wVecOfMat (x 3)
  have hpx : project x = ![bmatW a, bmatW b, bmatW c, bmatW d] := by
    funext s
    fin_cases s <;> exact (bmatW_wVecOfMat _).symm
  rw [hpx] at hxp
  have hr : wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 :=
    restrictedCheck_spec hac ts h a b c d hxp
  rw [← hpx, wForm_project] at hr
  exact hr

end Zpd.FzpdM2.F2V0Negative
