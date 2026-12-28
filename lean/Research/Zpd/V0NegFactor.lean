import Research.Zpd.V0NegFive

/-! # Kernel-checked restricted row factors for zero-preserving witnesses -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Pack nonscalar coordinates for the existing evaluator. -/
def wcode (a : WVecZ) : Vec3 := ![0, (a 0).val, (a 1).val, (a 2).val]

/-- The three basis vectors of the nonscalar complement. -/
def wbasisVec (s : Fin 3) : WVecZ := fun r => if r = s then 1 else 0

/-- The restricted slice matrix: four output rows and three fourth-slot basis
columns. -/
def sliceW (ac : Fin 24 → Nat) (a b c : WVecZ) : Matrix (Fin 4) (Fin 3) Nat :=
  fun out s => evalVec ac
    ![stdOfB (wcode a), stdOfB (wcode b), stdOfB (wcode c),
      stdOfB (wcode (wbasisVec s))] out

/-- The restricted witness row in the fourth-slot basis. -/
def ellW (ts : WTerms) (a b c : WVecZ) (r : Fin 3) : Nat :=
  evalWTerms ts ![wcode a, wcode b, wcode c, wcode (wbasisVec r)]

/-- Combine four output rows with natural-number coefficients. -/
def rowCombW (u : Vec3) (M : Matrix (Fin 4) (Fin 3) Nat) (r : Fin 3) : Nat :=
  add3 (add3 (add3 (mul3 (u 0) (M 0 r)) (mul3 (u 1) (M 1 r)))
    (mul3 (u 2) (M 2 r))) (mul3 (u 3) (M 3 r))

/-- Decoding a nonscalar vector agrees with `bmatW`. -/
lemma bmatW_eq (a : WVecZ) : bmatW a = bmat (wcode a) := rfl

/-- The fourth-slot restricted basis decodes to the last three matrix units. -/
lemma bmatW_wbasisVec (s : Fin 3) : bmatW (wbasisVec s) = basisMat4 s.succ := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bmatW, wcode, wbasisVec, bmat, stdOfB, matOfVec, basisMat4,
      basisVec, Zpd.E, cast_add3, ZMod.natCast_zmod_val]

/-- Casting the restricted slice matrix gives the semantic slice. -/
lemma cast_sliceW {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (a b c : WVecZ) (out : Fin 4) (s : Fin 3) :
    (sliceW ac a b c out s : F3) =
      coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)]) out := by
  have h := matOfVec_evalVec ac hac
    ![stdOfB (wcode a), stdOfB (wcode b), stdOfB (wcode c),
      stdOfB (wcode (wbasisVec s))]
  have hc := congrArg (fun X : M2 F3 => coord4 X out) h
  have hvec : (fun t => matOfVec (![stdOfB (wcode a), stdOfB (wcode b),
      stdOfB (wcode c), stdOfB (wcode (wbasisVec s))] t)) =
      ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)] := by
    funext t
    fin_cases t <;> rfl
  rw [hvec] at hc
  simpa only [sliceW, bmatW_eq, bmat, coord4_matOfVec] using hc

/-- Casting the restricted witness row gives the semantic witness values. -/
lemma cast_ellW (ts : WTerms) (a b c : WVecZ) (r : Fin 3) :
    (ellW ts a b c r : F3) =
      wForm ts ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec r)] := by
  have h := (wForm_bmat ts ![wcode a, wcode b, wcode c, wcode (wbasisVec r)]).symm
  have hvec : (fun t => bmat (![wcode a, wcode b, wcode c,
      wcode (wbasisVec r)] t)) = ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec r)] := by
    funext t
    fin_cases t <;> rfl
  rw [hvec] at h
  exact h

/-- Casting a restricted row combination gives its finite sum. -/
lemma cast_rowCombW (u : Vec3) (M : Matrix (Fin 4) (Fin 3) Nat) (r : Fin 3) :
    (rowCombW u M r : F3) = ∑ out : Fin 4, (u out : F3) * (M out r : F3) := by
  simp only [rowCombW, Fin.sum_univ_four, cast_add3, cast_mul3]

/-- The zeroth coordinate of a nonscalar decode is zero. -/
lemma bmatW_zero00 (a : WVecZ) : bmatW a 0 0 = 0 := by
  simp [bmatW, wcode, bmat, stdOfB, matOfVec]

/-- The pattern-based and vector-literal four-tuples agree. -/
lemma tr4_eq_vec {α : Type*} (a b c d : α) :
    Zpd.M2Deg4.tr4 a b c d = ![a, b, c, d] := by
  funext i
  fin_cases i <;> rfl

/-- A checked restricted row factor makes the witness vanish on the zero tuple. -/
lemma zero_of_wRowFactor {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (ts : WTerms)
    (a b c d : WVecZ) (u : Vec3)
    (hx : eval4 α ![bmatW a, bmatW b, bmatW c, bmatW d] = 0)
    (hfactor : ∀ r : Fin 3,
      rowCombW u (sliceW ac a b c) r = ellW ts a b c r) :
    wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
  let v : Fin 4 → F3 := ![0, d 0, d 1, d 2]
  have hv : ∀ r : Fin 4, v r = coord4 (bmatW d) r := by
    intro r
    fin_cases r <;> simp [v, bmatW, wcode, bmat, stdOfB, matOfVec, coord4,
      cast_add3]
  have hd : bmatW d = ∑ s : Fin 4, v s • basisMat4 s := by
    rw [basis4_decomp (bmatW d)]
    apply Finset.sum_congr rfl
    intro s _
    rw [hv s]
  have hxtr : eval4 α (Zpd.M2Deg4.tr4 (bmatW a) (bmatW b) (bmatW c) (bmatW d)) = 0 := hx
  have hxsum : eval4 α (Zpd.M2Deg4.tr4 (bmatW a) (bmatW b) (bmatW c)
      (∑ s : Fin 4, v s • basisMat4 s)) = 0 := by
    rw [← hd]
    exact hxtr
  rw [eval4_slot3_sum] at hxsum
  have hMv : ∀ out : Fin 4, ∑ s : Fin 4, v s *
      coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 s]) out = 0 := by
    intro out
    have h := congrArg (fun X : M2 F3 => coord4 X out) hxsum
    simpa only [coord4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, tr4_eq_vec] using h
  have hfactor' : ∀ r : Fin 3, wForm ts ![bmatW a, bmatW b, bmatW c,
      bmatW (wbasisVec r)] = ∑ out : Fin 4, (u out : F3) *
        coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 r.succ]) out := by
    intro r
    have h := congrArg (fun n : Nat => (n : F3)) (hfactor r)
    rw [cast_rowCombW, cast_ellW] at h
    simp only [cast_sliceW hac, bmatW_wbasisVec] at h
    simpa only [bmatW_wbasisVec] using h.symm
  rw [← tr4_eq_vec, phi_slot3_decomp]
  simp only [← hv]
  simp only [tr4_eq_vec]
  calc
    (∑ s : Fin 4, v s * wForm ts ![bmatW a, bmatW b, bmatW c, basisMat4 s]) =
        ∑ s : Fin 4, v s * ∑ out : Fin 4, (u out : F3) *
          coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 s]) out := by
      apply Finset.sum_congr rfl
      intro s _
      fin_cases s
      · have hv0 : v 0 = 0 := by
          rw [hv 0]
          exact bmatW_zero00 d
        change v 0 * wForm ts ![bmatW a, bmatW b, bmatW c, basisMat4 0] =
          v 0 * ∑ out : Fin 4, (u out : F3) *
            coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 0]) out
        rw [hv0, zero_mul, zero_mul]
      · change v 1 * wForm ts ![bmatW a, bmatW b, bmatW c, basisMat4 (0 : Fin 3).succ] =
          v 1 * ∑ out : Fin 4, (u out : F3) *
            coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 (0 : Fin 3).succ]) out
        rw [← bmatW_wbasisVec 0, hfactor' 0, bmatW_wbasisVec]
      · change v 2 * wForm ts ![bmatW a, bmatW b, bmatW c, basisMat4 (1 : Fin 3).succ] =
          v 2 * ∑ out : Fin 4, (u out : F3) *
            coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 (1 : Fin 3).succ]) out
        rw [← bmatW_wbasisVec 1, hfactor' 1, bmatW_wbasisVec]
      · change v 3 * wForm ts ![bmatW a, bmatW b, bmatW c, basisMat4 (2 : Fin 3).succ] =
          v 3 * ∑ out : Fin 4, (u out : F3) *
            coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 (2 : Fin 3).succ]) out
        rw [← bmatW_wbasisVec 2, hfactor' 2, bmatW_wbasisVec]
    _ = ∑ out : Fin 4, (u out : F3) * ∑ s : Fin 4, v s *
          coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, basisMat4 s]) out := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro out _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro out _
      rw [hMv out, mul_zero]

/-- Decoding respects scalar multiplication. -/
lemma bmatW_smul (c : F3) (a : WVecZ) : bmatW (c • a) = c • bmatW a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bmatW, wcode, bmat, stdOfB, matOfVec, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, cast_add3, ZMod.natCast_zmod_val]

/-- A restricted sparse witness is zero-preserving when every normalized
nonscalar row has a checked output factor. -/
lemma zeroPreserving_of_wnormRowFactors {α : P4c F3} {ac : Fin 24 → Nat}
    (hα : MemV0 F3 α) (hac : ∀ j, (ac j : F3) = α j) (ts : WTerms)
    (u : Fin 14 → Fin 14 → Fin 14 → Vec3)
    (hfactor : ∀ (i j k : Fin 14) (r : Fin 3),
      rowCombW (u i j k) (sliceW ac (wnorm i) (wnorm j) (wnorm k)) r =
        ellW ts (wnorm i) (wnorm j) (wnorm k) r)
    (x : Fin 4 → M2 F3) (hx : eval4 α x = 0) : wForm ts x = 0 := by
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
  by_cases ha0 : a = 0
  · have hz : wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
      apply (wForm ts).map_coord_zero 0
      rw [ha0]
      change matOfVec zeroVec = 0
      exact matOfVec_zero
    rw [← wForm_project ts x, hpx]
    exact hz
  by_cases hb0 : b = 0
  · have hz : wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
      apply (wForm ts).map_coord_zero 1
      rw [hb0]
      change matOfVec zeroVec = 0
      exact matOfVec_zero
    rw [← wForm_project ts x, hpx]
    exact hz
  by_cases hc0 : c = 0
  · have hz : wForm ts ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
      apply (wForm ts).map_coord_zero 2
      rw [hc0]
      change matOfVec zeroVec = 0
      exact matOfVec_zero
    rw [← wForm_project ts x, hpx]
    exact hz
  obtain ⟨ia, ca, hca, ha⟩ := (wnorm_spec a).resolve_left ha0
  obtain ⟨ib, cb, hcb, hb⟩ := (wnorm_spec b).resolve_left hb0
  obtain ⟨ic, cc, hcc, hc⟩ := (wnorm_spec c).resolve_left hc0
  let cs : Fin 4 → F3 := ![ca, cb, cc, 1]
  let y : Fin 4 → M2 F3 := ![bmatW (wnorm ia), bmatW (wnorm ib),
    bmatW (wnorm ic), bmatW d]
  have hxy : (fun s => cs s • y s) = ![bmatW a, bmatW b, bmatW c, bmatW d] := by
    funext s
    fin_cases s <;> simp only [cs, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.cons_val, one_smul]
    · change ca • bmatW (wnorm ia) = bmatW a
      rw [← bmatW_smul, ← ha]
    · change cb • bmatW (wnorm ib) = bmatW b
      rw [← bmatW_smul, ← hb]
    · change cc • bmatW (wnorm ic) = bmatW c
      rw [← bmatW_smul, ← hc]
    · change (1 : F3) • bmatW d = bmatW d
      exact one_smul F3 (bmatW d)
  have hscale : ca * cb * cc ≠ 0 := mul_ne_zero (mul_ne_zero hca hcb) hcc
  have hy : eval4 α y = 0 := by
    have hs := (Zpd.FZPDM2.toML4 (F := F3) α).map_smul_univ cs y
    have hxp' : Zpd.FZPDM2.toML4 (F := F3) α ![bmatW a, bmatW b, bmatW c, bmatW d] = 0 := by
      rw [Zpd.FZPDM2.toML4_apply]
      exact hxp
    rw [hxy, hxp'] at hs
    have hs0 : (∏ s, cs s) • eval4 α y = 0 := by
      simpa only [Zpd.FZPDM2.toML4_apply, eval4_eq_evalP4,
        RingHom.id_apply, smul_zero] using hs.symm
    have hprod : (∏ s, cs s) = ca * cb * cc := by
      rw [Fin.prod_univ_four]
      exact mul_one _
    rw [hprod] at hs0
    exact (smul_eq_zero.mp hs0).resolve_left hscale
  have hy0 : wForm ts y = 0 := by
    apply zero_of_wRowFactor hac ts (wnorm ia) (wnorm ib) (wnorm ic) d (u ia ib ic) hy
    exact hfactor ia ib ic
  have hsφ := (wForm ts).map_smul_univ cs y
  rw [hxy, hy0, smul_zero] at hsφ
  rw [← wForm_project ts x, hpx]
  exact hsφ

end Zpd.FzpdM2.ExamplesF3.V0Negative
