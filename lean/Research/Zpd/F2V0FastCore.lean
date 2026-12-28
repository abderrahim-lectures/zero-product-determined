import Research.Zpd.F2V0NegativeCore

/-! # Sparse 81-coordinate evaluation for projected binary zero certificates

The four output forms are expanded once on the 81 nonscalar monomial points.
At an arbitrary projected tuple, only their nonzero sparse coefficients are
then evaluated.  This replaces repeated matrix-word multiplication by linear
sparse-form evaluation while preserving the same `ufBasis` semantics.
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

/-- Base-three digits enumerate all restricted monomial indices. -/
lemma digitW_bijective : Function.Bijective (digitW : Fin 81 → Fin 4 → Fin 3) :=
  of_decide_eq_true rfl

/-- The four row-major coordinates of a decoded nonscalar vector. -/
lemma coord4_bmatW (a : WVecB) : coord4 (bmatW a) = ![0, a 0, a 1, a 2] := by
  funext r
  fin_cases r <;>
    simp [coord4, bmatW, bmat, stdOfB, matOfVec2, ZMod.natCast_zmod_val,
      cast_add2]

/-- A nonidentity packed basis vector needs no identity-coordinate correction. -/
lemma bmat_basisVec2_succ (r : Fin 3) :
    bmat (basisVec2 r.succ) = basisMat4 r.succ := by
  have hs : stdOfB (basisVec2 r.succ) = basisVec2 r.succ := by
    fin_cases r <;> rfl
  rw [bmat, hs, matOfVec2_basisVec2]

/-- A nonscalar vector is the sum of its three nonidentity coordinate matrices. -/
lemma bmatW_basis_decomp (a : WVecB) :
    bmatW a = ∑ r : Fin 3, a r • bmat (basisVec2 r.succ) := by
  have hd := basis4_decomp (bmatW a)
  have hc := coord4_bmatW a
  rw [Fin.sum_univ_four, hc] at hd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, zero_smul, zero_add] at hd
  rw [Fin.sum_univ_three, bmat_basisVec2_succ, bmat_basisVec2_succ,
    bmat_basisVec2_succ]
  convert hd using 1 <;> rfl

/-- `ufBasis` expands over the 81 restricted monomial points. -/
lemma ufBasis_bmatW_expand (α : P4c F2) (r : Fin 4) (x : Fin 4 → WVecB) :
    ufBasis α r (fun s => bmatW (x s)) =
      ∑ q : Fin 81, (∏ s, x s (digitW q s)) *
        ufBasis α r (monomialPoint q) := by
  have hx : (fun s => bmatW (x s)) = fun s =>
      ∑ t : Fin 3, x s t • bmat (basisVec2 t.succ) := by
    funext s
    exact bmatW_basis_decomp (x s)
  calc
    ufBasis α r (fun s => bmatW (x s)) =
        ufBasis α r (fun s => ∑ t : Fin 3, x s t • bmat (basisVec2 t.succ)) :=
      congrArg (ufBasis α r) hx
    _ = ∑ y : Fin 4 → Fin 3, (∏ s, x s (y s)) *
          ufBasis α r (fun s => bmat (basisVec2 (y s).succ)) := by
      have hm := (ufBasis α r).map_sum
        (fun s t => x s t • bmat (basisVec2 t.succ))
      refine hm.trans ?_
      apply Finset.sum_congr rfl
      intro y _
      have hs := (ufBasis α r).map_smul_univ (fun s => x s (y s))
        (fun s => bmat (basisVec2 (y s).succ))
      simpa only [RingHom.id_apply, smul_eq_mul] using hs
    _ = ∑ q : Fin 81, (∏ s, x s (digitW q s)) *
          ufBasis α r (monomialPoint q) := by
      symm
      apply Fintype.sum_bijective digitW digitW_bijective
      intro q
      rfl

/-- All 81 output coefficients, evaluated lazily when the list is used. -/
def outputTerms (ac : Fin 24 → Nat) (r : Fin 4) : WTerms :=
  List.ofFn (fun q => (q, evalUCode ac r q))

/-- Sparse output evaluation agrees with `ufBasis` on projected tuples. -/
lemma ufBasis_bmatW_code {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (r : Fin 4) (x : Fin 4 → WVecB) :
    ufBasis α r (fun s => bmatW (x s)) =
      (evalWTerms (outputTerms ac r) (fun s => wcode (x s)) : F2) := by
  rw [ufBasis_bmatW_expand, outputTerms, evalWTerms_ofFn]
  apply Finset.sum_congr rfl
  intro q _
  rw [ufBasis_monomial hac, cast_wCoordCode]
  have hc : (∏ s, (wcode (x s) (digitW q s).succ : F2)) =
      ∏ s, x s (digitW q s) := by
    apply Finset.prod_congr rfl
    intro s _
    generalize digitW q s = t
    fin_cases t <;> simp [wcode, ZMod.natCast_zmod_val]
  rw [hc, mul_comm]

/-- An output-coordinate form vanishes whenever the matrix evaluation is zero. -/
lemma ufBasis_eq_zero_of_eval4_zero {α : P4c F2} (r : Fin 4)
    (x : Fin 4 → M2 F2) (hx : eval4 α x = 0) : ufBasis α r x = 0 := by
  rw [ufBasis, LinearMap.compMultilinearMap_apply, evalMap_coeffP4_apply]
  rw [← eval4_eq_evalP4, hx]
  rfl

/-- One tuple passes the fast checker when zero output forces the witness to zero. -/
def zeroPreservingFastCode (out : Fin 4 → WTerms) (ts : WTerms)
    (a b c d : VecB) : Bool :=
  if ((evalWTerms (out 0) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 1) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 2) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 3) ![a, b, c, d] : F2) = 0) then
    if (evalWTerms ts ![a, b, c, d] : F2) = 0 then true else false
  else true

/-- Soundness of the sparse one-tuple checker. -/
lemma zeroPreservingFastCode_spec {α : P4c F2} (out : Fin 4 → WTerms)
    (ts : WTerms) (a b c d : VecB)
    (hout : ∀ r, ufBasis α r ![bmat a, bmat b, bmat c, bmat d] =
      (evalWTerms (out r) ![a, b, c, d] : F2))
    (h : zeroPreservingFastCode out ts a b c d = true)
    (hx : eval4 α ![bmat a, bmat b, bmat c, bmat d] = 0) :
    wForm ts ![bmat a, bmat b, bmat c, bmat d] = 0 := by
  have hz : ∀ r, (evalWTerms (out r) ![a, b, c, d] : F2) = 0 := by
    intro r
    rw [← hout r]
    exact ufBasis_eq_zero_of_eval4_zero r _ hx
  have hzall : (evalWTerms (out 0) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 1) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 2) ![a, b, c, d] : F2) = 0 ∧
      (evalWTerms (out 3) ![a, b, c, d] : F2) = 0 := ⟨hz 0, hz 1, hz 2, hz 3⟩
  have hc := h
  rw [zeroPreservingFastCode, if_pos hzall] at hc
  by_cases hp : (evalWTerms ts ![a, b, c, d] : F2) = 0
  · have hb := wForm_bmat ts ![a, b, c, d]
    have hvec : (fun s => bmat (![a, b, c, d] s)) = ![bmat a, bmat b, bmat c, bmat d] := by
      funext s
      fin_cases s <;> rfl
    rw [hvec] at hb
    exact hb.trans hp
  · rw [if_neg hp] at hc
    cases hc

/-- Exhaustively check projected tuples using the four sparse output forms. -/
def restrictedFastCheck (ac : Fin 24 → Nat) (ts : WTerms) : Bool :=
  let out : Fin 4 → WTerms := fun r => outputTerms ac r
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      (List.finRange 8).all fun k =>
        (List.finRange 8).all fun l =>
          zeroPreservingFastCode out ts (wcode (decodeW i)) (wcode (decodeW j))
            (wcode (decodeW k)) (wcode (decodeW l))

/-- The fast exhaustive checker applies to every semantic projected tuple. -/
lemma restrictedFastCheck_spec {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) (ts : WTerms)
    (h : restrictedFastCheck ac ts = true) (a b c d : WVecB)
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
  have hout : ∀ r, ufBasis α r
      ![bmat (wcode (decodeW i)), bmat (wcode (decodeW j)),
        bmat (wcode (decodeW k)), bmat (wcode (decodeW l))] =
      (evalWTerms (outputTerms ac r)
        ![wcode (decodeW i), wcode (decodeW j), wcode (decodeW k), wcode (decodeW l)] : F2) := by
    intro r
    have hcode := ufBasis_bmatW_code hac r ![decodeW i, decodeW j, decodeW k, decodeW l]
    have hvec : (fun s => bmatW (![decodeW i, decodeW j, decodeW k, decodeW l] s)) =
        ![bmat (wcode (decodeW i)), bmat (wcode (decodeW j)),
          bmat (wcode (decodeW k)), bmat (wcode (decodeW l))] := by
      funext s
      fin_cases s <;> rfl
    have hvec2 : (fun s => wcode (![decodeW i, decodeW j, decodeW k, decodeW l] s)) =
        ![wcode (decodeW i), wcode (decodeW j), wcode (decodeW k), wcode (decodeW l)] := by
      funext s
      fin_cases s <;> rfl
    rw [hvec, hvec2] at hcode
    exact hcode
  exact zeroPreservingFastCode_spec (fun r => outputTerms ac r) ts _ _ _ _ hout hl hx

/-- A successful sparse finite check makes the witness zero-preserving everywhere. -/
theorem zeroPreserving_of_restrictedFastCheck {α : P4c F2} {ac : Fin 24 → Nat}
    (hα : MemV0 F2 α) (hac : ∀ j, (ac j : F2) = α j) (ts : WTerms)
    (h : restrictedFastCheck ac ts = true) (x : Fin 4 → M2 F2)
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
    restrictedFastCheck_spec hac ts h a b c d hxp
  rw [← hpx, wForm_project] at hr
  exact hr

end Zpd.FzpdM2.F2V0Negative
