import Research.Zpd.FzpdM2ExamplesF3Deg4Lite

/-!
# Kernel-checkable certificates for the four explicit quartics over `F_3`

This module defines an entry-vector model of `M_2(ZMod 3)` and proves its
agreement with the paper's `eval4`.  It also contains the small generic
linear-algebra lemmas used by the four certificate modules.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3

local notation "F3" => ZMod 3

/-- A matrix is coded by its four row-major entries, each in `{0,1,2}`. -/
abbrev Vec3 := Fin 4 → Nat

/-- Addition in `ZMod 3`, implemented on natural-number representatives. -/
def add3 (a b : Nat) : Nat := (a + b) % 3

/-- Multiplication in `ZMod 3`, implemented on natural-number representatives. -/
def mul3 (a b : Nat) : Nat := (a * b) % 3

/-- The zero coded matrix. -/
def zeroVec : Vec3 := ![0, 0, 0, 0]

/-- The coded matrix addition. -/
def addVec (a b : Vec3) : Vec3 :=
  ![add3 (a 0) (b 0), add3 (a 1) (b 1), add3 (a 2) (b 2), add3 (a 3) (b 3)]

/-- Multiplication of every entry by a coded scalar. -/
def smulVec (c : Nat) (a : Vec3) : Vec3 :=
  ![mul3 c (a 0), mul3 c (a 1), mul3 c (a 2), mul3 c (a 3)]

/-- Multiplication of two coded `2 × 2` matrices. -/
def mmVec (a b : Vec3) : Vec3 :=
  ![add3 (mul3 (a 0) (b 0)) (mul3 (a 1) (b 2)),
    add3 (mul3 (a 0) (b 1)) (mul3 (a 1) (b 3)),
    add3 (mul3 (a 2) (b 0)) (mul3 (a 3) (b 2)),
    add3 (mul3 (a 2) (b 1)) (mul3 (a 3) (b 3))]

/-- The word `j` evaluated on four coded matrices. -/
def wordVec (j : Fin 24) (x : Fin 4 → Vec3) : Vec3 :=
  mmVec (mmVec (mmVec (x (Zpd.M2Deg4.w4 j 0)) (x (Zpd.M2Deg4.w4 j 1)))
    (x (Zpd.M2Deg4.w4 j 2))) (x (Zpd.M2Deg4.w4 j 3))

/-- The residue representative of a coefficient in `ZMod 3`. -/
def codeCoeff (x : F3) : Nat :=
  match x with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | _ => 2

/-- The four matrix units as coded matrices. -/
def basisVec : Fin 4 → Vec3 :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- A scaled word, with a lazily reducing zero-coefficient branch.  The branch
is important for kernel checks of sparse quartics: no matrix word is evaluated
when its coefficient is zero. -/
def termVec (c : Nat) (a : Vec3) : Vec3 := if c = 0 then zeroVec else smulVec c a

/-- A quartic form evaluated by packed natural-number arithmetic. -/
def evalVec (α : Fin 24 → Nat) (x : Fin 4 → Vec3) : Vec3 :=
  addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (addVec (termVec (α 0) (wordVec 0 x)) (termVec (α 1) (wordVec 1 x))) (termVec (α 2) (wordVec 2 x))) (termVec (α 3) (wordVec 3 x))) (termVec (α 4) (wordVec 4 x))) (termVec (α 5) (wordVec 5 x))) (termVec (α 6) (wordVec 6 x))) (termVec (α 7) (wordVec 7 x))) (termVec (α 8) (wordVec 8 x))) (termVec (α 9) (wordVec 9 x))) (termVec (α 10) (wordVec 10 x))) (termVec (α 11) (wordVec 11 x))) (termVec (α 12) (wordVec 12 x))) (termVec (α 13) (wordVec 13 x))) (termVec (α 14) (wordVec 14 x))) (termVec (α 15) (wordVec 15 x))) (termVec (α 16) (wordVec 16 x))) (termVec (α 17) (wordVec 17 x))) (termVec (α 18) (wordVec 18 x))) (termVec (α 19) (wordVec 19 x))) (termVec (α 20) (wordVec 20 x))) (termVec (α 21) (wordVec 21 x))) (termVec (α 22) (wordVec 22 x))) (termVec (α 23) (wordVec 23 x))

/-- Interpret a coded matrix as a matrix over `ZMod 3`. -/
def matOfVec (a : Vec3) : M2 F3
  | 0, 0 => (a 0 : F3)
  | 0, 1 => (a 1 : F3)
  | 1, 0 => (a 2 : F3)
  | 1, 1 => (a 3 : F3)

/-- Coefficient casting agrees with taking the residue representative. -/
lemma cast_codeCoeff (x : F3) : (codeCoeff x : F3) = x := by
  fin_cases x <;> rfl

/-- Casting `add3` gives addition in `ZMod 3`. -/
lemma cast_add3 (a b : Nat) : (add3 a b : F3) = (a : F3) + (b : F3) := by
  rw [add3, ZMod.natCast_mod, Nat.cast_add]

/-- Casting `mul3` gives multiplication in `ZMod 3`. -/
lemma cast_mul3 (a b : Nat) : (mul3 a b : F3) = (a : F3) * (b : F3) := by
  rw [mul3, ZMod.natCast_mod, Nat.cast_mul]

/-- The zero coded matrix decodes to zero. -/
lemma matOfVec_zero : matOfVec zeroVec = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Decoding respects matrix addition. -/
lemma matOfVec_addVec (a b : Vec3) :
    matOfVec (addVec a b) = matOfVec a + matOfVec b := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact cast_add3 _ _

/-- Decoding respects scalar multiplication by a coded scalar. -/
lemma matOfVec_smulVec (c : Nat) (a : Vec3) :
    matOfVec (smulVec c a) = (c : F3) • matOfVec a := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact cast_mul3 _ _

/-- Decoding respects matrix multiplication. -/
lemma matOfVec_mmVec (a b : Vec3) :
    matOfVec (mmVec a b) = matOfVec a * matOfVec b := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change (add3 (mul3 (a 0) (b 0)) (mul3 (a 1) (b 2)) : F3) =
      (a 0 : F3) * (b 0) + (a 1) * (b 2)
    rw [cast_add3, cast_mul3, cast_mul3]
  · change (add3 (mul3 (a 0) (b 1)) (mul3 (a 1) (b 3)) : F3) =
      (a 0 : F3) * (b 1) + (a 1) * (b 3)
    rw [cast_add3, cast_mul3, cast_mul3]
  · change (add3 (mul3 (a 2) (b 0)) (mul3 (a 3) (b 2)) : F3) =
      (a 2 : F3) * (b 0) + (a 3) * (b 2)
    rw [cast_add3, cast_mul3, cast_mul3]
  · change (add3 (mul3 (a 2) (b 1)) (mul3 (a 3) (b 3)) : F3) =
      (a 2 : F3) * (b 1) + (a 3) * (b 3)
    rw [cast_add3, cast_mul3, cast_mul3]

/-- Decoding respects evaluation of a permutation word. -/
lemma matOfVec_wordVec (j : Fin 24) (x : Fin 4 → Vec3) :
    matOfVec (wordVec j x) = Zpd.M2Deg4.word4 j (fun s => matOfVec (x s)) := by
  simp only [wordVec, Zpd.M2Deg4.word4, matOfVec_mmVec]

/-- Decoding a lazily scaled word agrees with scalar multiplication. -/
lemma matOfVec_termVec (c : Nat) (a : Vec3) :
    matOfVec (termVec c a) = (c : F3) • matOfVec a := by
  unfold termVec
  split_ifs with h
  · subst c
    rw [matOfVec_zero]
    simp only [Nat.cast_zero, zero_smul]
  · exact matOfVec_smulVec c a

/-- Decoding respects full quartic evaluation. -/
lemma matOfVec_evalVec {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (x : Fin 4 → Vec3) :
    matOfVec (evalVec ac x) = eval4 α (fun s => matOfVec (x s)) := by
  simp only [evalVec, eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24,
    matOfVec_addVec, matOfVec_termVec, matOfVec_wordVec, hac]

/-- The coded matrix units decode to the basis used by `M4`. -/
lemma matOfVec_basisVec (r : Fin 4) : matOfVec (basisVec r) = basisMat4 r := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The computable slice matrix, with entries represented by naturals. -/
def sliceVec (α : Fin 24 → Nat) (a b c : Vec3) : Matrix (Fin 4) (Fin 4) Nat :=
  fun r s => evalVec α ![a, b, c, basisVec s] r

/-- The selected entry of a decoded matrix is the selected coded entry. -/
lemma coord4_matOfVec (a : Vec3) (r : Fin 4) :
    coord4 (matOfVec a) r = (a r : F3) := by
  fin_cases r <;> rfl

/-- Every entry of `sliceVec` casts to the corresponding entry of `M4`. -/
lemma cast_sliceVec {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (a b c : Vec3) (r s : Fin 4) :
    (sliceVec ac a b c r s : F3) =
      M4 α (matOfVec a) (matOfVec b) (matOfVec c) r s := by
  have h := congrArg (fun X : M2 F3 => coord4 X r)
    (matOfVec_evalVec ac hac ![a, b, c, basisVec s])
  have hvec : (fun t : Fin 4 => matOfVec (![a, b, c, basisVec s] t)) =
      Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c) (basisMat4 s) := by
    funext t
    fin_cases t
    · rfl
    · rfl
    · rfl
    · exact matOfVec_basisVec s
  rw [hvec] at h
  change (evalVec ac ![a, b, c, basisVec s] r : F3) =
    coord4 (eval4 α (Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c)
      (basisMat4 s))) r
  rw [← coord4_matOfVec]
  exact h

/-- A base-four coordinate index selects one entry in each slot. -/
def digit4 (q : Fin 256) (s : Fin 4) : Fin 4 :=
  ⟨(q.val / 4 ^ (3 - s.val)) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The coordinate multilinear form indexed by `q`. -/
noncomputable def coordForm (q : Fin 256) : WGen F3 4 :=
  (MultilinearMap.mkPiAlgebra F3 (Fin 4) F3).compLinearMap
    (fun s => entryLM (digit4 q s))
where
  entryLM (r : Fin 4) : M2 F3 →ₗ[F3] F3 :=
    { toFun := fun X => coord4 X r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Evaluation of one coordinate form on coded matrices. -/
def coordCode (q : Fin 256) (x : Fin 4 → Vec3) : Nat :=
  mul3 (mul3 (mul3 (x 0 (digit4 q 0)) (x 1 (digit4 q 1)))
    (x 2 (digit4 q 2))) (x 3 (digit4 q 3))

/-- `coordForm` agrees with `coordCode`. -/
lemma coordForm_apply_coded (q : Fin 256) (x : Fin 4 → Vec3) :
    coordForm q (fun s => matOfVec (x s)) = (coordCode q x : F3) := by
  rw [coordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  change coord4 (matOfVec (x 0)) (digit4 q 0) * coord4 (matOfVec (x 1)) (digit4 q 1) *
    coord4 (matOfVec (x 2)) (digit4 q 2) * coord4 (matOfVec (x 3)) (digit4 q 3) = _
  simp only [coord4_matOfVec, coordCode, cast_mul3]

/-- A sparse list of coordinate indices and natural-number coefficients. -/
abbrev Terms := List (Fin 256 × Nat)

/-- The multilinear form attached to a sparse coefficient list. -/
noncomputable def formOfTerms : Terms → WGen F3 4
  | [] => 0
  | (q, c) :: ts => c • coordForm q + formOfTerms ts

/-- Evaluation of a sparse coefficient list by modular arithmetic. -/
def evalTerms : Terms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (q, c) :: ts, x => add3 (mul3 c (coordCode q x)) (evalTerms ts x)

/-- Sparse-form evaluation agrees with its arithmetic implementation. -/
lemma formOfTerms_apply_coded (ts : Terms) (x : Fin 4 → Vec3) :
    formOfTerms ts (fun s => matOfVec (x s)) = (evalTerms ts x : F3) := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      simp only [formOfTerms, evalTerms, add_apply, _root_.smul_apply,
        coordForm_apply_coded, cast_add3, cast_mul3, ih, nsmul_eq_mul]

/-- Four coordinate forms `τ_r ∘ f` spanning the candidate `U_f`. -/
noncomputable def ufBasis (α : P4c F3) (r : Fin 4) : WGen F3 4 :=
  (coordForm.entryLM r).compMultilinearMap (evalMap (coeffP4 α))

/-- Each `ufBasis` form belongs to `U_f`. -/
lemma ufBasis_mem_Uf (α : P4c F3) (r : Fin 4) :
    ufBasis α r ∈ Uf (coeffP4 α) := by
  exact Submodule.subset_span ⟨coordForm.entryLM r, rfl⟩

/-- Each `ufBasis` form vanishes on every zero of the quartic. -/
lemma ufBasis_zero (α : P4c F3) {x : Fin 4 → M2 F3}
    (hx : evalMap (coeffP4 α) x = 0) (r : Fin 4) : ufBasis α r x = 0 := by
  simp only [ufBasis, LinearMap.compMultilinearMap_apply, hx, map_zero]

/-- The coefficient vector of a matrix in the standard matrix-unit basis. -/
def vecOfMat (X : M2 F3) : Vec3 := fun r => (coord4 X r).val

/-- Decoding the coefficient vector of a matrix returns that matrix. -/
lemma matOfVec_vecOfMat (X : M2 F3) : matOfVec (vecOfMat X) = X := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact ZMod.natCast_zmod_val (coord4 X 0)
  · exact ZMod.natCast_zmod_val (coord4 X 1)
  · exact ZMod.natCast_zmod_val (coord4 X 2)
  · exact ZMod.natCast_zmod_val (coord4 X 3)

/-- The matrix used to pair a family of forms with test tuples. -/
noncomputable def evalMat {k : Nat} (forms : Fin k → WGen F3 4)
    (points : Fin k → Fin 4 → M2 F3) : Matrix (Fin k) (Fin k) F3 :=
  fun i j => forms j (points i)

/-- An explicit left inverse of the evaluation pairing proves independence. -/
lemma linearIndependent_of_evalMat_leftInverse {k : Nat}
    (forms : Fin k → WGen F3 4) (points : Fin k → Fin 4 → M2 F3)
    (L : Matrix (Fin k) (Fin k) F3)
    (hL : L * evalMat forms points = 1) : LinearIndependent F3 forms := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hBv : evalMat forms points *ᵥ g = 0 := by
    ext i
    have hi := congrArg (fun φ : WGen F3 4 => φ (points i)) hg
    simp only [evalMat, Matrix.mulVec, dotProduct, map_zero, Pi.zero_apply]
    simpa only [MultilinearMap.sum_apply, zero_apply, _root_.smul_apply, smul_eq_mul, mul_comm] using hi
  have hleft := congrArg (fun v : Fin k → F3 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * evalMat forms points) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L (evalMat forms points)).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- Triangular evaluation at coded zero tuples proves independence of their
evaluation functionals. -/
lemma linearIndependent_evAt_of_triangular {N : Nat}
    (Z : Fin N → Fin 4 → M2 F3) (ψ : Fin N → WGen F3 4)
    (hdiag : ∀ i, ψ i (Z i) = 1)
    (htri : ∀ i j, j < i → ψ j (Z i) = 0) :
    LinearIndependent F3 (fun i => evAt (Z i)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval : ∀ l : Fin N, ∑ i ∈ s, g i * ψ l (Z i) = 0 := by
    intro l
    have h : (∑ i ∈ s, g i • evAt (Z i)) (ψ l) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F3 (WGen F3 4) => Φ (ψ l)) hg
    simpa [evAt_apply] using h
  have H : ∀ n : Nat, ∀ l : Fin N, l.val < n → l ∈ s → g l = 0 := by
    intro n
    induction n with
    | zero => intro l hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro l hlt hl
        have hcollapse : ∑ i ∈ s, g i * ψ l (Z i) = g l := by
          rw [Finset.sum_eq_single l]
          · rw [hdiag l]; simp only [mul_one]
          · intro b hb hbl
            by_cases hltb : b.val < l.val
            · have hbn : b.val < n := Nat.lt_of_lt_of_le hltb (Nat.le_of_lt_succ hlt)
              rw [ih b hbn hb]; simp only [zero_mul]
            · have hle : l.val ≤ b.val := Nat.le_of_not_lt hltb
              have hne : l.val ≠ b.val := by
                intro hEq
                apply hbl
                exact Fin.ext hEq.symm
              have hltl : l < b := Nat.lt_of_le_of_ne hle hne
              rw [htri b l hltl]; simp only [mul_zero]
          · intro hnot; exact absurd hl hnot
        have hl' := heval l
        rw [hcollapse] at hl'
        exact hl'
  exact H (j.val + 1) j (Nat.lt_succ_self _) hj


/-- Evaluation of `ufBasis` on a tuple of coded matrix units. -/
lemma ufBasis_apply_coded {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (r : Fin 4) (x : Fin 4 → Vec3) :
    ufBasis α r (fun s => matOfVec (x s)) = (evalVec ac x r : F3) := by
  rw [ufBasis, LinearMap.compMultilinearMap_apply, evalMap_coeffP4_apply]
  change coord4 (eval4 α (fun s => matOfVec (x s))) r = (evalVec ac x r : F3)
  rw [← matOfVec_evalVec ac hac]
  simpa only using coord4_matOfVec (evalVec ac x) r

/-- The coefficient row of a sparse form in the fourth slot. -/
def ellTerms (ts : Terms) (a b c : Vec3) : Vec3 :=
  fun s => evalTerms ts ![a, b, c, basisVec s]

/-- `ellTerms` casts to the coefficient row used by the slice lemmas. -/
lemma cast_ellTerms (ts : Terms) (a b c : Vec3) (r : Fin 4) :
    (ellTerms ts a b c r : F3) =
      ellVec (formOfTerms ts) (matOfVec a) (matOfVec b) (matOfVec c) r := by
  have h := (formOfTerms_apply_coded ts ![a, b, c, basisVec r]).symm
  have hvec : (fun t : Fin 4 => matOfVec (![a, b, c, basisVec r] t)) =
      Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c) (basisMat4 r) := by
    funext t
    fin_cases t
    · rfl
    · rfl
    · rfl
    · exact matOfVec_basisVec r
  rw [hvec] at h
  change (evalTerms ts ![a, b, c, basisVec r] : F3) =
    formOfTerms ts (Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c)
      (basisMat4 r))
  exact h

/-- A row combination of a coded `4 × 4` matrix. -/
def rowComb (u : Vec3) (M : Matrix (Fin 4) (Fin 4) Nat) (r : Fin 4) : Nat :=
  add3 (add3 (add3 (mul3 (u 0) (M 0 r)) (mul3 (u 1) (M 1 r)))
    (mul3 (u 2) (M 2 r))) (mul3 (u 3) (M 3 r))

/-- Casting a row combination gives the ordinary dot product. -/
lemma cast_rowComb (u : Vec3) (M : Matrix (Fin 4) (Fin 4) Nat) (r : Fin 4) :
    (rowComb u M r : F3) = ∑ s : Fin 4, (u s : F3) * (M s r : F3) := by
  simp only [rowComb, Fin.sum_univ_four, cast_add3, cast_mul3]

/-- Subtraction in `ZMod 3`, on natural representatives. -/
def sub3 (a b : Nat) : Nat := (a + 3 - b % 3) % 3

/-- The inverse of a nonzero element of `ZMod 3`. -/
def inv3 (a : Nat) : Nat := if a % 3 = 1 then 1 else if a % 3 = 2 then 2 else 0

/-- Read a list entry, returning zero outside the list. -/
def listGet (row : List Nat) (i : Nat) : Nat := row.getD i 0

/-- The augmented rows of a four-equation linear system. -/
def initialRows (M : Matrix (Fin 4) (Fin 4) Nat) (rhs : Vec3) : List (List Nat) :=
  List.ofFn fun r => (List.ofFn fun s => M s r) ++ [rhs r]

/-- Multiply every entry of a row by a coded scalar. -/
def scaleRow (c : Nat) (row : List Nat) : List Nat := row.map (mul3 c)

/-- Subtract a multiple of the pivot row from another row. -/
def eliminateRow (factor : Nat) (pivot row : List Nat) : List Nat :=
  List.zipWith (fun x y => sub3 x (mul3 factor y)) row pivot

/-- Swap two rows in a small list of rows. -/
def swapRows (rows : List (List Nat)) (i j : Nat) : List (List Nat) :=
  (rows.set i (rows.getD j [])).set j (rows.getD i [])

/-- Whether a row is a pivot row in a specified column. -/
def isPivotRow (row : List Nat) (col : Nat) : Bool :=
  listGet row col == 1 && (List.range col).all fun k => listGet row k == 0


/-- One Gauss-Jordan pivot step.  No correctness property is assumed for this
search function; its output is always checked independently. -/
def elimStage (rows : List (List Nat)) (col : Nat) : List (List Nat) :=
  let rank := (List.range col).countP fun c => rows.any (fun row => isPivotRow row c)
  match (rows.drop rank).findIdx? (fun row => listGet row col % 3 != 0) with
  | none => rows
  | some p =>
      let rs := swapRows rows rank (rank + p)
      let pr := rs.getD rank []
      let pr' := scaleRow (inv3 (listGet pr col)) pr
      let rs' := rs.set rank pr'
      rs'.mapIdx fun i row => if i = rank then row else
        eliminateRow (listGet row col) pr' row

/-- Four Gauss-Jordan steps used by the unverified row-factor solver. -/
def rrefRows (M : Matrix (Fin 4) (Fin 4) Nat) (rhs : Vec3) : List (List Nat) :=
  elimStage (elimStage (elimStage (elimStage (initialRows M rhs) 0) 1) 2) 3

/-- Read one solution coordinate from the reduced rows. -/
def solutionEntry (rows : List (List Nat)) (col : Nat) : Nat :=
  match rows.find? (fun row => isPivotRow row col) with
  | some row => listGet row 4
  | none => 0

/-- Candidate solution of `u * M = rhs`, checked before use. -/
def solve4 (M : Matrix (Fin 4) (Fin 4) Nat) (rhs : Vec3) : Vec3 :=
  let rs := rrefRows M rhs
  ![solutionEntry rs 0, solutionEntry rs 1, solutionEntry rs 2, solutionEntry rs 3]


/-- A normalized matrix: zero, or the first nonzero entry is one.  Constructor
names record which entry is the first nonzero one. -/
inductive NormRep where
  | zero
  | slot0 (a b c : Fin 3)
  | slot1 (a b : Fin 3)
  | slot2 (a : Fin 3)
  | slot3
  deriving DecidableEq, Fintype

/-- Decode a normalized representative to its coded matrix. -/
def normOfV : NormRep → Vec3
  | .zero, _ => 0
  | .slot0 _ _ _, 0 => 1
  | .slot0 a _ _, 1 => a.val
  | .slot0 _ b _, 2 => b.val
  | .slot0 _ _ c, 3 => c.val
  | .slot1 _ _, 0 => 0
  | .slot1 _ _, 1 => 1
  | .slot1 a _, 2 => a.val
  | .slot1 _ b, 3 => b.val
  | .slot2 _, 0 => 0
  | .slot2 _, 1 => 0
  | .slot2 _, 2 => 1
  | .slot2 a, 3 => a.val
  | .slot3, 0 => 0
  | .slot3, 1 => 0
  | .slot3, 2 => 0
  | .slot3, 3 => 1

/-- The first nonzero coordinate, or one for the zero matrix. -/
def normScalarOfMat (X : M2 F3) : F3 :=
  if coord4 X 0 = 0 then if coord4 X 1 = 0 then if coord4 X 2 = 0 then
    if coord4 X 3 = 0 then 1 else coord4 X 3 else coord4 X 2 else coord4 X 1
  else coord4 X 0

/-- The normalized representative obtained by multiplying by the first nonzero
coordinate. -/
def normRepOfMat (X : M2 F3) : NormRep :=
  let c := normScalarOfMat X
  if coord4 X 0 = 0 then
    if coord4 X 1 = 0 then
      if coord4 X 2 = 0 then
        if coord4 X 3 = 0 then .zero
        else .slot3
      else .slot2 ⟨(c * coord4 X 3).val, ZMod.val_lt _⟩
    else .slot1 ⟨(c * coord4 X 2).val, ZMod.val_lt _⟩ ⟨(c * coord4 X 3).val, ZMod.val_lt _⟩
  else .slot0 ⟨(c * coord4 X 1).val, ZMod.val_lt _⟩ ⟨(c * coord4 X 2).val, ZMod.val_lt _⟩
    ⟨(c * coord4 X 3).val, ZMod.val_lt _⟩

/-- The normalizing scalar is nonzero. -/
lemma normScalarOfMat_ne_zero (X : M2 F3) : normScalarOfMat X ≠ 0 := by
  simp only [normScalarOfMat]
  split_ifs with h0 h1 h2 h3
  · exact one_ne_zero
  · exact h3
  · exact h2
  · exact h1
  · exact h0

/-- Every nonzero element of `ZMod 3` is its own inverse. -/
lemma zmod3_mul_self_eq_one_of_ne_zero (x : F3) (hx : x ≠ 0) : x * x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl
  · rfl

/-- Every matrix is a nonzero scalar multiple of its normal representative. -/
lemma normRepOfMat_spec (X : M2 F3) :
    ∃ (i : NormRep) (c : F3), c ≠ 0 ∧
      ∀ r, (vecOfMat X r : F3) = c * (normOfV i r : F3) := by
  refine ⟨normRepOfMat X, normScalarOfMat X, normScalarOfMat_ne_zero X, ?_⟩
  by_cases h0 : coord4 X 0 = 0
  · by_cases h1 : coord4 X 1 = 0
    · by_cases h2 : coord4 X 2 = 0
      · by_cases h3 : coord4 X 3 = 0
        · intro r
          fin_cases r <;>
            simp only [Fin.reduceFinMk, normRepOfMat, normOfV, normScalarOfMat, vecOfMat,
              h0, h1, h2, h3, if_true, ZMod.natCast_zmod_val, Nat.cast_zero,
              Nat.cast_one, mul_zero, mul_one]
        · have hs := zmod3_mul_self_eq_one_of_ne_zero (coord4 X 3) h3
          intro r
          fin_cases r <;>
            simp only [Fin.reduceFinMk, normRepOfMat, normOfV, normScalarOfMat, vecOfMat,
              h0, h1, h2, h3, if_true, if_false, ZMod.natCast_zmod_val,
              Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, ← mul_assoc, hs, one_mul]
      · have hs := zmod3_mul_self_eq_one_of_ne_zero (coord4 X 2) h2
        intro r
        fin_cases r <;>
          simp only [Fin.reduceFinMk, normRepOfMat, normOfV, normScalarOfMat, vecOfMat,
            h0, h1, h2, if_true, if_false, ZMod.natCast_zmod_val,
            Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, ← mul_assoc, hs, one_mul]
    · have hs := zmod3_mul_self_eq_one_of_ne_zero (coord4 X 1) h1
      intro r
      fin_cases r <;>
        simp only [Fin.reduceFinMk, normRepOfMat, normOfV, normScalarOfMat, vecOfMat,
          h0, h1, if_true, if_false, ZMod.natCast_zmod_val,
          Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, ← mul_assoc, hs, one_mul]
  · have hs := zmod3_mul_self_eq_one_of_ne_zero (coord4 X 0) h0
    intro r
    fin_cases r <;>
      simp only [Fin.reduceFinMk, normRepOfMat, normOfV, normScalarOfMat, vecOfMat,
        h0, if_false, ZMod.natCast_zmod_val, Nat.cast_one, mul_one, ← mul_assoc, hs, one_mul]

/-- Conjunction of a predicate over the three values of `Fin 3`. -/
def all3 (p : Fin 3 → Bool) : Bool := p 0 && p 1 && p 2

/-- Soundness of `all3`. -/
lemma all3_spec {p : Fin 3 → Bool} (h : all3 p = true) (r : Fin 3) : p r = true := by
  have h01 := (Bool.and_eq_true _ _).mp h
  have h00 := (Bool.and_eq_true _ _).mp h01.1
  fin_cases r
  · exact h00.1
  · exact h00.2
  · exact h01.2

/-- Exhaustive conjunction over all 41 normalized matrices. -/
def allNorm (p : NormRep → Bool) : Bool :=
  p .zero &&
    (all3 fun a => all3 fun b => all3 fun c => p (.slot0 a b c)) &&
    (all3 fun a => all3 fun b => p (.slot1 a b)) &&
    (all3 fun a => p (.slot2 a)) && p .slot3

/-- Soundness of `allNorm`. -/
lemma allNorm_spec {p : NormRep → Bool} (h : allNorm p = true) (r : NormRep) : p r = true := by
  simp only [allNorm, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hz, h0⟩, h1⟩, h2⟩, h3⟩
  cases r with
  | zero => exact hz
  | slot0 a b c => exact all3_spec (all3_spec (all3_spec h0 a) b) c
  | slot1 a b => exact all3_spec (all3_spec h1 a) b
  | slot2 a => exact all3_spec h2 a
  | slot3 => exact h3

/-- The displayed scalar relation is matrix scalar multiplication after
 decoding. -/
lemma matOfVec_eq_smul_norm {v : Vec3} {i : NormRep} {c : F3}
    (h : ∀ r, (v r : F3) = c * (normOfV i r : F3)) :
    matOfVec v = c • matOfVec (normOfV i) := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simp only [matOfVec, Matrix.smul_apply, smul_eq_mul] <;> exact h _

/-- Row-factor vanishing at one normalized triple. -/
lemma zero_of_rowFactor {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (ts : Terms) (a b c : Vec3)
    (d : M2 F3) (u : Vec3)
    (hf : eval4 α (Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c) d) = 0)
    (hfactor : ∀ r, rowComb u (sliceVec ac a b c) r = ellTerms ts a b c r) :
    formOfTerms ts (Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c) d) = 0 := by
  let v : Fin 4 → F3 := fun s => coord4 d s
  have hd : d = ∑ s : Fin 4, v s • basisMat4 (R := F3) s := basis4_decomp d
  rw [hd, eval4_slot3_sum α (matOfVec a) (matOfVec b) (matOfVec c) v] at hf
  have hMv : ∀ r : Fin 4, ∑ s : Fin 4, M4 α (matOfVec a) (matOfVec b) (matOfVec c) r s * v s = 0 := by
    intro r
    have hr := congrArg (fun X : M2 F3 => coord4 X r) hf
    change (∑ s : Fin 4, v s * coord4 (eval4 α (Zpd.M2Deg4.tr4 (matOfVec a)
      (matOfVec b) (matOfVec c) (basisMat4 s))) r) = 0 at hr
    change (∑ s : Fin 4, coord4 (eval4 α (Zpd.M2Deg4.tr4 (matOfVec a)
      (matOfVec b) (matOfVec c) (basisMat4 s))) r * v s) = 0
    rw [← hr]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hfactor' : ∀ r : Fin 4,
      ellVec (formOfTerms ts) (matOfVec a) (matOfVec b) (matOfVec c) r = ∑ s : Fin 4, (u s : F3) * M4 α (matOfVec a) (matOfVec b) (matOfVec c) s r := by
    intro r
    have h := congrArg (fun n : Nat => (n : F3)) (hfactor r)
    rw [cast_rowComb, cast_ellTerms] at h
    simp only [cast_sliceVec ac hac] at h
    exact h.symm
  rw [phi_slot3_decomp (formOfTerms ts) (matOfVec a) (matOfVec b) (matOfVec c) d]
  calc
    (∑ s : Fin 4, coord4 d s * formOfTerms ts
        (Zpd.M2Deg4.tr4 (matOfVec a) (matOfVec b) (matOfVec c) (basisMat4 s))) =
        ∑ r : Fin 4, v r * ellVec (formOfTerms ts) (matOfVec a) (matOfVec b) (matOfVec c) r := by
      apply Finset.sum_congr rfl
      intro r _
      rfl
    _ = ∑ r : Fin 4, v r * ∑ s : Fin 4, (u s : F3) * M4 α (matOfVec a) (matOfVec b) (matOfVec c) s r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hfactor' r]
    _ = ∑ s : Fin 4, (u s : F3) * ∑ r : Fin 4, M4 α (matOfVec a) (matOfVec b) (matOfVec c) s r * v r := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [hMv s, mul_zero]

/-- A sparse form is zero-preserving when every normalized triple has a checked
row factor. -/
lemma zeroPreserving_of_norm_rowFactors {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (ts : Terms)
    (hfactor : ∀ (i j k : NormRep) (r : Fin 4),
      rowComb (solve4 (sliceVec ac (normOfV i) (normOfV j) (normOfV k))
        (ellTerms ts (normOfV i) (normOfV j) (normOfV k)))
        (sliceVec ac (normOfV i) (normOfV j) (normOfV k)) r =
        ellTerms ts (normOfV i) (normOfV j) (normOfV k) r)
    (x : Fin 4 → M2 F3) (hx : eval4 α x = 0) : formOfTerms ts x = 0 := by
  obtain ⟨ia, ca, hca, ha⟩ := normRepOfMat_spec (x 0)
  obtain ⟨ib, cb, hcb, hb⟩ := normRepOfMat_spec (x 1)
  obtain ⟨ic, cc, hcc, hc⟩ := normRepOfMat_spec (x 2)
  have ha' : x 0 = ca • matOfVec (normOfV ia) := by
    rw [← matOfVec_vecOfMat (x 0)]
    exact matOfVec_eq_smul_norm ha
  have hb' : x 1 = cb • matOfVec (normOfV ib) := by
    rw [← matOfVec_vecOfMat (x 1)]
    exact matOfVec_eq_smul_norm hb
  have hc' : x 2 = cc • matOfVec (normOfV ic) := by
    rw [← matOfVec_vecOfMat (x 2)]
    exact matOfVec_eq_smul_norm hc
  let cs : Fin 4 → F3 := ![ca, cb, cc, 1]
  let y : Fin 4 → M2 F3 := Zpd.M2Deg4.tr4 (matOfVec (normOfV ia))
    (matOfVec (normOfV ib)) (matOfVec (normOfV ic)) (x 3)
  have hxy : (fun i => cs i • y i) = x := by
    funext i
    fin_cases i
    · exact ha'.symm
    · exact hb'.symm
    · exact hc'.symm
    · exact one_smul _ _
  have hscale : (ca * cb * cc) ≠ 0 := mul_ne_zero (mul_ne_zero hca hcb) hcc
  have hy : eval4 α y = 0 := by
    have hs := Zpd.FZPDM2.toML4 (F := F3) α |>.map_smul_univ cs y
    have hx' : Zpd.M2Deg4.evalP4 α x = 0 := hx
    rw [Zpd.FZPDM2.toML4_apply, Zpd.FZPDM2.toML4_apply, hxy, hx'] at hs
    simp only [RingHom.id_apply] at hs
    have hs0 : (∏ i, cs i) • Zpd.M2Deg4.evalP4 α y = 0 := hs.symm
    have hprod : (∏ i, cs i) = ca * cb * cc := by
      rw [Fin.prod_univ_four]
      change ca * cb * cc * 1 = ca * cb * cc
      exact mul_one _
    rw [hprod] at hs0
    exact (smul_eq_zero.mp hs0).resolve_left hscale
  have hy0 : formOfTerms ts y = 0 := by
    exact zero_of_rowFactor ac hac ts (normOfV ia) (normOfV ib) (normOfV ic) (x 3)
      (solve4 (sliceVec ac (normOfV ia) (normOfV ib) (normOfV ic))
        (ellTerms ts (normOfV ia) (normOfV ib) (normOfV ic))) hy
      (hfactor ia ib ic)
  have hsφ := (formOfTerms ts).map_smul_univ cs y
  rw [hxy, hy0, smul_zero] at hsφ
  exact hsφ

/-- A Boolean checker for all normalized row factors. -/
def normFactorCheck (α : Fin 24 → Nat) (ts : Terms) : Bool :=
  allNorm fun i => allNorm fun j => allNorm fun k =>
    let M := sliceVec α (normOfV i) (normOfV j) (normOfV k)
    let rhs := ellTerms ts (normOfV i) (normOfV j) (normOfV k)
    let u := solve4 M rhs
    allFin 4 fun r => decide (rowComb u M r = rhs r)

/-- Soundness of the Boolean normalized-factor checker. -/
lemma normFactorCheck_spec {α : Fin 24 → Nat} {ts : Terms}
    (h : normFactorCheck α ts = true) (i j k : NormRep) (r : Fin 4) :
    rowComb (solve4 (sliceVec α (normOfV i) (normOfV j) (normOfV k))
      (ellTerms ts (normOfV i) (normOfV j) (normOfV k)))
      (sliceVec α (normOfV i) (normOfV j) (normOfV k)) r =
      ellTerms ts (normOfV i) (normOfV j) (normOfV k) r := by
  exact of_decide_eq_true (allFin_spec (allNorm_spec (allNorm_spec (allNorm_spec h i) j) k) r)

end Zpd.FzpdM2.ExamplesF3
