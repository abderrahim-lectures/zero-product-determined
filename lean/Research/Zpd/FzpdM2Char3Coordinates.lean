import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2SwarmSymmetry
import Research.Zpd.FzpdM2SwarmBridge

/-!
# Characteristic-three certificate layer for `prop:char3-all`

This file formalizes the finite certificate used in the paper's proof of
`prop:char3-all`: the space `V_3` of ternary functionals vanishing on the
universal-zero triples over `F_3` has dimension `22`, contains the word space
`W` of dimension `20`, and the quotient `V_3 / W` is two-dimensional.  The
conjugation action of the unipotent matrix `g_t = [[1,t],[0,1]]` has a `2 × 2`
minor `(t^3 - t)^2` on this quotient.  Consequently, for every
characteristic-three field and every `t ∉ {0,1,-1}`, a functional in `V_3`
whose `g_t`-conjugate also lies in `V_3` must lie in `W`.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2

variable {F : Type*} [Field F]

/-! ## Natural-number encodings of `2 × 2` matrices modulo 3 -/

/-- Row-major index `(0,0),(0,1),(1,0),(1,1)` of a `2 × 2` matrix entry. -/
def idx4 : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![2, 3]]

/-- The row-major index of entry `(0,0)` is `0`. -/
lemma idx4_00 : idx4 0 0 = (0 : Fin 4) := rfl
/-- The row-major index of entry `(0,1)` is `1`. -/
lemma idx4_01 : idx4 0 1 = (1 : Fin 4) := rfl
/-- The row-major index of entry `(1,0)` is `2`. -/
lemma idx4_10 : idx4 1 0 = (2 : Fin 4) := rfl
/-- The row-major index of entry `(1,1)` is `3`. -/
lemma idx4_11 : idx4 1 1 = (3 : Fin 4) := rfl

/-- Matrix over `F` associated with a tuple of four natural numbers (row-major). -/
def matOfVec (v : Fin 4 → ℕ) : M2 F :=
  fun i j => ((v (idx4 i j) : ℕ) : F)

/-- Matrix product in the `Fin 4 → ℕ` encoding, with all entries reduced mod 3. -/
def mulVec (a b : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![ (a 0 * b 0 + a 1 * b 2) % 3,
     (a 0 * b 1 + a 1 * b 3) % 3,
     (a 2 * b 0 + a 3 * b 2) % 3,
     (a 2 * b 1 + a 3 * b 3) % 3 ]

/-- The `0`-th coordinate of `mulVec` is the `(0,0)` entry of the product. -/
lemma mulVec_zero (a b : Fin 4 → ℕ) :
    mulVec a b 0 = (a 0 * b 0 + a 1 * b 2) % 3 := rfl
/-- The `1`-st coordinate of `mulVec` is the `(0,1)` entry of the product. -/
lemma mulVec_one (a b : Fin 4 → ℕ) :
    mulVec a b 1 = (a 0 * b 1 + a 1 * b 3) % 3 := rfl
/-- The `2`-nd coordinate of `mulVec` is the `(1,0)` entry of the product. -/
lemma mulVec_two (a b : Fin 4 → ℕ) :
    mulVec a b 2 = (a 2 * b 0 + a 3 * b 2) % 3 := rfl
/-- The `3`-rd coordinate of `mulVec` is the `(1,1)` entry of the product. -/
lemma mulVec_three (a b : Fin 4 → ℕ) :
    mulVec a b 3 = (a 2 * b 1 + a 3 * b 3) % 3 := rfl

/-- In characteristic three, `n % 3` casts to the same field element as `n`. -/
lemma natCast_mod_three [CharP F 3] (n : ℕ) :
    ((n % 3 : ℕ) : F) = (n : F) := by
  have h3 : (3 : F) = 0 := by
    have h := CharP.cast_eq_zero F 3
    simpa only [Nat.cast_ofNat] using h
  have hdiv : n % 3 + 3 * (n / 3) = n := Nat.mod_add_div n 3
  have hcast : ((n % 3 + 3 * (n / 3) : ℕ) : F) = (n : F) := by
    rw [hdiv]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3, zero_mul, add_zero] at hcast
  exact hcast

/-- The `ℕ`-encoded product `mulVec` agrees with matrix multiplication over any
characteristic-three field. -/
lemma matOfVec_mulVec [CharP F 3] (a b : Fin 4 → ℕ) :
    matOfVec (F := F) (mulVec a b) = matOfVec a * matOfVec b := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [matOfVec, idx4_00, idx4_01, idx4_10, idx4_11, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      mulVec_zero, mulVec_one, natCast_mod_three, Nat.cast_add, Nat.cast_mul]
  · simp only [matOfVec, idx4_01, idx4_00, idx4_11, idx4_10, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      mulVec_zero, mulVec_one, natCast_mod_three, Nat.cast_add, Nat.cast_mul]
  · simp only [matOfVec, idx4_10, idx4_00, idx4_11, idx4_01, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      mulVec_two, mulVec_three, natCast_mod_three, Nat.cast_add, Nat.cast_mul]
  · simp only [matOfVec, idx4_11, idx4_01, idx4_10, idx4_00, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      mulVec_two, mulVec_three, natCast_mod_three, Nat.cast_add, Nat.cast_mul]

/-- Row index of the `k`-th matrix entry in row-major order. -/
def eRow : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Column index of the `k`-th matrix entry in row-major order. -/
def eCol : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- `idx4` inverts the row and column maps `eRow` and `eCol`. -/
lemma idx4_eRow_eCol (k : Fin 4) : idx4 (eRow k) (eCol k) = k := by
  fin_cases k <;> rfl

/-- Entry `k` (row-major) of a matrix as a natural number cast to `F`. -/
lemma matOfVec_entry (v : Fin 4 → ℕ) (k : Fin 4) :
    matOfVec (F := F) v (eRow k) (eCol k) = ((v k : ℕ) : F) := by
  simp only [matOfVec, idx4_eRow_eCol]

/-- Coordinate linear functional extracting entry `k`. -/
noncomputable def coeffLM (k : Fin 4) : M2 F →ₗ[F] F where
  toFun X := X (eRow k) (eCol k)
  map_add' X Y := rfl
  map_smul' c X := rfl

@[simp] lemma coeffLM_apply (k : Fin 4) (X : M2 F) :
    coeffLM k X = X (eRow k) (eCol k) := rfl

/-- The triple of coordinate linear maps associated with `p`. -/
noncomputable def coordLMvec (p : Fin 4 × Fin 4 × Fin 4) :
    Fin 3 → (M2 F →ₗ[F] F) :=
  ![coeffLM p.1, coeffLM p.2.1, coeffLM p.2.2]

/-- The `0`-th coordinate map of `coordLMvec p` extracts the first matrix entry. -/
lemma coordLMvec_zero (p : Fin 4 × Fin 4 × Fin 4) :
    coordLMvec (F := F) p 0 = coeffLM p.1 := rfl
/-- The `1`-st coordinate map of `coordLMvec p` extracts the second matrix entry. -/
lemma coordLMvec_one (p : Fin 4 × Fin 4 × Fin 4) :
    coordLMvec (F := F) p 1 = coeffLM p.2.1 := rfl
/-- The `2`-nd coordinate map of `coordLMvec p` extracts the third matrix entry. -/
lemma coordLMvec_two (p : Fin 4 × Fin 4 × Fin 4) :
    coordLMvec (F := F) p 2 = coeffLM p.2.2 := rfl

/-- The coordinate trilinear functional on `M₂(F)³` indexed by a triple
`(i,j,k) : Fin 4 × Fin 4 × Fin 4`. -/
noncomputable def coordMul (p : Fin 4 × Fin 4 × Fin 4) : WGen F 3 :=
  (MultilinearMap.mkPiAlgebraFin F 3 F).compLinearMap (coordLMvec p)

@[simp] lemma coordMul_apply (p : Fin 4 × Fin 4 × Fin 4) (x : Fin 3 → M2 F) :
    coordMul p x =
      coeffLM p.1 (x 0) * coeffLM p.2.1 (x 1) * coeffLM p.2.2 (x 2) := by
  rw [coordMul, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  rw [Zpd.FZPDM2.M7.list_prod_ofFn_fin3]
  simp only [coordLMvec_zero, coordLMvec_one, coordLMvec_two]

/-- The unit coordinate vector at `k : Fin 4`. -/
def unitVec (k : Fin 4) : Fin 4 → ℕ := fun j => if j = k then 1 else 0

/-- Basis triple of matrix units indexed by `p = (i,j,k)`. -/
noncomputable def basisTrip (p : Fin 4 × Fin 4 × Fin 4) : Fin 3 → M2 F :=
  ![matOfVec (unitVec p.1), matOfVec (unitVec p.2.1), matOfVec (unitVec p.2.2)]

/-- The `0`-th component of `basisTrip p` is the matrix unit selected by `p.1`. -/
lemma basisTrip_zero (p : Fin 4 × Fin 4 × Fin 4) :
    basisTrip (F := F) p 0 = matOfVec (unitVec p.1) := rfl
/-- The `1`-st component of `basisTrip p` is the matrix unit selected by `p.2.1`. -/
lemma basisTrip_one (p : Fin 4 × Fin 4 × Fin 4) :
    basisTrip (F := F) p 1 = matOfVec (unitVec p.2.1) := rfl
/-- The `2`-nd component of `basisTrip p` is the matrix unit selected by `p.2.2`. -/
lemma basisTrip_two (p : Fin 4 × Fin 4 × Fin 4) :
    basisTrip (F := F) p 2 = matOfVec (unitVec p.2.2) := rfl

/-- `coordMul p` evaluates to `1` on `basisTrip q` exactly when `p = q`. -/
lemma coordMul_basisTrip (p q : Fin 4 × Fin 4 × Fin 4) :
    coordMul (F := F) p (basisTrip q) = if p = q then 1 else 0 := by
  simp only [coordMul_apply, basisTrip_zero, basisTrip_one, basisTrip_two,
    coeffLM_apply, matOfVec_entry, unitVec]
  by_cases hp : p = q
  · subst hp
    simp only [ite_true, Nat.cast_one, mul_one]
  · by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := fun h3 => hp (Prod.ext h1 (Prod.ext h2 h3))
        simp only [hp, ite_false, h1, h2, h3, ite_true, Nat.cast_zero,
          zero_mul, mul_zero]
      · simp only [hp, ite_false, h1, h2, ite_true, ite_false, Nat.cast_zero,
          zero_mul, mul_zero]
    · simp only [hp, ite_false, h1, ite_false, Nat.cast_zero, zero_mul, mul_zero]

/-! ## Universal-zero triples and evaluation vectors -/

/-- The six word patterns in the order of `Zpd.w`. -/
def wpat : Fin 6 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 2

/-- The word pattern `wpat j` agrees with `Zpd.w j`. -/
lemma wpat_spec (j : Fin 6) (k : Fin 3) : wpat j k = Zpd.w j k := by
  fin_cases j <;> fin_cases k <;> rfl

/-- Product of the three matrices selected by a word pattern, in `ℕ`-encoding. -/
def wordVec (σ : Fin 3 → Fin 3) (z : Fin 3 → Fin 4 → ℕ) : Fin 4 → ℕ :=
  mulVec (mulVec (z (σ 0)) (z (σ 1))) (z (σ 2))

/-- A triple of `ℕ`-encoded matrices as a triple of matrices over `F`. -/
noncomputable def tripleF (z : Fin 3 → Fin 4 → ℕ) : Fin 3 → M2 F :=
  ![matOfVec (z 0), matOfVec (z 1), matOfVec (z 2)]

/-- The `0`-th component of `tripleF z` is `matOfVec (z 0)`. -/
lemma tripleF_zero (z : Fin 3 → Fin 4 → ℕ) :
    tripleF (F := F) z 0 = matOfVec (z 0) := rfl
/-- The `1`-st component of `tripleF z` is `matOfVec (z 1)`. -/
lemma tripleF_one (z : Fin 3 → Fin 4 → ℕ) :
    tripleF (F := F) z 1 = matOfVec (z 1) := rfl
/-- The `2`-nd component of `tripleF z` is `matOfVec (z 2)`. -/
lemma tripleF_two (z : Fin 3 → Fin 4 → ℕ) :
    tripleF (F := F) z 2 = matOfVec (z 2) := rfl

/-- The `k`-th component of `tripleF z` is `matOfVec (z k)`. -/
lemma tripleF_apply (z : Fin 3 → Fin 4 → ℕ) (k : Fin 3) :
    tripleF (F := F) z k = matOfVec (z k) := by
  fin_cases k <;> rfl

/-- The word map on a coded triple is the coded matrix product of the permuted entries. -/
lemma wordMap_tripleF [CharP F 3] (σ : Equiv.Perm (Fin 3))
    (z : Fin 3 → Fin 4 → ℕ) :
    wordMap (F := F) σ (tripleF z) = matOfVec (wordVec (fun i => σ i) z) := by
  rw [wordMap_apply, Zpd.FZPDM2.M7.list_prod_ofFn_fin3]
  have hvec : wordVec (fun i => σ i) z =
      mulVec (mulVec (z (σ 0)) (z (σ 1))) (z (σ 2)) := rfl
  rw [hvec, matOfVec_mulVec, matOfVec_mulVec]
  simp only [tripleF_apply]

/-- First matrix entries of the 42 universal-zero certificate triples. -/
def z0 : Fin 42 → Fin 4 → ℕ :=
  ![
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 1, 1],
    ![0, 0, 1, 1],
    ![0, 0, 1, 1],
    ![0, 1, 0, 1],
    ![0, 1, 0, 1],
    ![0, 1, 0, 1],
    ![1, 0, 0, 1],
    ![1, 0, 0, 1],
    ![1, 0, 0, 1],
    ![1, 0, 0, 1],
    ![1, 0, 1, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 1],
    ![0, 0, 1, 2],
    ![0, 1, 0, 1],
    ![0, 1, 0, 2],
    ![0, 1, 1, 0],
    ![0, 1, 1, 0],
    ![1, 0, 0, 1],
    ![1, 1, 1, 1],
    ![1, 1, 2, 2],
    ![1, 2, 1, 2]
  ]
/-- Second matrix entries of the 42 universal-zero certificate triples. -/
def z1 : Fin 42 → Fin 4 → ℕ :=
  ![
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 1, 1],
    ![1, 0, 0, 1],
    ![1, 0, 2, 0],
    ![0, 1, 0, 1],
    ![1, 0, 0, 1],
    ![1, 2, 0, 0],
    ![0, 0, 1, 1],
    ![0, 1, 0, 1],
    ![1, 0, 1, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 2],
    ![0, 1, 0, 2],
    ![1, 1, 2, 2],
    ![1, 2, 1, 2],
    ![1, 2, 1, 2],
    ![1, 1, 2, 2],
    ![1, 1, 1, 1],
    ![1, 2, 2, 1],
    ![1, 1, 1, 1],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1],
    ![0, 0, 1, 2]
  ]
/-- Third matrix entries of the 42 universal-zero certificate triples. -/
def z2 : Fin 42 → Fin 4 → ℕ :=
  ![
    ![1, 0, 0, 0],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![1, 0, 2, 0],
    ![1, 0, 2, 0],
    ![0, 0, 1, 1],
    ![1, 2, 0, 0],
    ![1, 2, 0, 0],
    ![0, 1, 0, 1],
    ![1, 0, 2, 0],
    ![1, 2, 0, 0],
    ![0, 0, 1, 2],
    ![0, 1, 0, 2],
    ![0, 0, 1, 2],
    ![0, 1, 0, 2],
    ![1, 1, 2, 2],
    ![1, 2, 1, 2],
    ![1, 2, 1, 2],
    ![1, 1, 2, 2],
    ![1, 2, 2, 1],
    ![1, 1, 1, 1],
    ![1, 2, 2, 1],
    ![1, 2, 2, 1],
    ![1, 1, 2, 2],
    ![1, 2, 1, 2]
  ]

/-! ## Boolean enumeration checks -/

/-- Boolean conjunction of a predicate over `Fin n` (computable by recursion). -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p (Fin.last n)

/-- A Boolean conjunction being true yields both conjuncts. -/
lemma bool_and_true : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, true, h => by cases h
  | true, false, h => by cases h
  | false, false, h => by cases h

/-- If `allFin n p = true`, then `p i = true` for every `i`. -/
lemma allFin_spec : ∀ {n : Nat} {p : Fin n → Bool},
    allFin n p = true → ∀ i : Fin n, p i = true := by
  intro n
  induction n with
  | zero => intro p h i; exact Fin.elim0 i
  | succ n ih =>
      intro p h i
      rw [allFin] at h
      have hand := bool_and_true h
      have h1 : allFin n (fun j => p j.castSucc) = true := hand.1
      have h2 : p (Fin.last n) = true := hand.2
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro j; exact ih h1 j

/-- Boolean check that a four-entry vector is zero. -/
def isZeroVec (v : Fin 4 → ℕ) : Bool :=
  allFin 4 fun k => (v k == 0)

/-- A true zero-vector check forces every coordinate to be zero. -/
lemma isZeroVec_true {v : Fin 4 → ℕ} (h : isZeroVec v = true) :
    ∀ k : Fin 4, v k = 0 := by
  intro k
  have hk := allFin_spec h k
  exact beq_iff_eq.mp hk

/-- An encoded zero vector yields the zero matrix. -/
lemma matOfVec_eq_zero_of_forall {v : Fin 4 → ℕ}
    (h : ∀ k : Fin 4, v k = 0) : matOfVec (F := F) v = 0 := by
  ext i j
  simp only [matOfVec, h (idx4 i j), Nat.cast_zero, Matrix.zero_apply]

/-- The triple `i` of the 42-element certificate, as `Fin 3 → Fin 4 → ℕ`. -/
def zTriple (i : Fin 42) : Fin 3 → Fin 4 → ℕ :=
  ![z0 i, z1 i, z2 i]

/-- The `0`-th component of `zTriple i` is `z0 i`. -/
lemma zTriple_zero (i : Fin 42) : zTriple i 0 = z0 i := rfl
/-- The `1`-st component of `zTriple i` is `z1 i`. -/
lemma zTriple_one (i : Fin 42) : zTriple i 1 = z1 i := rfl
/-- The `2`-nd component of `zTriple i` is `z2 i`. -/
lemma zTriple_two (i : Fin 42) : zTriple i 2 = z2 i := rfl

/-- The `k`-th component of `zTriple i` selects the matching `z0`, `z1` or `z2` row. -/
lemma zTriple_apply (i : Fin 42) (k : Fin 3) :
    zTriple i k = ![z0 i, z1 i, z2 i] k := rfl

/-- Boolean check that all six words vanish on a `ℕ`-encoded triple. -/
def tripleIsUZ (i : Fin 42) : Bool :=
  allFin 6 fun j => isZeroVec (wordVec (wpat j) (zTriple i))

/-- The single Boolean check that all 42 certificate triples are universal
zeros (all six word products vanish mod 3). -/
def uzCheck42 : Bool :=
  allFin 42 fun i => tripleIsUZ i

/-- The kernel evaluation certifies that all 42 triples are universal zeros. -/
lemma uzCheck42_true : uzCheck42 = true := by rfl

/-- Every word product of a certificate triple vanishes modulo 3 in every coordinate. -/
lemma zTriple_wordVec_zero (i : Fin 42) (j : Fin 6) (k : Fin 4) :
    wordVec (wpat j) (zTriple i) k = 0 :=
  isZeroVec_true (allFin_spec (allFin_spec uzCheck42_true i) j) k

/-- The paper word evaluation agrees with the word-map definition. -/
lemma wordEval_eq_wordMap (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    Zpd.wordEval F σ x = wordMap (F := F) σ x := by
  rw [wordMap_apply, Zpd.FZPDM2.M7.list_prod_ofFn_fin3]
  rfl

/-- Every word product of a certificate triple is the zero matrix in characteristic three. -/
lemma wordMap_zTriple_zero [CharP F 3] (i : Fin 42) (j : Fin 6) :
    wordMap (F := F) (Zpd.w j) (tripleF (zTriple i)) = 0 := by
  have hσ : (fun k => Zpd.w j k) = wpat j := by
    funext k
    exact (wpat_spec j k).symm
  rw [wordMap_tripleF, hσ, matOfVec_eq_zero_of_forall]
  exact zTriple_wordVec_zero i j

/-- Every certificate triple is a universal zero in every characteristic-three
field. -/
lemma zTriple_universalZero [CharP F 3] (i : Fin 42) :
    UniversalZero3 (F := F) (tripleF (zTriple i)) := by
  intro j
  rw [wordEval_eq_wordMap]
  exact wordMap_zTriple_zero i j

/-- Consequently every nonzero ternary form vanishes on all 42 certificate
triples. -/
lemma eval3_zTriple_zero [CharP F 3] (α : P3c F) (i : Fin 42) :
    eval3 α (tripleF (zTriple i)) = 0 := by
  rw [eval3_eq_sum]
  have hzero : ∀ j : Fin 6, Zpd.wordEval F (Zpd.w j) (tripleF (zTriple i)) = 0 :=
    fun j => zTriple_universalZero i j
  simp only [hzero, smul_zero, Finset.sum_const_zero]

