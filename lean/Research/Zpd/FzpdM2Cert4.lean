import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2
import Research.Zpd.FzpdM2Cert

/-!
# Degree-four Boolean certificates for `zpd-fzpd-m2.tex`

This module provides the degree-four analogue of `FzpdM2Cert`:
* Boolean evaluation of a quartic form with `0/1` coefficients on `0/1`
  matrix quadruples, and its agreement with `M2Deg4.evalP4`;
* Boolean `allFin` enumeration predicates and their specification;
* basis coordinates `(h,x,y,i)` on `M₂(F)` in characteristic two, where
  `h = tr`, `x = X₀₁`, `y = X₁₀`, `i = X₁₁`;
* coordinate functionals in `WGen F 4` and their pairing with evaluation
  functionals at `0/1` quadruples;
* a triangular certificate lemma proving linear independence of evaluation
  functionals at certified zeros.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace Zpd.FZPDM2.Bits4

open Zpd Zpd.FzpdM2 Zpd.FZPDM2.PaperBits

variable {F : Type*} [Field F]

/-! ## Boolean enumeration helpers -/

/-- Conjunction of a predicate over `Fin n`, defined recursively on `n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p (Fin.last n)

/-- If `allFin n p = true`, then `p i = true` for every `i`. -/
lemma allFin_spec : ∀ {n : Nat} {p : Fin n → Bool},
    allFin n p = true → ∀ i : Fin n, p i = true := by
  intro n
  induction n with
  | zero => intro p h i; exact Fin.elim0 i
  | succ n ih =>
      intro p h i
      rw [allFin] at h
      have hand : allFin n (fun j => p j.castSucc) = true ∧ p (Fin.last n) = true := by
        cases h1 : allFin n (fun j => p j.castSucc) <;>
          cases h2 : p (Fin.last n) <;> simp_all
      refine Fin.lastCases ?_ ?_ i
      · exact hand.2
      · intro j; exact ih hand.1 j

/-- Conjunction over the two Boolean values. -/
def all2 (p : Bool → Bool) : Bool := p false && p true

lemma all2_spec {p : Bool → Bool} (h : all2 p = true) : ∀ b : Bool, p b = true := by
  intro b
  cases b
  · have h1 : p false = true := by
      cases hp : p false <;> cases hq : p true <;> simp_all [all2]
    exact h1
  · have h2 : p true = true := by
      cases hp : p false <;> cases hq : p true <;> simp_all [all2]
    exact h2

/-- `n`-fold Boolean universal quantification over `Fin n → Bool`. -/
def allBits : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, p => p (fun i => Fin.elim0 i)
  | n + 1, p =>
      all2 fun b => allBits n fun g =>
        p (fun i => Fin.lastCases b g i)

/-- Specification of `allBits`: a true check is true on every assignment. -/
lemma allBits_spec : ∀ {n : Nat} {p : (Fin n → Bool) → Bool},
    allBits n p = true → ∀ f : Fin n → Bool, p f = true := by
  intro n
  induction n with
  | zero =>
      intro p h f
      have hf : f = (fun i : Fin 0 => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [hf]
      exact h
  | succ n ih =>
      intro p h f
      rw [allBits] at h
      have h2 := all2_spec (p := fun b => allBits n fun g =>
        p (fun i => Fin.lastCases b g i)) h (f (Fin.last n))
      have hg := ih h2 (f ∘ Fin.castSucc)
      have hf : (fun i : Fin (n+1) =>
          Fin.lastCases (f (Fin.last n)) (f ∘ Fin.castSucc) i) = f := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.lastCases_last]
        · intro j; rw [Fin.lastCases_castSucc]; rfl
      rw [hf] at hg
      exact hg

/-! ## Boolean evaluation in degree four -/

/-- A `2 × 2` Boolean matrix coded by the low four bits of `n` in row-major
order `(0,0),(0,1),(1,0),(1,1)`. -/
def matOfCode (n : Nat) : BitMat :=
  fun i j => bitAt n (2 * i.val + j.val)

/-- The four-slot tuple of Boolean matrices coded by four 4-bit natural
numbers. -/
def Z4 (z0 z1 z2 z3 : Nat) : Fin 4 → BitMat :=
  fun k => matOfCode (match k with
    | ⟨0, _⟩ => z0
    | ⟨1, _⟩ => z1
    | ⟨2, _⟩ => z2
    | _ => z3)

/-- Word `j` of the lexicographic enumeration `w4`, evaluated on Boolean
matrices. -/
def wordBits4 (j : Fin 24) (x : Fin 4 → BitMat) : BitMat :=
  mulBits (mulBits (mulBits (x (Zpd.M2Deg4.w4 j 0)) (x (Zpd.M2Deg4.w4 j 1)))
    (x (Zpd.M2Deg4.w4 j 2))) (x (Zpd.M2Deg4.w4 j 3))

/-- Boolean evaluation of a quartic form with coefficient bits `c` on a tuple
of Boolean matrices. -/
def evalBit4 (c : Fin 24 → Bool) (x : Fin 4 → BitMat) : BitMat :=
  fun i j => xorFin 24 (fun k => c k && wordBits4 k x i j)

/-- Coefficient vector over `F` with `0/1` entries from Boolean bits. -/
noncomputable def coeffOfBits4 (c : Fin 24 → Bool) : Zpd.M2Deg4.P4 F :=
  fun k => bitF (F := F) (c k)

lemma matBits_wordBits4 [CharP F 2] (j : Fin 24) (x : Fin 4 → BitMat) :
    matBits (F := F) (wordBits4 j x) =
      Zpd.M2Deg4.word4 j (fun s => matBits (F := F) (x s)) := by
  simp only [wordBits4, Zpd.M2Deg4.word4, matBits_mul]

/-- `evalP4` of a `0/1` coefficient form agrees with Boolean evaluation. -/
lemma evalP4_coeffOfBits4 [CharP F 2] (c : Fin 24 → Bool)
    (x : Fin 4 → BitMat) :
    Zpd.M2Deg4.evalP4 (coeffOfBits4 (F := F) c)
        (fun s => matBits (F := F) (x s)) =
      matBits (F := F) (evalBit4 c x) := by
  ext i j
  rw [Zpd.M2Deg4.evalP4, Matrix.sum_apply]
  have hterm : ∀ k : Fin 24,
      (coeffOfBits4 (F := F) c k •
          Zpd.M2Deg4.word4 k (fun s => matBits (F := F) (x s))) i j =
        bitF (F := F) (c k && wordBits4 k x i j) := by
    intro k
    rw [Matrix.smul_apply, smul_eq_mul, coeffOfBits4]
    have hw : (Zpd.M2Deg4.word4 k (fun s => matBits (F := F) (x s))) i j =
        bitF (F := F) (wordBits4 k x i j) := by
      have := congrFun (congrFun (matBits_wordBits4 (F := F) k x) i) j
      exact this.symm
    rw [hw, bitF_mul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [← bitF_xorFin]
  rfl

/-! ## Basis coordinates `(h,x,y,i)` and degree-four coordinate forms -/

/-- The linear functional `h(X) = tr(X)`. -/
noncomputable def hLM (F : Type*) [Field F] : M2 F →ₗ[F] F := traceLM F

/-- The linear functional `x(X) = X₀₁`. -/
noncomputable def xLM (F : Type*) [Field F] : M2 F →ₗ[F] F where
  toFun X := X 0 1
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- The linear functional `y(X) = X₁₀`. -/
noncomputable def yLM (F : Type*) [Field F] : M2 F →ₗ[F] F where
  toFun X := X 1 0
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- The linear functional `i(X) = X₁₁`. -/
noncomputable def iLM (F : Type*) [Field F] : M2 F →ₗ[F] F where
  toFun X := X 1 1
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- The four basis coordinate functionals `(h,x,y,i)` on `M₂(F)`. -/
noncomputable def basisLM (F : Type*) [Field F] :
    Fin 4 → (M2 F →ₗ[F] F) :=
  ![hLM F, xLM F, yLM F, iLM F]

/-- The `r`-th bit of a `(h,x,y,i)` coordinate of a coded `0/1` matrix. -/
def coordDigitBit (n : Nat) : Fin 4 → Bool
  | ⟨0, _⟩ => Bool.xor (bitAt n 0) (bitAt n 3)
  | ⟨1, _⟩ => bitAt n 1
  | ⟨2, _⟩ => bitAt n 2
  | _ => bitAt n 3

lemma basisLM_apply_matOfCode [CharP F 2] (r : Fin 4) (n : Nat) :
    basisLM F r (matBits (F := F) (matOfCode n)) =
      bitF (F := F) (coordDigitBit n r) := by
  fin_cases r
  · -- `h = trace = entry 00 + entry 11`
    change bitF (F := F) (bitAt n 0) + bitF (F := F) (bitAt n 3) =
      bitF (F := F) (Bool.xor (bitAt n 0) (bitAt n 3))
    rw [bitF_add]
  · -- `x = entry 01`
    rfl
  · -- `y = entry 10`
    rfl
  · -- `i = entry 11`
    rfl

/-- The `s`-th base-4 digit of a `Fin 256` coordinate index. -/
def slotDigit (q : Fin 256) (s : Fin 4) : Fin 4 :=
  ⟨(q.val / 4 ^ s.val) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The `q`-th coordinate 4-linear functional, in the `(h,x,y,i)` basis. -/
noncomputable def coordForm4 (q : Fin 256) : WGen F 4 :=
  (MultilinearMap.mkPiAlgebra F (Fin 4) F).compLinearMap
    (fun s : Fin 4 => basisLM F (slotDigit q s))

/-- The Boolean value of the `q`-th coordinate of a coded bit quadruple. -/
def coordBit4 (q : Fin 256) (x : Fin 4 → Nat) : Bool :=
  coordDigitBit (x 0) (slotDigit q 0) &&
  coordDigitBit (x 1) (slotDigit q 1) &&
  coordDigitBit (x 2) (slotDigit q 2) &&
  coordDigitBit (x 3) (slotDigit q 3)

lemma coordForm4_apply_matBits [CharP F 2] (q : Fin 256) (x : Fin 4 → Nat) :
    coordForm4 (F := F) q (fun s => matBits (F := F) (matOfCode (x s))) =
      bitF (F := F) (coordBit4 q x) := by
  rw [coordForm4, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  rw [basisLM_apply_matOfCode, basisLM_apply_matOfCode,
    basisLM_apply_matOfCode, basisLM_apply_matOfCode]
  simp only [bitF_mul, coordBit4]

/-- The multilinear functional attached to a Boolean coefficient vector on
`A^{⊗ 4}`. -/
noncomputable def mkFormBits4 (D : Fin 256 → Bool) : WGen F 4 :=
  ∑ q : Fin 256, bitF (F := F) (D q) • coordForm4 (F := F) q

lemma mkFormBits4_apply_bitPair [CharP F 2] (D : Fin 256 → Bool) (x : Fin 4 → Nat) :
    mkFormBits4 (F := F) D (fun s => matBits (F := F) (matOfCode (x s))) =
      bitF (F := F) (xorFin 256 fun q => D q && coordBit4 q x) := by
  have h : ∀ q : Fin 256,
      (bitF (F := F) (D q) • coordForm4 (F := F) q)
          (fun s => matBits (F := F) (matOfCode (x s))) =
        bitF (F := F) (D q && coordBit4 q x) := by
    intro q
    rw [smul_apply, coordForm4_apply_matBits, smul_eq_mul,
      bitF_mul]
  have hsum : mkFormBits4 (F := F) D (fun s => matBits (F := F) (matOfCode (x s))) =
      ∑ q : Fin 256, bitF (F := F) (D q && coordBit4 q x) := by
    rw [mkFormBits4]
    rw [show (∑ q : Fin 256, bitF (F := F) (D q) • coordForm4 (F := F) q)
        (fun s => matBits (F := F) (matOfCode (x s))) =
        ∑ q : Fin 256, (bitF (F := F) (D q) • coordForm4 (F := F) q)
          (fun s => matBits (F := F) (matOfCode (x s))) from by
      exact map_sum (Zpd.FZPDM2.evalAt (F := F) (m := 4)
        (fun s => matBits (F := F) (matOfCode (x s))))
        (fun q : Fin 256 => bitF (F := F) (D q) • coordForm4 (F := F) q)
        Finset.univ]
    exact Finset.sum_congr rfl (fun q _ => h q)
  rw [hsum]
  rw [← bitF_xorFin]

/-! ## Evaluation dual and triangular independence -/

/-- Evaluation of a functional on a linear functional of `WGen`. -/
noncomputable def evalDual4 (Φ : WGen F 4) :
    Module.Dual F (Module.Dual F (WGen F 4)) where
  toFun ψ := ψ Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalDual4_apply (Φ : WGen F 4)
    (ψ : Module.Dual F (WGen F 4)) : evalDual4 Φ ψ = ψ Φ := rfl

/-- Triangular coordinate certificate: if `N` coded quadruples have zero
coordinates below the diagonal and `1` on the diagonal with respect to
`piv`, then their evaluation functionals are linearly independent. -/
lemma linearIndependent_evAt_of_triangular4 [CharP F 2] {N : ℕ}
    (Z : Fin N → Fin 4 → Nat) (piv : Fin N → Fin 256)
    (hdiag : ∀ i, coordBit4 (piv i) (Z i) = true)
    (htri : ∀ i j, j < i → coordBit4 (piv j) (Z i) = false) :
    LinearIndependent F (fun i : Fin N =>
      Zpd.FZPDM2.evalAt (F := F) (m := 4) (fun k => matBits (F := F) (matOfCode (Z i k)))) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let v : Fin N → Module.Dual F (WGen F 4) :=
    fun i => Zpd.FZPDM2.evalAt (F := F) (m := 4)
      (fun k => matBits (F := F) (matOfCode (Z i k)))
  have hEval : ∀ l : Fin N,
      ∑ i ∈ s, g i * bitF (F := F) (coordBit4 (piv l) (Z i)) = 0 := by
    intro l
    let Φl : WGen F 4 := coordForm4 (F := F) (piv l)
    have h0 : evalDual4 (F := F) Φl (∑ i ∈ s, g i • v i) = 0 := by
      have hh := congrArg (evalDual4 (F := F) Φl) hg
      simpa only [map_zero] using hh
    have hlin : evalDual4 (F := F) Φl (∑ i ∈ s, g i • v i) =
        ∑ i ∈ s, g i * (Φl (fun k => matBits (F := F) (matOfCode (Z i k)))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      rfl
    have hsum : ∑ i ∈ s, g i * (Φl (fun k => matBits (F := F) (matOfCode (Z i k)))) = 0 := by
      rw [← hlin]
      exact h0
    have hbit : ∑ i ∈ s, g i *
        bitF (F := F) (coordBit4 (piv l) (Z i)) = 0 := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [coordForm4_apply_matBits]
    exact hbit
  have H : ∀ n : ℕ, ∀ l : Fin N, l.val < n → l ∈ s → g l = 0 := by
    intro n
    induction n with
    | zero =>
        intro l hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro l hlt hl
        have hcollapse : ∑ i ∈ s, g i *
            bitF (F := F) (coordBit4 (piv l) (Z i)) = g l := by
          rw [Finset.sum_eq_single l]
          · rw [hdiag l]
            simp only [bitF, ite_true, mul_one]
          · intro b hb hbl
            by_cases hltb : b.val < l.val
            · have hbn : b.val < n :=
                Nat.lt_of_lt_of_le hltb (Nat.le_of_lt_succ hlt)
              rw [ih b hbn hb]
              simp only [zero_mul]
            · have hle : l.val ≤ b.val := Nat.le_of_not_lt hltb
              have hne : l.val ≠ b.val := by
                intro hEq
                apply hbl
                exact Fin.ext hEq.symm
              have hltl : l < b := Nat.lt_of_le_of_ne hle hne
              have hfalse := htri b l hltl
              rw [hfalse]
              simp only [bitF, Bool.false_eq_true, ite_false, mul_zero]
          · intro hnot
            exact absurd hl hnot
        have hl' := hEval l
        rw [hcollapse] at hl'
        exact hl'
  exact H (j.val + 1) j (Nat.lt_succ_self _) hj

end Zpd.FZPDM2.Bits4
