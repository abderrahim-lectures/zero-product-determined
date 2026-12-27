import Research.Zpd.FzpdM2DiagSlices
import Research.Zpd.FzpdM2Intersection
import Research.Zpd.FzpdM2SwarmBridge
import Research.Zpd.FzpdM2SwarmSymmetry
import Research.Zpd.ZeroTrace

/-!
# Theorem B and its trace-pair consequence

This file separates the algebraic proof of Theorem B from the finite
certificate lemma `lem:word-space`. The main reduction theorem takes the
word-space statement as an explicit argument. No unproved assertion is used
anywhere else in the argument.
-/

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices

variable {F : Type*} [Field F]

/-- Outside characteristic two, the scalar `2` is nonzero. -/
lemma two_ne_zero_of_not_charP2 (h : ¬ CharP F 2) : (2 : F) ≠ 0 := by
  intro h2
  exact h (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2)

/-- Outside characteristic three, the scalar `3` is nonzero. -/
lemma three_ne_zero_of_not_charP3 (h : ¬ CharP F 3) : (3 : F) ≠ 0 := by
  intro h3
  exact h ((CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr h3)

/-- The traceless contraction in the paper's lexicographic word order. -/
noncomputable def contractForm (S : Fin 6 → M2 F) : WGen F 3 :=
  ∑ i : Fin 6, (traceMulLM (S i)).compMultilinearMap
    (wordMap (F := F) (Zpd.w (lexInv3 i)))

/-- Evaluation of `contractForm`, with matrix multiplication exposed. -/
noncomputable def contractEval (S : Fin 6 → M2 F) (x : Fin 3 → M2 F) : F :=
  ∑ i : Fin 6, traceM (S i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x)

/-- The two trace forms together with a traceless contraction. -/
noncomputable def combinedForm (lam mu : F) (S : Fin 6 → M2 F) : WGen F 3 :=
  lam • TplusForm + mu • TminusForm + contractForm S

/-- `T₊` evaluates to `tr(abc)`. -/
@[simp] lemma TplusForm_apply (x : Fin 3 → M2 F) :
    TplusForm (F := F) x = traceM (x 0 * x 1 * x 2) := by
  norm_num [TplusForm, wordForm3, wordMap_apply,
    Zpd.FZPDM2.M7.list_prod_ofFn_fin3, Matrix.mul_assoc]

/-- `T₋` evaluates to `tr(acb)`. -/
@[simp] lemma TminusForm_apply (x : Fin 3 → M2 F) :
    TminusForm (F := F) x = traceM (x 0 * x 2 * x 1) := by
  norm_num [TminusForm, wordForm3, wordMap_apply,
    Zpd.FZPDM2.M7.list_prod_ofFn_fin3, Equiv.swap_apply_def, Matrix.mul_assoc]

/-- `contractForm` has the scalar evaluation used by diagonal slices. -/
@[simp] lemma contractForm_apply (S : Fin 6 → M2 F) (x : Fin 3 → M2 F) :
    contractForm S x = contractEval S x := by
  norm_num [contractForm, contractEval, traceMulLM, wordMap_apply,
    Zpd.FZPDM2.M7.list_prod_ofFn_fin3, Zpd.wordEval, Matrix.mul_assoc]

/-- Evaluation of a trace-plus-traceless decomposition. -/
@[simp] lemma combinedForm_apply (lam mu : F) (S : Fin 6 → M2 F)
    (x : Fin 3 → M2 F) :
    combinedForm lam mu S x =
      lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
        contractEval S x := by
  simp only [combinedForm, MultilinearMap.add_apply, MultilinearMap.smul_apply,
    TplusForm_apply, TminusForm_apply, contractForm_apply, smul_eq_mul]

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.two_ne_zero_of_not_charP2
#print axioms Zpd.FzpdM2.TheoremB.three_ne_zero_of_not_charP3
#print axioms Zpd.FzpdM2.TheoremB.contractForm
#print axioms Zpd.FzpdM2.TheoremB.contractEval
#print axioms Zpd.FzpdM2.TheoremB.combinedForm
#print axioms Zpd.FzpdM2.TheoremB.TplusForm_apply
#print axioms Zpd.FzpdM2.TheoremB.TminusForm_apply
#print axioms Zpd.FzpdM2.TheoremB.contractForm_apply
#print axioms Zpd.FzpdM2.TheoremB.combinedForm_apply

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices

variable {F : Type*} [Field F]

/-- The general word map agrees with the explicit three-factor word. -/
@[simp] lemma wordMap_apply_wordEval (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → M2 F) :
    wordMap (F := F) σ x = Zpd.wordEval F σ x := by
  simp only [wordMap_apply, Zpd.wordEval, Zpd.FZPDM2.M7.list_prod_ofFn_fin3,
    Matrix.mul_assoc]

/-- The zero matrix family gives the zero contraction. -/
lemma contractForm_zero :
    contractForm (fun _ : Fin 6 => (0 : M2 F)) = 0 := by
  apply MultilinearMap.ext
  intro x
  simp only [contractForm_apply, contractEval, Pi.zero_apply, zero_mul, traceM,
    Matrix.zero_apply, add_zero, Finset.sum_const_zero, MultilinearMap.zero_apply]

/-- Addition of matrix families corresponds to addition of contractions. -/
lemma contractForm_add (S T : Fin 6 → M2 F) :
    contractForm (S + T) = contractForm S + contractForm T := by
  apply MultilinearMap.ext
  intro x
  simp only [contractForm_apply, contractEval, Pi.add_apply, add_mul,
    Zpd.FZPDM2.PaperDeg3.traceM_add, MultilinearMap.add_apply,
    Finset.sum_add_distrib]

/-- Scalar multiplication of matrix families corresponds to scalar
multiplication of contractions. -/
lemma contractForm_smul (c : F) (S : Fin 6 → M2 F) :
    contractForm (c • S) = c • contractForm S := by
  apply MultilinearMap.ext
  intro x
  simp only [contractForm_apply, contractEval, Pi.smul_apply, Matrix.smul_mul,
    Zpd.FZPDM2.PaperDeg3.traceM_smul, MultilinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- A single generator of `W₂` is a six-matrix contraction. -/
lemma generator_contractForm (j : Fin 6) (S : {S : M2 F // traceM S = 0}) :
    ∃ T : Fin 6 → M2 F, (∀ i, traceM (T i) = 0) ∧
      (traceMulLM S.1).compMultilinearMap (wordMap (F := F) (Zpd.w j)) =
        contractForm T := by
  classical
  let T : Fin 6 → M2 F := fun i => if i = lexPos3 j then S.1 else 0
  refine ⟨T, ?_, ?_⟩
  · intro i
    simp only [T]
    split_ifs with h
    · exact S.2
    · simp only [traceM, Matrix.zero_apply, add_zero]
  · apply MultilinearMap.ext
    intro x
    rw [contractForm_apply]
    change traceM (S.1 * wordMap (F := F) (Zpd.w j) x) = contractEval T x
    rw [wordMap_apply_wordEval]
    unfold contractEval
    rw [Finset.sum_eq_single (lexPos3 j)]
    · simp only [T, if_pos, lexInv3_lexPos3]
    · intro i _ hij
      simp only [T, if_neg hij, zero_mul, traceM, Matrix.zero_apply, add_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

/-- Every element of `W₂` has a traceless six-matrix representation. -/
lemma exists_contractForm_of_mem_W2 {φ : WGen F 3} (hφ : φ ∈ W2space F) :
    ∃ S : Fin 6 → M2 F, (∀ i, traceM (S i) = 0) ∧ φ = contractForm S := by
  unfold W2space at hφ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨p, rfl⟩
    exact generator_contractForm p.1 p.2
  · refine ⟨fun _ => 0, ?_, contractForm_zero.symm⟩
    intro i
    simp only [traceM, Matrix.zero_apply, add_zero]
  · intro φ ψ _ _ hφ hψ
    obtain ⟨S, hS, rfl⟩ := hφ
    obtain ⟨T, hT, rfl⟩ := hψ
    refine ⟨S + T, ?_, (contractForm_add S T).symm⟩
    intro i
    rw [Pi.add_apply, Zpd.FZPDM2.PaperDeg3.traceM_add, hS i, hT i, add_zero]
  · intro c φ _ hφ
    obtain ⟨S, hS, rfl⟩ := hφ
    refine ⟨c • S, ?_, (contractForm_smul c S).symm⟩
    intro i
    rw [Pi.smul_apply, Zpd.FZPDM2.PaperDeg3.traceM_smul, hS i, mul_zero]

/-- Membership in the word-space sum gives the decomposition used in the
paper, with traceless matrices in the six word positions. -/
lemma exists_combinedForm_of_mem_wordSpace {φ : WGen F 3}
    (hW : WordSpace3 F = Submodule.span F {TplusForm, TminusForm} ⊔ W2space F)
    (hφ : φ ∈ WordSpace3 F) :
    ∃ (lam mu : F) (S : Fin 6 → M2 F),
      (∀ i, traceM (S i) = 0) ∧ φ = combinedForm lam mu S := by
  rw [hW] at hφ
  obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.mp hφ
  obtain ⟨lam, mu, htrace⟩ := Submodule.mem_span_pair.mp ht
  obtain ⟨S, hS, hw'⟩ := exists_contractForm_of_mem_W2 hw
  refine ⟨lam, mu, S, hS, ?_⟩
  calc
    φ = t + w := htw.symm
    _ = lam • TplusForm + mu • TminusForm + contractForm S := by
      rw [← htrace, hw']
    _ = combinedForm lam mu S := rfl

/-- Every zero-preserving functional is represented by two trace forms and a
traceless contraction, once the two relevant word-space identities are given. -/
lemma exists_combinedForm_of_zeroPres {α : P3c F} {φ : WGen F 3}
    (hV : V2sub F = WordSpace3 F)
    (hW : WordSpace3 F = Submodule.span F {TplusForm, TminusForm} ⊔ W2space F)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0) :
    ∃ (lam mu : F) (S : Fin 6 → M2 F),
      (∀ i, traceM (S i) = 0) ∧ φ = combinedForm lam mu S := by
  have hmemV : φ ∈ V2sub F := by
    rw [mem_V2sub]
    intro x hx
    apply hφ x
    rw [Zpd.FZPDM2.M7.evalMap_eq_toML3,
      Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3, eval3_eq_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [hx i, smul_zero]
  have hmemW : φ ∈ WordSpace3 F := by rwa [← hV]
  exact exists_combinedForm_of_mem_wordSpace hW hmemW

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.wordMap_apply_wordEval
#print axioms Zpd.FzpdM2.TheoremB.contractForm_zero
#print axioms Zpd.FzpdM2.TheoremB.contractForm_add
#print axioms Zpd.FzpdM2.TheoremB.contractForm_smul
#print axioms Zpd.FzpdM2.TheoremB.generator_contractForm
#print axioms Zpd.FzpdM2.TheoremB.exists_contractForm_of_mem_W2
#print axioms Zpd.FzpdM2.TheoremB.exists_combinedForm_of_mem_wordSpace
#print axioms Zpd.FzpdM2.TheoremB.exists_combinedForm_of_zeroPres

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices

variable {F : Type*} [Field F]

/-- Simultaneous conjugation respects every ternary word. -/
lemma wordEval_conj (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    Zpd.wordEval F σ (fun i => P * x i * Q) = P * Zpd.wordEval F σ x * Q := by
  calc
    Zpd.wordEval F σ (fun i => P * x i * Q) =
        wordMap (F := F) σ (fun i => P * x i * Q) :=
      (wordMap_apply_wordEval σ _).symm
    _ = P * wordMap (F := F) σ x * Q :=
      Zpd.FZPDM2.M8.wordMap_conj P Q hPQ hQP σ x
    _ = P * Zpd.wordEval F σ x * Q := by rw [wordMap_apply_wordEval]

/-- Trace is invariant under a two-sided inverse conjugation. -/
lemma traceM_conj (P Q : M2 F) (hQP : Q * P = 1) (X : M2 F) :
    traceM (P * X * Q) = traceM X := by
  calc
    traceM (P * X * Q) = traceM (Q * (P * X)) := traceM_mul_comm _ _
    _ = traceM ((Q * P) * X) := by rw [Matrix.mul_assoc]
    _ = traceM X := by rw [hQP, Matrix.one_mul]

/-- Cyclicity of trace in the form needed for conjugated contractions. -/
lemma traceM_mul_conj (S P X Q : M2 F) :
    traceM (S * (P * X * Q)) = traceM ((Q * S * P) * X) := by
  calc
    traceM (S * (P * X * Q)) = traceM ((S * (P * X)) * Q) := by
      rw [Matrix.mul_assoc S (P * X) Q]
    _ = traceM (Q * (S * (P * X))) := traceM_mul_comm _ _
    _ = traceM ((Q * S * P) * X) := by simp only [Matrix.mul_assoc]

/-- Conjugating the matrix family conjugates the contraction in the
opposite direction. -/
lemma contractEval_conj (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (S : Fin 6 → M2 F) (x : Fin 3 → M2 F) :
    contractEval (fun i => Q * S i * P) x =
      contractEval S (fun k => P * x k * Q) := by
  unfold contractEval
  apply Finset.sum_congr rfl
  intro i _
  rw [← traceM_mul_conj (S i) P
    (Zpd.wordEval F (Zpd.w (lexInv3 i)) x) Q]
  rw [← wordEval_conj P Q hPQ hQP]

/-- The full trace-plus-contraction expression transforms by conjugation. -/
lemma combinedForm_conj_apply (P Q : M2 F) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (lam mu : F) (S : Fin 6 → M2 F)
    (x : Fin 3 → M2 F) :
    combinedForm lam mu (fun i => Q * S i * P) x =
      combinedForm lam mu S (fun k => P * x k * Q) := by
  have hTp : traceM (x 0 * x 1 * x 2) =
      traceM ((P * x 0 * Q) * (P * x 1 * Q) * (P * x 2 * Q)) := by
    calc
      traceM (x 0 * x 1 * x 2) =
          traceM (Zpd.wordEval F (Zpd.w (lexInv3 0)) x) := by rw [paperWord0_eq]
      _ = traceM (P * Zpd.wordEval F (Zpd.w (lexInv3 0)) x * Q) :=
        (traceM_conj P Q hQP _).symm
      _ = traceM (Zpd.wordEval F (Zpd.w (lexInv3 0))
          (fun k => P * x k * Q)) := by rw [← wordEval_conj P Q hPQ hQP]
      _ = traceM ((P * x 0 * Q) * (P * x 1 * Q) * (P * x 2 * Q)) := by
        rw [paperWord0_eq]
  have hTm : traceM (x 0 * x 2 * x 1) =
      traceM ((P * x 0 * Q) * (P * x 2 * Q) * (P * x 1 * Q)) := by
    calc
      traceM (x 0 * x 2 * x 1) =
          traceM (Zpd.wordEval F (Zpd.w (lexInv3 1)) x) := by rw [paperWord1_eq]
      _ = traceM (P * Zpd.wordEval F (Zpd.w (lexInv3 1)) x * Q) :=
        (traceM_conj P Q hQP _).symm
      _ = traceM (Zpd.wordEval F (Zpd.w (lexInv3 1))
          (fun k => P * x k * Q)) := by rw [← wordEval_conj P Q hPQ hQP]
      _ = traceM ((P * x 0 * Q) * (P * x 2 * Q) * (P * x 1 * Q)) := by
        rw [paperWord1_eq]
  simp only [combinedForm_apply, hTp, hTm, contractEval_conj P Q hPQ hQP]

/-- The six traces of a matrix family against one test matrix. -/
def contractionVector (S : Fin 6 → M2 F) (E : M2 F) : P3c F :=
  fun i => traceM (S i * E)

/-- Conjugating the test matrix is the same as conjugating the family. -/
lemma contractionVector_conj (P Q : M2 F) (S : Fin 6 → M2 F) (E : M2 F) :
    contractionVector S (P * E * Q) = contractionVector (fun i => Q * S i * P) E := by
  funext i
  exact traceM_mul_conj (S i) P E Q

/-- Diagonal slices, transported to every conjugate of an off-diagonal
matrix unit, give membership in `I(α)`. -/
lemma contractionVector_conj_mem_Ialpha {α : P3c F} {φ : WGen F 3}
    (hα : α ≠ 0)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0)
    {lam mu : F} {S : Fin 6 → M2 F} (hrepr : φ = combinedForm lam mu S)
    (hS : ∀ i, traceM (S i) = 0)
    (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (E : M2 F) (hE : E = Zpd.E 0 1 ∨ E = Zpd.E 1 0) :
    contractionVector S (P * E * Q) ∈ Ialpha F α := by
  let T : Fin 6 → M2 F := fun i => Q * S i * P
  have hT : ∀ i, traceM (T i) = 0 := by
    intro i
    exact (traceM_conj Q P hPQ (S i)).trans (hS i)
  have hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
        ∑ i : Fin 6, traceM (T i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) = 0 := by
    intro x hx
    have hx' : evalMap (coeffP3 α) x = 0 := by
      rw [Zpd.FZPDM2.M7.evalMap_eq_toML3,
        Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
      exact hx
    have hz := Zpd.FZPDM2.M8.zeroPres_conj P Q hPQ hQP hφ x hx'
    rw [hrepr] at hz
    have heq := (combinedForm_conj_apply P Q hPQ hQP lam mu S x).trans hz
    simpa only [combinedForm_apply, contractEval, T] using heq
  have hslices := paper_lem_diagonal_slices_fixed F α hα lam mu T hT hzero
  have hmem : ∀ s : Fin 3,
      contractionVector S (P * E * Q) ∈ Submodule.span F {α} ⊔ Kspace F s := by
    intro s
    obtain ⟨c, hc⟩ := hslices s E hE
    rw [contractionVector_conj P Q S E]
    refine Submodule.mem_sup.mpr ⟨c • α,
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton α)),
      contractionVector T E - c • α, hc, ?_⟩
    module
  simp only [Ialpha, Submodule.mem_inf]
  exact ⟨hmem 0, hmem 1, hmem 2⟩

/-- The un-conjugated diagonal-slice conclusion in `I(α)`. -/
lemma contractionVector_mem_Ialpha_of_offdiag {α : P3c F} {φ : WGen F 3}
    (hα : α ≠ 0)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0)
    {lam mu : F} {S : Fin 6 → M2 F} (hrepr : φ = combinedForm lam mu S)
    (hS : ∀ i, traceM (S i) = 0)
    (E : M2 F) (hE : E = Zpd.E 0 1 ∨ E = Zpd.E 1 0) :
    contractionVector S E ∈ Ialpha F α := by
  have h := contractionVector_conj_mem_Ialpha hα hφ hrepr hS (1 : M2 F) 1
    (Matrix.mul_one 1) (Matrix.mul_one 1) E hE
  simpa only [Matrix.one_mul, Matrix.mul_one] using h

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.wordEval_conj
#print axioms Zpd.FzpdM2.TheoremB.traceM_conj
#print axioms Zpd.FzpdM2.TheoremB.traceM_mul_conj
#print axioms Zpd.FzpdM2.TheoremB.contractEval_conj
#print axioms Zpd.FzpdM2.TheoremB.combinedForm_conj_apply
#print axioms Zpd.FzpdM2.TheoremB.contractionVector
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_conj
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_conj_mem_Ialpha
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_mem_Ialpha_of_offdiag

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices
open Zpd.FZPDM2.PaperDeg3

variable {F : Type*} [Field F]

/-- Addition of test matrices gives addition of contraction vectors. -/
lemma contractionVector_add (S : Fin 6 → M2 F) (X Y : M2 F) :
    contractionVector S (X + Y) = contractionVector S X + contractionVector S Y := by
  funext i
  simp only [contractionVector, Matrix.mul_add, traceM_add, Pi.add_apply]

/-- Subtraction of test matrices gives subtraction of contraction vectors. -/
lemma contractionVector_sub (S : Fin 6 → M2 F) (X Y : M2 F) :
    contractionVector S (X - Y) = contractionVector S X - contractionVector S Y := by
  funext i
  simp only [contractionVector, Matrix.mul_sub, traceM, Matrix.sub_apply, Pi.sub_apply]
  ring

/-- Scalar multiplication of a test matrix gives scalar multiplication of its
contraction vector. -/
lemma contractionVector_smul (S : Fin 6 → M2 F) (c : F) (X : M2 F) :
    contractionVector S (c • X) = c • contractionVector S X := by
  funext i
  simp only [contractionVector, Matrix.mul_smul,
    Zpd.FZPDM2.PaperDeg3.traceM_smul, Pi.smul_apply, smul_eq_mul]

/-- The lower unipotent shear with parameter `a`. -/
def lowerShear (a : F) : M2 F := !![1, 0; a, 1]

/-- The shear at `-a` is a two-sided inverse of the shear at `a`. -/
lemma lowerShear_inverse (a : F) :
    lowerShear a * lowerShear (-a) = 1 ∧ lowerShear (-a) * lowerShear a = 1 := by
  constructor <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [lowerShear, Matrix.mul_apply, Fin.sum_univ_two]

/-- The positive-diagonal shear conjugate of `E₁₂`. -/
def Nplus : M2 F := lowerShear (-1 : F) * Zpd.E 0 1 * lowerShear 1

/-- The negative-diagonal shear conjugate of `E₁₂`. -/
def Nminus : M2 F := lowerShear (1 : F) * Zpd.E 0 1 * lowerShear (-1)

/-- Explicit formula for `N₊`: `E₁₂-E₂₁+H`. -/
lemma Nplus_eq : Nplus = Zpd.E 0 1 - Zpd.E 1 0 + (Hmat : M2 F) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Nplus, lowerShear, Hmat, Zpd.E, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]

/-- Explicit formula for `N₋`: `E₁₂-E₂₁-H`. -/
lemma Nminus_eq : Nminus = Zpd.E 0 1 - Zpd.E 1 0 - (Hmat : M2 F) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Nminus, lowerShear, Hmat, Zpd.E, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]

/-- Twice `H` is the difference of the two shear conjugates. -/
lemma two_smul_H : (2 : F) • (Hmat : M2 F) = Nplus - Nminus := by
  rw [Nplus_eq, Nminus_eq]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Hmat, Zpd.E] <;> ring

/-- Both shear conjugates satisfy the intersection condition. -/
lemma contractionVector_mem_Ialpha_shears {α : P3c F} {φ : WGen F 3}
    (hα : α ≠ 0)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0)
    {lam mu : F} {S : Fin 6 → M2 F} (hrepr : φ = combinedForm lam mu S)
    (hS : ∀ i, traceM (S i) = 0) :
    contractionVector S Nplus ∈ Ialpha F α ∧
      contractionVector S Nminus ∈ Ialpha F α := by
  have hp : lowerShear (-1 : F) * lowerShear (1 : F) = 1 ∧
      lowerShear (1 : F) * lowerShear (-1 : F) = 1 := by
    simpa only [neg_neg] using lowerShear_inverse (-1 : F)
  have hm := lowerShear_inverse (1 : F)
  constructor
  · exact contractionVector_conj_mem_Ialpha hα hφ hrepr hS
      (lowerShear (-1 : F)) (lowerShear 1) hp.1 hp.2
      (Zpd.E 0 1) (Or.inl rfl)
  · exact contractionVector_conj_mem_Ialpha hα hφ hrepr hS
      (lowerShear (1 : F)) (lowerShear (-1 : F)) hm.1 hm.2
      (Zpd.E 0 1) (Or.inl rfl)

/-- The diagonal matrix `H=E₁₁-E₂₂` satisfies the intersection condition. -/
lemma contractionVector_mem_Ialpha_H {α : P3c F} {φ : WGen F 3}
    (hα : α ≠ 0) (h2 : (2 : F) ≠ 0)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0)
    {lam mu : F} {S : Fin 6 → M2 F} (hrepr : φ = combinedForm lam mu S)
    (hS : ∀ i, traceM (S i) = 0) :
    contractionVector S Hmat ∈ Ialpha F α := by
  obtain ⟨hplus, hminus⟩ := contractionVector_mem_Ialpha_shears hα hφ hrepr hS
  have hsub : contractionVector S (Nplus - Nminus) ∈ Ialpha F α := by
    rw [contractionVector_sub]
    exact Submodule.sub_mem _ hplus hminus
  have htwice : (2 : F) • contractionVector S Hmat ∈ Ialpha F α := by
    rw [← contractionVector_smul, two_smul_H]
    exact hsub
  exact mem_of_smul_mem h2 htwice

/-- Every traceless matrix is a coordinate combination of
`E₁₂`, `E₂₁`, and `H`. -/
lemma eq_combination_of_traceM_zero {X : M2 F} (hX : traceM X = 0) :
    X = X 0 1 • (Zpd.E 0 1 : M2 F) + X 1 0 • Zpd.E 1 0 +
      X 0 0 • Hmat := by
  simp only [traceM] at hX
  have h11 : X 1 1 = -X 0 0 := by linear_combination hX
  calc
    X = X 0 0 • (Zpd.E 0 0 : M2 F) + X 0 1 • Zpd.E 0 1 +
        X 1 0 • Zpd.E 1 0 + X 1 1 • Zpd.E 1 1 := M2_eq_sum_units X
    _ = X 0 1 • (Zpd.E 0 1 : M2 F) + X 1 0 • Zpd.E 1 0 +
        X 0 0 • Hmat := by
      rw [h11]
      simp only [Hmat]
      module

/-- The intersection condition holds for every traceless test matrix. -/
lemma contractionVector_mem_Ialpha_of_traceM_zero {α : P3c F} {φ : WGen F 3}
    (hα : α ≠ 0) (h2 : (2 : F) ≠ 0)
    (hφ : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0)
    {lam mu : F} {S : Fin 6 → M2 F} (hrepr : φ = combinedForm lam mu S)
    (hS : ∀ i, traceM (S i) = 0)
    {X : M2 F} (hX : traceM X = 0) :
    contractionVector S X ∈ Ialpha F α := by
  have h01 : contractionVector S (Zpd.E 0 1 : M2 F) ∈ Ialpha F α :=
    contractionVector_mem_Ialpha_of_offdiag hα hφ hrepr hS _ (Or.inl rfl)
  have h10 : contractionVector S (Zpd.E 1 0 : M2 F) ∈ Ialpha F α :=
    contractionVector_mem_Ialpha_of_offdiag hα hφ hrepr hS _ (Or.inr rfl)
  have hH : contractionVector S Hmat ∈ Ialpha F α :=
    contractionVector_mem_Ialpha_H hα h2 hφ hrepr hS
  rw [eq_combination_of_traceM_zero hX, contractionVector_add,
    contractionVector_add, contractionVector_smul, contractionVector_smul,
    contractionVector_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h01) (Submodule.smul_mem _ _ h10))
    (Submodule.smul_mem _ _ hH)

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.contractionVector_add
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_sub
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_smul
#print axioms Zpd.FzpdM2.TheoremB.lowerShear
#print axioms Zpd.FzpdM2.TheoremB.lowerShear_inverse
#print axioms Zpd.FzpdM2.TheoremB.Nplus
#print axioms Zpd.FzpdM2.TheoremB.Nminus
#print axioms Zpd.FzpdM2.TheoremB.Nplus_eq
#print axioms Zpd.FzpdM2.TheoremB.Nminus_eq
#print axioms Zpd.FzpdM2.TheoremB.two_smul_H
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_mem_Ialpha_shears
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_mem_Ialpha_H
#print axioms Zpd.FzpdM2.TheoremB.eq_combination_of_traceM_zero
#print axioms Zpd.FzpdM2.TheoremB.contractionVector_mem_Ialpha_of_traceM_zero

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices
open Zpd.FZPDM2.PaperDeg3

variable {F : Type*} [Field F]

/-- Trace commutes with subtraction. -/
lemma traceM_sub' (X Y : M2 F) : traceM (X - Y) = traceM X - traceM Y := by
  simp only [traceM, Matrix.sub_apply]
  ring

/-- Trace commutes with finite sums. -/
lemma traceM_sum {ι : Type*} [Fintype ι] (X : ι → M2 F) :
    traceM (∑ i, X i) = ∑ i, traceM (X i) := by
  simp only [traceM, Matrix.sum_apply, Finset.sum_add_distrib]

/-- A matrix whose trace pairing vanishes on all traceless matrices, and whose
own trace is zero, is zero in characteristic different from two. -/
lemma matrix_eq_zero_of_traceless_pairing (D : M2 F) (hD : traceM D = 0)
    (hpair : ∀ X : M2 F, traceM X = 0 → traceM (D * X) = 0)
    (h2 : (2 : F) ≠ 0) : D = 0 := by
  have h01 : D 0 1 = 0 := by
    have h := hpair (Zpd.E 1 0) (by norm_num [traceM, Zpd.E])
    norm_num [traceM, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E] at h
    exact h
  have h10 : D 1 0 = 0 := by
    have h := hpair (Zpd.E 0 1) (by norm_num [traceM, Zpd.E])
    norm_num [traceM, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E] at h
    exact h
  have hH : D 0 0 - D 1 1 = 0 := by
    have h := hpair Hmat (by norm_num [traceM, Hmat, Zpd.E])
    norm_num [traceM, Hmat, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E,
      Matrix.sub_apply] at h
    simpa only [sub_eq_add_neg] using h
  change D 0 0 + D 1 1 = 0 at hD
  have htwice : (2 : F) * D 0 0 = 0 := by linear_combination hD + hH
  have h00 : D 0 0 = 0 := (mul_eq_zero.mp htwice).resolve_left h2
  have h11 : D 1 1 = 0 := by linear_combination hD - h00
  ext i j <;> fin_cases i <;> fin_cases j
  · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.zero_apply] using h00
  · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.zero_apply] using h01
  · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.zero_apply] using h10
  · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.zero_apply] using h11

/-- Proportionality of all traceless contraction vectors produces one common
matrix `S₀` with `Sᵢ = αᵢS₀`. -/
lemma exists_common_traceless_matrix {α : P3c F} (hα : α ≠ 0)
    {S : Fin 6 → M2 F} (hS : ∀ i, traceM (S i) = 0) (h2 : (2 : F) ≠ 0)
    (hvec : ∀ X : M2 F, traceM X = 0 →
      ∃ c : F, contractionVector S X = c • α) :
    ∃ S0 : M2 F, traceM S0 = 0 ∧ ∀ i, S i = α i • S0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
  simp only [Pi.zero_apply] at hj
  let S0 : M2 F := (α j)⁻¹ • S j
  have hS0 : traceM S0 = 0 := by
    dsimp only [S0]
    rw [Zpd.FZPDM2.PaperDeg3.traceM_smul, hS j, mul_zero]
  refine ⟨S0, hS0, ?_⟩
  intro i
  let D : M2 F := S i - α i • S0
  have hDtr : traceM D = 0 := by
    dsimp only [D]
    rw [traceM_sub', Zpd.FZPDM2.PaperDeg3.traceM_smul, hS i, hS0, mul_zero, sub_zero]
  have hpair : ∀ X : M2 F, traceM X = 0 → traceM (D * X) = 0 := by
    intro X hX
    obtain ⟨c, hc⟩ := hvec X hX
    have hi := congrFun hc i
    have hj' := congrFun hc j
    simp only [contractionVector, Pi.smul_apply, smul_eq_mul] at hi hj'
    have hS0X : traceM (S0 * X) = c := by
      dsimp only [S0]
      rw [Matrix.smul_mul, Zpd.FZPDM2.PaperDeg3.traceM_smul, hj']
      field_simp
    dsimp only [D]
    rw [Matrix.sub_mul, traceM_sub', Matrix.smul_mul,
      Zpd.FZPDM2.PaperDeg3.traceM_smul, hi, hS0X]
    ring
  have hDzero : D = 0 := matrix_eq_zero_of_traceless_pairing D hDtr hpair h2
  exact sub_eq_zero.mp hDzero

/-- If `Sᵢ = αᵢS₀`, the six-word contraction is `tr(S₀ fₐ)`. -/
lemma contractEval_eq_trace_eval3 {α : P3c F} {S : Fin 6 → M2 F}
    {S0 : M2 F} (hEq : ∀ i, S i = α i • S0) (x : Fin 3 → M2 F) :
    contractEval S x = traceM (S0 * eval3 α x) := by
  calc
    contractEval S x = ∑ i : Fin 6,
        traceM ((α i • S0) * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) := by
      unfold contractEval
      apply Finset.sum_congr rfl
      intro i _
      rw [hEq i]
    _ = ∑ i : Fin 6,
        traceM (S0 * (α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) x)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = traceM (∑ i : Fin 6,
        S0 * (α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) x)) :=
      (traceM_sum _).symm
    _ = traceM (S0 * ∑ i : Fin 6,
        α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) x) := by rw [Finset.mul_sum]
    _ = traceM (S0 * eval3 α x) := by rw [eval3_eq_sum_paper]

/-- The common-matrix contraction belongs to `U_f`. -/
lemma contractForm_mem_Uf {α : P3c F} {S : Fin 6 → M2 F} {S0 : M2 F}
    (hEq : ∀ i, S i = α i • S0) : contractForm S ∈ Uf (coeffP3 α) := by
  rw [Uf_eq_range]
  refine ⟨traceMulLM S0, ?_⟩
  apply MultilinearMap.ext
  intro x
  rw [ufMap_apply, contractForm_apply]
  change traceM (S0 * evalMap (coeffP3 α) x) = contractEval S x
  rw [Zpd.FZPDM2.M7.evalMap_eq_toML3, eval3_eq_toML3]
  exact (contractEval_eq_trace_eval3 hEq x).symm

/-- A common-matrix decomposition lies in `U_f + span{T₊,T₋}`. -/
lemma combinedForm_mem_sup {α : P3c F} {S : Fin 6 → M2 F} {S0 : M2 F}
    (lam mu : F) (hEq : ∀ i, S i = α i • S0) :
    combinedForm lam mu S ∈ Uf (coeffP3 α) ⊔
      Submodule.span F {TplusForm, TminusForm} := by
  have hU : contractForm S ∈ Uf (coeffP3 α) := contractForm_mem_Uf hEq
  have hT : lam • (TplusForm (F := F)) + mu • (TminusForm (F := F)) ∈
      Submodule.span F {TplusForm, TminusForm} :=
    Submodule.mem_span_pair.mpr ⟨lam, mu, rfl⟩
  refine Submodule.mem_sup.mpr ⟨contractForm S, hU,
    lam • (TplusForm (F := F)) + mu • (TminusForm (F := F)), hT, ?_⟩
  simp only [combinedForm]
  module

/-- Rank four forces `I(α)=Fα`: otherwise both cyclic sums vanish and the
image-rank lemma would give rank three. -/
lemma Ialpha_eq_span_of_rf4 {α : P3c F} (hα : α ≠ 0) (hrank : rf3 α = 4) :
    Ialpha F α = Submodule.span F {α} := by
  have hnon : ¬ (Cplus α = 0 ∧ Cminus α = 0) := by
    intro h
    have h3 := (paper_lem_image_rank F α hα).1 h
    have h34 : (3 : ℕ) = 4 := h3.symm.trans hrank
    norm_num at h34
  have hI := paper_lem_intersection F α hα
  by_cases hsum : sum3 α = 0
  · have hCp : Cplus α ≠ 0 := by
      intro hCp
      apply hnon
      refine ⟨hCp, ?_⟩
      have hsum' := sum3_eq_Cplus_add_Cminus α
      rw [hsum, hCp] at hsum'
      simpa only [zero_add] using hsum'.symm
    exact hI.2.1 hsum hCp
  · exact hI.1 hsum

universe u

/-- Theorem B, with the finite word-space lemma supplied explicitly. -/
theorem paper_theoremB_of_word_space (hW : Statement_word_space.{u}) :
    Statement_theoremB.{u} := by
  intro F _ hchar2 hchar3 α hα hrank φ hφ
  have hV : V2sub F = WordSpace3 F := (hW F).2.2 ⟨hchar2, hchar3⟩
  have hdecomp : WordSpace3 F =
      Submodule.span F {TplusForm, TminusForm} ⊔ W2space F :=
    ((hW F).2.1 hchar2).1
  have hzero : ∀ x, evalMap (coeffP3 α) x = 0 → φ x = 0 :=
    (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
  obtain ⟨lam, mu, S, hS, hrepr⟩ :=
    exists_combinedForm_of_zeroPres hV hdecomp hzero
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_charP2 hchar2
  have hI : Ialpha F α = Submodule.span F {α} := Ialpha_eq_span_of_rf4 hα hrank
  obtain ⟨S0, hS0, hEq⟩ := exists_common_traceless_matrix hα hS h2 (by
    intro X hX
    refine (mem_span_singleton_iff_vec α (contractionVector S X)).mp ?_
    rw [← hI]
    exact contractionVector_mem_Ialpha_of_traceM_zero hα h2 hzero hrepr hS hX)
  rw [hrepr]
  exact combinedForm_mem_sup lam mu hEq

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.traceM_sub'
#print axioms Zpd.FzpdM2.TheoremB.traceM_sum
#print axioms Zpd.FzpdM2.TheoremB.matrix_eq_zero_of_traceless_pairing
#print axioms Zpd.FzpdM2.TheoremB.exists_common_traceless_matrix
#print axioms Zpd.FzpdM2.TheoremB.contractEval_eq_trace_eval3
#print axioms Zpd.FzpdM2.TheoremB.contractForm_mem_Uf
#print axioms Zpd.FzpdM2.TheoremB.combinedForm_mem_sup
#print axioms Zpd.FzpdM2.TheoremB.Ialpha_eq_span_of_rf4
#print axioms Zpd.FzpdM2.TheoremB.paper_theoremB_of_word_space

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.DiagSlices
open Zpd.FZPDM2.PaperDeg3

variable {F : Type*} [Field F]

/-- Any element of `U_f` vanishes at a zero of `f`. -/
lemma apply_eq_zero_of_mem_Uf {α : P3c F} {u : WGen F 3}
    (hu : u ∈ Uf (coeffP3 α)) {x : Fin 3 → M2 F}
    (hx : evalMap (coeffP3 α) x = 0) : u x = 0 := by
  rw [Uf_eq_range] at hu
  obtain ⟨τ, rfl⟩ := hu
  simp only [ufMap_apply, hx, map_zero]

/-- Trace of evaluation in the general `evalMap` presentation. -/
lemma trace_evalMap (α : P3c F) (x : Fin 3 → M2 F) :
    traceM (evalMap (coeffP3 α) x) =
      Cplus α * traceM (x 0 * x 1 * x 2) +
        Cminus α * traceM (x 0 * x 2 * x 1) := by
  rw [Zpd.FZPDM2.M7.evalMap_eq_toML3, eval3_eq_toML3]
  exact trace_eval3 α x

/-- Two linear coefficient vectors vanishing on the same nonzero vector are
proportional, provided the first coefficient vector is nonzero. -/
lemma proportional_of_common_nonzero_zero {Cp Cm lam mu p q : F}
    (hC : Cp ≠ 0 ∨ Cm ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hC0 : Cp * p + Cm * q = 0) (hl0 : lam * p + mu * q = 0) :
    ∃ k : F, lam = k * Cp ∧ mu = k * Cm := by
  let d : F := mu * Cp - lam * Cm
  have hdp : d * p = 0 := by
    dsimp only [d]
    linear_combination mu * hC0 - Cm * hl0
  have hdq : d * q = 0 := by
    dsimp only [d]
    linear_combination Cp * hl0 - lam * hC0
  have hd : d = 0 := by
    rcases hpq with hp | hq
    · exact (mul_eq_zero.mp hdp).resolve_right hp
    · exact (mul_eq_zero.mp hdq).resolve_right hq
  have hrel : mu * Cp = lam * Cm := by
    apply sub_eq_zero.mp
    exact hd
  by_cases hCp : Cp = 0
  · have hCm : Cm ≠ 0 := by
      rcases hC with h | h
      · exact False.elim (h hCp)
      · exact h
    have hlam : lam = 0 := by
      have hz : lam * Cm = 0 := by rw [← hrel, hCp, mul_zero]
      exact (mul_eq_zero.mp hz).resolve_right hCm
    refine ⟨mu / Cm, ?_, ?_⟩
    · rw [hlam, hCp, mul_zero]
    · field_simp
  · refine ⟨lam / Cp, by field_simp, ?_⟩
    apply mul_right_cancel₀ hCp
    calc
      mu * Cp = lam * Cm := hrel
      _ = (lam / Cp * Cp) * Cm := by field_simp
      _ = (lam / Cp * Cm) * Cp := by ring

/-- The proved zero-trace-pair theorem supplies a good zero outside
characteristic two, in both the zero-sum and nonzero-sum cases. -/
lemma exists_good_zero (hchar2 : ¬ CharP F 2) {α : P3c F} (hα : α ≠ 0) :
    ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0) := by
  have hmain := Zpd.FzpdM2.ZeroTrace.paper_thm_zero_trace_pair F α hα
  by_cases hsum : sum3 α = 0
  · obtain ⟨hz, hp⟩ := hmain.1 hsum hchar2
    refine ⟨1, 1, 1, hz, ?_⟩
    rw [hp]
    intro heq
    exact two_ne_zero_of_not_charP2 hchar2 (congrArg Prod.fst heq)
  · exact hmain.2 hsum

/-- The trace-pair consequence of Theorem B. -/
theorem paper_theoremB_consequence_of_theoremB (hB : Statement_theoremB.{u}) :
    Statement_theoremB_consequence.{u} := by
  intro F _ hchar2 hchar3 α hα hrank
  have hgood := exists_good_zero hchar2 hα
  constructor
  · intro _
    exact hgood
  · rintro ⟨a, b, c, hz, hpq⟩
    have hnon : ¬ (Cplus α = 0 ∧ Cminus α = 0) := by
      intro h
      have h3 := (paper_lem_image_rank F α hα).1 h
      have h34 : (3 : ℕ) = 4 := h3.symm.trans hrank
      norm_num at h34
    have hcoann : (Ef (coeffP3 α)).dualCoannihilator ≤ Uf (coeffP3 α) := by
      intro φ hφ
      have hsum := hB F hchar2 hchar3 α hα hrank hφ
      obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp hsum
      obtain ⟨lam, mu, htrace⟩ := Submodule.mem_span_pair.mp ht
      have hzero := (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
      have hxz : evalMap (coeffP3 α) ![a, b, c] = 0 := by
        rw [Zpd.FZPDM2.M7.evalMap_eq_toML3, eval3_eq_toML3]
        exact hz
      have hφx : φ ![a, b, c] = 0 := hzero _ hxz
      have hux : u ![a, b, c] = 0 := apply_eq_zero_of_mem_Uf hu hxz
      have htx : t ![a, b, c] = 0 := by
        have hsumx := congrArg (fun g : WGen F 3 => g ![a, b, c]) hut
        simpa only [MultilinearMap.add_apply, hux, hφx, zero_add] using hsumx
      rw [← htrace] at htx
      have hl0 : lam * traceM (a * b * c) + mu * traceM (a * c * b) = 0 := by
        simpa only [TplusForm_apply, TminusForm_apply, MultilinearMap.add_apply,
          MultilinearMap.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] using htx
      have hC0 : Cplus α * traceM (a * b * c) +
          Cminus α * traceM (a * c * b) = 0 := by
        have htrace0 := trace_evalMap α ![a, b, c]
        rw [hxz] at htrace0
        simpa only [traceM, Matrix.zero_apply, add_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] using htrace0.symm
      have hpq' : traceM (a * b * c) ≠ 0 ∨ traceM (a * c * b) ≠ 0 := by
        by_contra h
        push_neg at h
        exact hpq (Prod.ext h.1 h.2)
      obtain ⟨k, hlam, hmu⟩ := proportional_of_common_nonzero_zero
        (show Cplus α ≠ 0 ∨ Cminus α ≠ 0 by
          by_contra h
          push_neg at h
          exact hnon ⟨h.1, h.2⟩) hpq' hC0 hl0
      have htU : t ∈ Uf (coeffP3 α) := by
        rw [← htrace]
        have heq : lam • (TplusForm (F := F)) + mu • (TminusForm (F := F)) =
            k • (traceLM F).compMultilinearMap (evalMap (coeffP3 α)) := by
          apply MultilinearMap.ext
          intro x
          simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply,
            TplusForm_apply, TminusForm_apply, traceLM_apply, smul_eq_mul]
          rw [hlam, hmu]
          change k * Cplus α * traceM (x 0 * x 1 * x 2) +
            k * Cminus α * traceM (x 0 * x 2 * x 1) =
              k * traceM (evalMap (coeffP3 α) x)
          linear_combination -k * (trace_evalMap α x)
        rw [heq]
        apply Submodule.smul_mem
        rw [Uf_eq_range]
        exact ⟨traceLM F, rfl⟩
      rw [← hut]
      exact Submodule.add_mem _ hu htU
    intro φ hzero
    have hmem := (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mpr hzero
    have hu := hcoann hmem
    rw [Uf_eq_range] at hu
    obtain ⟨τ, rfl⟩ := hu
    exact ⟨τ, fun _ => rfl⟩

/-- The trace-pair consequence with the word-space lemma supplied explicitly. -/
theorem paper_theoremB_consequence_of_word_space (hW : Statement_word_space.{u}) :
    Statement_theoremB_consequence.{u} :=
  paper_theoremB_consequence_of_theoremB (paper_theoremB_of_word_space hW)

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.apply_eq_zero_of_mem_Uf
#print axioms Zpd.FzpdM2.TheoremB.trace_evalMap
#print axioms Zpd.FzpdM2.TheoremB.proportional_of_common_nonzero_zero
#print axioms Zpd.FzpdM2.TheoremB.exists_good_zero
#print axioms Zpd.FzpdM2.TheoremB.paper_theoremB_consequence_of_theoremB
#print axioms Zpd.FzpdM2.TheoremB.paper_theoremB_consequence_of_word_space
