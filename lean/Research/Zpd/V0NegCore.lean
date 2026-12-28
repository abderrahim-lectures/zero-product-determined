import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2ExamplesF3Base

/-!
# Coordinate certificates for the negative `V₀/F₃` orbit census

The basis `(I,E₀₁,E₁₀,E₁₁)` makes the scalar-blind coordinate hyperplane
particularly visible.  This file contains the generic soundness arguments;
concrete finite tables are separate artifacts.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Convert coordinates in `(I,E₀₁,E₁₀,E₁₁)` to row-major matrix entries. -/
def stdOfB (a : Vec3) : Vec3 :=
  ![a 0, a 1, a 2, add3 (a 0) (a 3)]

/-- Decode coordinates in `(I,E₀₁,E₁₀,E₁₁)`. -/
def bmat (a : Vec3) : M2 F3 := matOfVec (stdOfB a)

/-- The four coordinate matrices are the identity and three matrix units. -/
lemma bmat_basisVec (r : Fin 4) :
    bmat (basisVec r) = match r with
      | 0 => 1
      | 1 => Zpd.E 0 1
      | 2 => Zpd.E 1 0
      | _ => Zpd.E 1 1 := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    rfl

/-- Linear functionals dual to `(I,E₀₁,E₁₀,E₁₁)`. -/
noncomputable def bcoordLM (r : Fin 4) : M2 F3 →ₗ[F3] F3 :=
  match r with
  | 0 => coordForm.entryLM 0
  | 1 => coordForm.entryLM 1
  | 2 => coordForm.entryLM 2
  | _ => coordForm.entryLM 3 - coordForm.entryLM 0

/-- A coordinate functional reads the corresponding packed coordinate. -/
lemma bcoordLM_bmat (r : Fin 4) (x : Vec3) :
    bcoordLM r (bmat x) = (x r : F3) := by
  fin_cases r <;>
    simp [bcoordLM, bmat, stdOfB, coordForm.entryLM, coord4,
      matOfVec, cast_add3]

/-- The coordinate functionals and coordinate matrices are dual. -/
lemma bcoordLM_bmat_basis (r s : Fin 4) :
    bcoordLM r (bmat (basisVec s)) = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;>
    simp [bcoordLM, bmat_basisVec, coordForm.entryLM, coord4,
      Zpd.E]

/-- Base-three digits of one of the 81 restricted coordinate monomials. -/
def digit3 (q : Fin 81) (s : Fin 4) : Fin 3 :=
  ⟨(q.val / 3 ^ (3 - s.val)) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- A restricted coordinate monomial, using only the three nonidentity
coordinates in every slot. -/
noncomputable def wCoordForm (q : Fin 81) : WGen F3 4 :=
  (MultilinearMap.mkPiAlgebra F3 (Fin 4) F3).compLinearMap
    (fun s => bcoordLM (digit3 q s).succ)

/-- A general coordinate monomial in the four-dimensional coordinate basis. -/
noncomputable def uCoordForm (q : Fin 256) : WGen F3 4 :=
  (MultilinearMap.mkPiAlgebra F3 (Fin 4) F3).compLinearMap
    (fun s => bcoordLM (digit4 q s))

/-- Evaluation of a restricted coordinate monomial in packed coordinates. -/
def wCoordCode (q : Fin 81) (x : Fin 4 → Vec3) : Nat :=
  mul3 (mul3 (mul3 (x 0 (digit3 q 0).succ) (x 1 (digit3 q 1).succ))
    (x 2 (digit3 q 2).succ)) (x 3 (digit3 q 3).succ)

/-- Evaluation of a general coordinate monomial in packed coordinates. -/
def uCoordCode (q : Fin 256) (x : Fin 4 → Vec3) : Nat :=
  mul3 (mul3 (mul3 (x 0 (digit4 q 0)) (x 1 (digit4 q 1)))
    (x 2 (digit4 q 2))) (x 3 (digit4 q 3))

/-- Restricted coordinate evaluation agrees with packed arithmetic. -/
lemma wCoordForm_bmat (q : Fin 81) (x : Fin 4 → Vec3) :
    wCoordForm q (fun s => bmat (x s)) = (wCoordCode q x : F3) := by
  rw [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  change bcoordLM (digit3 q 0).succ (bmat (x 0)) *
      bcoordLM (digit3 q 1).succ (bmat (x 1)) *
      bcoordLM (digit3 q 2).succ (bmat (x 2)) *
      bcoordLM (digit3 q 3).succ (bmat (x 3)) = _
  rw [bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat]
  simp only [wCoordCode, cast_mul3]

/-- General coordinate evaluation agrees with packed arithmetic. -/
lemma uCoordForm_bmat (q : Fin 256) (x : Fin 4 → Vec3) :
    uCoordForm q (fun s => bmat (x s)) = (uCoordCode q x : F3) := by
  rw [uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  change bcoordLM (digit4 q 0) (bmat (x 0)) *
      bcoordLM (digit4 q 1) (bmat (x 1)) *
      bcoordLM (digit4 q 2) (bmat (x 2)) *
      bcoordLM (digit4 q 3) (bmat (x 3)) = _
  rw [bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat]
  simp only [uCoordCode, cast_mul3]

/-- The base-four digit map is bijective. -/
lemma digit4_bijective : Function.Bijective (digit4 : Fin 256 → Fin 4 → Fin 4) :=
  of_decide_eq_true rfl

/-- A universal coordinate zero tuple.  Its index contains a zero digit,
so at least one slot is the identity matrix. -/
abbrev UniversalIdx := {q : Fin 256 // ∃ s, digit4 q s = 0}

/-- There are exactly `256 - 81 = 175` such indices. -/
lemma universalIdx_card : Fintype.card UniversalIdx = 175 :=
  of_decide_eq_true rfl

/-- Decode a universal index as a tuple of coordinate matrices. -/
def universalZ (q : UniversalIdx) : Fin 4 → M2 F3 :=
  fun s => bmat (basisVec (digit4 q.1 s))

/-- The matching universal coordinate monomial. -/
noncomputable def universalForm (q : UniversalIdx) : WGen F3 4 :=
  uCoordForm q.1

/-- Every universal tuple is a zero of every scalar-blind quartic. -/
lemma universalZ_zero {α : P4c F3} (hα : MemV0 F3 α) (q : UniversalIdx) :
    eval4 α (universalZ q) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  have h := (Zpd.FZPDM2.V0F3.memV0_iff_eval_with_one α).mp hα s (universalZ q) (by
    change bmat (basisVec (digit4 q.1 s)) = 1
    rw [hs, bmat_basisVec]
    rfl)
  exact h

/-- Universal monomials pair with universal coordinate tuples by the
identity matrix. -/
lemma universalForm_universalZ (q p : UniversalIdx) :
    universalForm p (universalZ q) = if q = p then 1 else 0 := by
  change uCoordForm p.1 (fun s => bmat (basisVec (digit4 q.1 s))) = _
  rw [uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  by_cases h : q = p
  · subst p
    simp only [if_pos rfl]
    apply Finset.prod_eq_one
    intro s _
    rw [bcoordLM_bmat_basis, if_pos rfl]
  · simp only [if_neg h]
    have hd : digit4 q.1 ≠ digit4 p.1 := by
      intro hd
      apply h
      apply Subtype.ext
      exact digit4_bijective.1 hd
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hd
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [bcoordLM_bmat_basis, if_neg (Ne.symm hs)]

/-- A restricted zero family is coded in the three nonidentity coordinates. -/
structure RestrictedZeros (N : ℕ) where
  code : Fin N → Fin 4 → Vec3
  coord_zero : ∀ i s, code i s 0 = 0

/-- Decode a restricted zero family. -/
def RestrictedZeros.Z {N : ℕ} (Z : RestrictedZeros N) : Fin N → Fin 4 → M2 F3 :=
  fun i s => bmat (Z.code i s)

/-- Universal monomials vanish on every restricted tuple. -/
lemma universalForm_restrictedZ {N : ℕ} (Z : RestrictedZeros N)
    (q : UniversalIdx) (i : Fin N) :
    universalForm q (Z.Z i) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  rw [universalForm, uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  change bcoordLM (digit4 q.1 s) (bmat (Z.code i s)) = 0
  rw [bcoordLM_bmat, hs, Z.coord_zero]
  rfl

/-- A restricted coordinate monomial vanishes on a universal tuple. -/
lemma wCoordForm_universalZ (r : Fin 81) (q : UniversalIdx) :
    wCoordForm r (universalZ q) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  change wCoordForm r (fun s => bmat (basisVec (digit4 q.1 s))) = 0
  rw [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  rw [bcoordLM_bmat_basis, hs]
  have hne : (digit3 r s).succ ≠ 0 := Fin.succ_ne_zero _
  rw [if_neg hne]

/-- Linear independence of evaluation vectors from an explicit left-inverse
pairing with test forms. -/
lemma linearIndependent_evAt_of_leftInverse {N : ℕ}
    (Z : Fin N → Fin 4 → M2 F3) (ψ : Fin N → WGen F3 4)
    (L : Matrix (Fin N) (Fin N) F3)
    (hL : L * (evalMat ψ Z)ᵀ = 1) :
    LinearIndependent F3 (fun i => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hBv : (evalMat ψ Z)ᵀ *ᵥ g = 0 := by
    ext i
    have hi : (∑ j, g j • evAt (Z j)) (ψ i) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F3 (WGen F3 4) => Φ (ψ i)) hg
    simpa [evAt_apply, evalMat, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hleft := congrArg (fun v : Fin N → F3 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * (evalMat ψ Z)ᵀ) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L ((evalMat ψ Z)ᵀ)).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- The lower-rank bound accepts any finite index type. -/
lemma finrank_Ef_ge_of_independent' {ι : Type*} [Fintype ι]
    (α : P4c F3) (Z : ι → Fin 4 → M2 F3)
    (hzero : ∀ i, evalMap (coeffP4 α) (Z i) = 0)
    (hli : LinearIndependent F3 (fun i => evAt (Z i))) :
    Fintype.card ι ≤ finrank F3 (Ef (coeffP4 α)) := by
  have hspan : finrank F3 (Submodule.span F3 (Set.range (fun i => evAt (Z i)))) =
      Fintype.card ι := by
    rw [finrank_span_eq_card hli]
  have hle : Submodule.span F3 (Set.range (fun i => evAt (Z i))) ≤
      Ef (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨Z i, hzero i⟩, rfl⟩
  rw [← hspan]
  exact Submodule.finrank_mono hle

/-- A witness outside `U_f` refutes `f`-zpd directly. -/
lemma not_isFZPD4_of_zeroPreserving_not_mem {α : P4c F3} {φ : WGen F3 4}
    (hzero : ∀ x, eval4 α x = 0 → φ x = 0)
    (hnot : φ ∉ Uf (coeffP4 α)) : ¬ IsFZPD4 α := by
  intro hf
  apply hnot
  have hgen := (isFZPD4_iff_isFZPDGen_coeffP4 α).mp hf
  have hzero' : ∀ x, evalMap (coeffP4 α) x = 0 → φ x = 0 := by
    intro x hx
    apply hzero x
    rw [eval4_eq_evalP4, ← evalMap_coeffP4_apply]
    exact hx
  obtain ⟨τ, hτ⟩ := hgen φ hzero'
  apply Submodule.subset_span
  refine ⟨τ, ?_⟩
  apply MultilinearMap.ext
  intro x
  exact (hτ x).symm

/-- The four entry-coordinate forms span `U_f`. -/
lemma Uf_le_span_ufBasis (α : P4c F3) :
    Uf (coeffP4 α) ≤ Submodule.span F3 (Set.range (ufBasis α)) := by
  rw [Uf_eq_range]
  rintro φ ⟨τ, rfl⟩
  have heq : ufMap (coeffP4 α) τ =
      ∑ r : Fin 4, τ (basisMat4 r) • ufBasis α r := by
    apply MultilinearMap.ext
    intro x
    have hd := basis4_decomp (evalMap (coeffP4 α) x)
    rw [ufMap_apply, hd, map_sum]
    simp only [ufBasis, LinearMap.compMultilinearMap_apply,
      MultilinearMap.sum_apply, _root_.smul_apply, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
    rfl
  rw [heq]
  apply Submodule.sum_mem
  intro r _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Independence of a generating family followed by a witness proves that
the witness is outside `U_f`. -/
lemma not_mem_Uf_of_snoc_independent {N : ℕ} {α : P4c F3}
    (b : Fin N → WGen F3 4) (φ : WGen F3 4)
    (hU : Uf (coeffP4 α) ≤ Submodule.span F3 (Set.range b))
    (hli : LinearIndependent F3 (Fin.snoc b φ)) :
    φ ∉ Uf (coeffP4 α) := by
  intro hφ
  exact (linearIndependent_finSnoc.mp hli).2 (hU hφ)

end Zpd.FzpdM2.ExamplesF3.V0Negative
