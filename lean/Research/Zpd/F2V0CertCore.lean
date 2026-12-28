import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2ExamplesF3Base
import Research.Zpd.FzpdM2ExamplesF4Lower

/-! # Binary restricted-rank certificates for scalar-blind quartics

This is the `ZMod 2` specialization of the universal-plus-restricted zero
certificate semantics.  The 175 universal tuples have one identity slot.  A
further `81 - rf` independent restricted zeros prove positivity.  Concrete
mask data belongs in separate modules; this file contains only semantics. -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.F2V0Negative

local notation "F2" => ZMod 2

/-- Four natural-number representatives used for matrix coordinates. -/
abbrev VecB := Fin 4 → Nat

/-- Binary addition on natural-number representatives. -/
def add2 (a b : Nat) : Nat := (a + b) % 2

/-- Binary multiplication on natural-number representatives. -/
def mul2 (a b : Nat) : Nat := (a * b) % 2

/-- The four binary coordinate vectors of the matrix units. -/
def basisVec2 : Fin 4 → (Fin 4 → Nat) :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Decode four natural-number representatives as a binary matrix. -/
def matOfVec2 (a : Fin 4 → Nat) : M2 F2
  | 0, 0 => (a 0 : F2)
  | 0, 1 => (a 1 : F2)
  | 1, 0 => (a 2 : F2)
  | 1, 1 => (a 3 : F2)

/-- Casting binary addition agrees with `ZMod 2` addition. -/
lemma cast_add2 (a b : Nat) : (add2 a b : F2) = (a : F2) + (b : F2) := by
  rw [add2, ZMod.natCast_mod, Nat.cast_add]

/-- Casting binary multiplication agrees with `ZMod 2` multiplication. -/
lemma cast_mul2 (a b : Nat) : (mul2 a b : F2) = (a : F2) * (b : F2) := by
  rw [mul2, ZMod.natCast_mod, Nat.cast_mul]

/-- The zero coded matrix decodes to zero. -/
lemma matOfVec2_zero : matOfVec2 (fun _ => 0) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Base-four digits of one of the 256 full coordinate monomials. -/
def digitU (q : Fin 256) (s : Fin 4) : Fin 4 :=
  ⟨(q.val / 4 ^ (3 - s.val)) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The `r`-th matrix-entry functional over `ZMod 2`. -/
noncomputable def entryLM2 (r : Fin 4) : M2 F2 →ₗ[F2] F2 where
  toFun X := coord4 X r
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The four entry-coordinate forms associated with a binary quartic. -/
noncomputable def ufBasis (α : P4c F2) (r : Fin 4) : WGen F2 4 :=
  (entryLM2 r).compMultilinearMap (evalMap (coeffP4 α))

/-- Evaluation pairing of binary forms and test tuples. -/
noncomputable def evalMat {k : Nat} (forms : Fin k → WGen F2 4)
    (points : Fin k → Fin 4 → M2 F2) : Matrix (Fin k) (Fin k) F2 :=
  fun i j => forms j (points i)

/-- Convert coordinates in `(I,E₀₁,E₁₀,E₁₁)` to row-major matrix entries. -/
def stdOfB (a : VecB) : VecB :=
  ![a 0, a 1, a 2, add2 (a 0) (a 3)]

/-- Decode coordinates in `(I,E₀₁,E₁₀,E₁₁)`. -/
def bmat (a : VecB) : M2 F2 := matOfVec2 (stdOfB a)

/-- The four coordinate matrices are the identity and three matrix units. -/
lemma bmat_basisVec2 (r : Fin 4) :
    bmat (basisVec2 r) = match r with
      | 0 => 1
      | 1 => Zpd.E 0 1
      | 2 => Zpd.E 1 0
      | _ => Zpd.E 1 1 := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    rfl

/-- Linear functionals dual to `(I,E₀₁,E₁₀,E₁₁)`. -/
noncomputable def bcoordLM (r : Fin 4) : M2 F2 →ₗ[F2] F2 :=
  match r with
  | 0 => entryLM2 0
  | 1 => entryLM2 1
  | 2 => entryLM2 2
  | _ => entryLM2 3 - entryLM2 0

/-- A coordinate functional reads the corresponding packed coordinate. -/
lemma bcoordLM_bmat (r : Fin 4) (x : VecB) :
    bcoordLM r (bmat x) = (x r : F2) := by
  fin_cases r <;>
    simp [bcoordLM, bmat, stdOfB, entryLM2, coord4,
      matOfVec2, cast_add2]

/-- The coordinate functionals and coordinate matrices are dual. -/
lemma bcoordLM_bmat_basis (r s : Fin 4) :
    bcoordLM r (bmat (basisVec2 s)) = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;>
    simp [bcoordLM, bmat_basisVec2, entryLM2, coord4,
      Zpd.E]

/-- Base-three digits of one of the 81 restricted coordinate monomials. -/
def digitW (q : Fin 81) (s : Fin 4) : Fin 3 :=
  ⟨(q.val / 3 ^ (3 - s.val)) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- A restricted coordinate monomial, using only the three nonidentity
coordinates in every slot. -/
noncomputable def wCoordForm (q : Fin 81) : WGen F2 4 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin 4) F2).compLinearMap
    (fun s => bcoordLM (digitW q s).succ)

/-- A general coordinate monomial in the four-dimensional coordinate basis. -/
noncomputable def uCoordForm (q : Fin 256) : WGen F2 4 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin 4) F2).compLinearMap
    (fun s => bcoordLM (digitU q s))

/-- Evaluation of a restricted coordinate monomial in packed coordinates. -/
def wCoordCode (q : Fin 81) (x : Fin 4 → VecB) : Nat :=
  mul2 (mul2 (mul2 (x 0 (digitW q 0).succ) (x 1 (digitW q 1).succ))
    (x 2 (digitW q 2).succ)) (x 3 (digitW q 3).succ)

/-- Evaluation of a general coordinate monomial in packed coordinates. -/
def uCoordCode (q : Fin 256) (x : Fin 4 → VecB) : Nat :=
  mul2 (mul2 (mul2 (x 0 (digitU q 0)) (x 1 (digitU q 1)))
    (x 2 (digitU q 2))) (x 3 (digitU q 3))

/-- Restricted coordinate evaluation agrees with packed arithmetic. -/
lemma wCoordForm_bmat (q : Fin 81) (x : Fin 4 → VecB) :
    wCoordForm q (fun s => bmat (x s)) = (wCoordCode q x : F2) := by
  rw [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  change bcoordLM (digitW q 0).succ (bmat (x 0)) *
      bcoordLM (digitW q 1).succ (bmat (x 1)) *
      bcoordLM (digitW q 2).succ (bmat (x 2)) *
      bcoordLM (digitW q 3).succ (bmat (x 3)) = _
  rw [bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat]
  simp only [wCoordCode, cast_mul2]

/-- General coordinate evaluation agrees with packed arithmetic. -/
lemma uCoordForm_bmat (q : Fin 256) (x : Fin 4 → VecB) :
    uCoordForm q (fun s => bmat (x s)) = (uCoordCode q x : F2) := by
  rw [uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]
  change bcoordLM (digitU q 0) (bmat (x 0)) *
      bcoordLM (digitU q 1) (bmat (x 1)) *
      bcoordLM (digitU q 2) (bmat (x 2)) *
      bcoordLM (digitU q 3) (bmat (x 3)) = _
  rw [bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat, bcoordLM_bmat]
  simp only [uCoordCode, cast_mul2]

/-- The base-four digit map is bijective. -/
lemma digitU_bijective : Function.Bijective (digitU : Fin 256 → Fin 4 → Fin 4) :=
  of_decide_eq_true rfl

/-- A universal coordinate zero tuple.  Its index contains a zero digit,
so at least one slot is the identity matrix. -/
abbrev UniversalIdx := {q : Fin 256 // ∃ s, digitU q s = 0}

/-- There are exactly `256 - 81 = 175` such indices. -/
lemma universalIdx_card : Fintype.card UniversalIdx = 175 :=
  of_decide_eq_true rfl

/-- Decode a universal index as a tuple of coordinate matrices. -/
def universalZ (q : UniversalIdx) : Fin 4 → M2 F2 :=
  fun s => bmat (basisVec2 (digitU q.1 s))

/-- The matching universal coordinate monomial. -/
noncomputable def universalForm (q : UniversalIdx) : WGen F2 4 :=
  uCoordForm q.1

/-- Every universal tuple is a zero of every scalar-blind quartic. -/
lemma universalZ_zero {α : P4c F2} (hα : MemV0 F2 α) (q : UniversalIdx) :
    eval4 α (universalZ q) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  have h := (Zpd.FZPDM2.V0F3.memV0_iff_eval_with_one α).mp hα s (universalZ q) (by
    change bmat (basisVec2 (digitU q.1 s)) = 1
    rw [hs, bmat_basisVec2]
    rfl)
  exact h

/-- Universal monomials pair with universal coordinate tuples by the
identity matrix. -/
lemma universalForm_universalZ (q p : UniversalIdx) :
    universalForm p (universalZ q) = if q = p then 1 else 0 := by
  change uCoordForm p.1 (fun s => bmat (basisVec2 (digitU q.1 s))) = _
  rw [uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  by_cases h : q = p
  · subst p
    simp only [if_pos rfl]
    apply Finset.prod_eq_one
    intro s _
    rw [bcoordLM_bmat_basis, if_pos rfl]
  · simp only [if_neg h]
    have hd : digitU q.1 ≠ digitU p.1 := by
      intro hd
      apply h
      apply Subtype.ext
      exact digitU_bijective.1 hd
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hd
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [bcoordLM_bmat_basis, if_neg (Ne.symm hs)]

/-- A restricted zero family is coded in the three nonidentity coordinates. -/
structure RestrictedZeros (N : ℕ) where
  code : Fin N → Fin 4 → VecB
  coord_zero : ∀ i s, code i s 0 = 0

/-- Decode a restricted zero family. -/
def RestrictedZeros.Z {N : ℕ} (Z : RestrictedZeros N) : Fin N → Fin 4 → M2 F2 :=
  fun i s => bmat (Z.code i s)

/-- Universal monomials vanish on every restricted tuple. -/
lemma universalForm_restrictedZ {N : ℕ} (Z : RestrictedZeros N)
    (q : UniversalIdx) (i : Fin N) :
    universalForm q (Z.Z i) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  rw [universalForm, uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  change bcoordLM (digitU q.1 s) (bmat (Z.code i s)) = 0
  rw [bcoordLM_bmat, hs, Z.coord_zero]
  rfl

/-- A restricted coordinate monomial vanishes on a universal tuple. -/
lemma wCoordForm_universalZ (r : Fin 81) (q : UniversalIdx) :
    wCoordForm r (universalZ q) = 0 := by
  obtain ⟨s, hs⟩ := q.2
  change wCoordForm r (fun s => bmat (basisVec2 (digitU q.1 s))) = 0
  rw [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  rw [bcoordLM_bmat_basis, hs]
  have hne : (digitW r s).succ ≠ 0 := Fin.succ_ne_zero _
  rw [if_neg hne]

/-- Linear independence of evaluation vectors from an explicit left-inverse
pairing with test forms. -/
lemma linearIndependent_evAt_of_leftInverse {N : ℕ}
    (Z : Fin N → Fin 4 → M2 F2) (ψ : Fin N → WGen F2 4)
    (L : Matrix (Fin N) (Fin N) F2)
    (hL : L * (evalMat ψ Z)ᵀ = 1) :
    LinearIndependent F2 (fun i => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hBv : (evalMat ψ Z)ᵀ *ᵥ g = 0 := by
    ext i
    have hi : (∑ j, g j • evAt (Z j)) (ψ i) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F2 (WGen F2 4) => Φ (ψ i)) hg
    simpa [evAt_apply, evalMat, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hleft := congrArg (fun v : Fin N → F2 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * (evalMat ψ Z)ᵀ) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L ((evalMat ψ Z)ᵀ)).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- The lower-rank bound accepts any finite index type. -/
lemma finrank_Ef_ge_of_independent' {ι : Type*} [Fintype ι]
    (α : P4c F2) (Z : ι → Fin 4 → M2 F2)
    (hzero : ∀ i, evalMap (coeffP4 α) (Z i) = 0)
    (hli : LinearIndependent F2 (fun i => evAt (Z i))) :
    Fintype.card ι ≤ finrank F2 (Ef (coeffP4 α)) := by
  have hspan : finrank F2 (Submodule.span F2 (Set.range (fun i => evAt (Z i)))) =
      Fintype.card ι := by
    rw [finrank_span_eq_card hli]
  have hle : Submodule.span F2 (Set.range (fun i => evAt (Z i))) ≤
      Ef (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨Z i, hzero i⟩, rfl⟩
  rw [← hspan]
  exact Submodule.finrank_mono hle

/-- A witness outside `U_f` refutes `f`-zpd directly. -/
lemma not_isFZPD4_of_zeroPreserving_not_mem {α : P4c F2} {φ : WGen F2 4}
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
lemma Uf_le_span_ufBasis (α : P4c F2) :
    Uf (coeffP4 α) ≤ Submodule.span F2 (Set.range (ufBasis α)) := by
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
lemma not_mem_Uf_of_snoc_independent {N : ℕ} {α : P4c F2}
    (b : Fin N → WGen F2 4) (φ : WGen F2 4)
    (hU : Uf (coeffP4 α) ≤ Submodule.span F2 (Set.range b))
    (hli : LinearIndependent F2 (Fin.snoc b φ)) :
    φ ∉ Uf (coeffP4 α) := by
  intro hφ
  exact (linearIndependent_finSnoc.mp hli).2 (hU hφ)


/-- A lower-bound certificate for rank is also a proof of `f`-zpd, since
`E_f` is always contained in the dual annihilator of `U_f`. -/
lemma isFZPDGen_of_finrank_ge {m : ℕ} (f : Equiv.Perm (Fin m) → F2)
    (h : 4 ^ m - rf f ≤ finrank F2 (Ef f)) : IsFZPDGen f := by
  apply (isFZPDGen_iff_finrank_Ef f).mpr
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Uf f)
  have hdual : finrank F2 (WGen F2 m) = 4 ^ m := finrank_WGen m
  rw [hdual] at hsum
  have htarget : finrank F2 (Uf f).dualAnnihilator = 4 ^ m - rf f := by
    have hsum' := hsum
    rw [add_comm] at hsum'
    have heq := Nat.eq_sub_of_add_eq hsum'
    rw [← rf_eq_finrank_Uf f] at heq
    exact heq
  apply le_antisymm
  · rw [← htarget]
    exact Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf f)
  · exact h

/-- Data for an independent family of restricted zero tuples. -/
structure RestrictedRankCert (N : ℕ) where
  Z : RestrictedZeros N
  pivot : Fin N → Fin 81
  L : Matrix (Fin N) (Fin N) F2
  pair : L * (fun i j => wCoordForm (pivot j) (Z.Z i))ᵀ = 1

/-- The monomial pairing matrix of a restricted rank certificate. -/
noncomputable def RestrictedRankCert.B {N : ℕ} (C : RestrictedRankCert N) :
    Matrix (Fin N) (Fin N) F2 :=
  fun i j => wCoordForm (C.pivot j) (C.Z.Z i)

/-- Linear combinations of restricted monomials supplied by the certificate. -/
noncomputable def RestrictedRankCert.test {N : ℕ} (C : RestrictedRankCert N) :
    Fin N → WGen F2 4 :=
  fun j => ∑ k, C.L j k • wCoordForm (C.pivot k)

/-- The transpose evaluation matrix is exactly `L · Bᵀ`. -/
lemma RestrictedRankCert.evalMat_transpose {N : ℕ} (C : RestrictedRankCert N) :
    (evalMat C.test C.Z.Z)ᵀ = C.L * C.Bᵀ := by
  ext i j
  simp only [evalMat, Matrix.transpose_apply, Matrix.mul_apply,
    RestrictedRankCert.test, RestrictedRankCert.B,
    MultilinearMap.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- The certified restricted zero evaluations are independent. -/
lemma RestrictedRankCert.independent {N : ℕ} (C : RestrictedRankCert N) :
    LinearIndependent F2 (fun i => evAt (C.Z.Z i)) := by
  apply linearIndependent_evAt_of_leftInverse C.Z.Z C.test 1
  rw [C.evalMat_transpose]
  have hp : C.L * C.Bᵀ = 1 := C.pair
  rw [hp, Matrix.mul_one]

/-- Restricted test forms vanish on every universal coordinate tuple. -/
lemma RestrictedRankCert.test_universalZ {N : ℕ} (C : RestrictedRankCert N)
    (j : Fin N) (q : UniversalIdx) : C.test j (universalZ q) = 0 := by
  simp only [RestrictedRankCert.test, MultilinearMap.sum_apply,
    _root_.smul_apply, wCoordForm_universalZ, smul_zero]
  exact Finset.sum_const_zero

/-- Evaluation pairing for an arbitrary finite index type. -/
def pairMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : ι → Fin 4 → M2 F2) (ψ : ι → WGen F2 4) : Matrix ι ι F2 :=
  fun i j => ψ i (Z j)

/-- A left inverse of `pairMat` proves linear independence over any finite
index type. -/
lemma linearIndependent_evAt_of_pairMat_leftInverse {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Z : ι → Fin 4 → M2 F2) (ψ : ι → WGen F2 4)
    (L : Matrix ι ι F2) (hL : L * pairMat Z ψ = 1) :
    LinearIndependent F2 (fun i => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hBv : pairMat Z ψ *ᵥ g = 0 := by
    ext i
    have hi : (∑ j, g j • evAt (Z j)) (ψ i) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F2 (WGen F2 4) => Φ (ψ i)) hg
    simpa [evAt_apply, pairMat, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hleft := congrArg (fun v : ι → F2 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * pairMat Z ψ) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L (pairMat Z ψ)).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- The full zero family: 175 universal tuples followed by the restricted
certificate family. -/
def fullZ {N : ℕ} (C : RestrictedRankCert N) :
    UniversalIdx ⊕ Fin N → Fin 4 → M2 F2 :=
  Sum.elim universalZ C.Z.Z

/-- The matching two-block test family. -/
noncomputable def fullTest {N : ℕ} (C : RestrictedRankCert N) :
    UniversalIdx ⊕ Fin N → WGen F2 4 :=
  Sum.elim universalForm C.test

/-- The full evaluation matrix is the identity. -/
lemma fullTest_evalMat_transpose {N : ℕ} (C : RestrictedRankCert N) :
    pairMat (fullZ C) (fullTest C) = 1 := by
  apply Matrix.ext
  intro a b
  rcases a with q | j <;> rcases b with p | i
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, universalForm_universalZ, Matrix.one_apply, Sum.inl.injEq]
    by_cases h : p = q
    · subst p
      simp only [if_pos rfl]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, Sum.elim_inr, universalForm_restrictedZ,
      Matrix.one_apply, zero_apply]
    have hne : (Sum.inl q : UniversalIdx ⊕ Fin N) ≠ Sum.inr i := by
      intro h
      cases h
    rw [if_neg hne]
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, Sum.elim_inr, RestrictedRankCert.test_universalZ,
      Matrix.one_apply, zero_apply]
    have hne : (Sum.inr j : UniversalIdx ⊕ Fin N) ≠ Sum.inl p := by
      intro h
      cases h
    rw [if_neg hne]
  · have hp : C.L * C.Bᵀ = 1 := C.pair
    have heq : (evalMat C.test C.Z.Z)ᵀ = 1 := C.evalMat_transpose.trans hp
    have h := congrFun (congrFun heq j) i
    simpa only [pairMat, evalMat, Matrix.transpose_apply, fullTest, fullZ,
      Sum.elim_inr, Matrix.one_apply, Sum.inr.injEq] using h

/-- The union of the universal and restricted zero evaluations is independent. -/
lemma fullZ_independent {N : ℕ} (C : RestrictedRankCert N) :
    LinearIndependent F2 (fun i => evAt (fullZ C i)) := by
  apply linearIndependent_evAt_of_pairMat_leftInverse (fullZ C) (fullTest C) 1
  rw [fullTest_evalMat_transpose C, Matrix.mul_one]

/-- A restricted rank-77 certificate and `r_f = 4` prove positivity of a
scalar-blind quartic. -/
theorem isFZPD4_of_restrictedRank77 {α : P4c F2} (hα : MemV0 F2 α)
    (C : RestrictedRankCert 77)
    (hzero : ∀ i, eval4 α (C.Z.Z i) = 0)
    (hrf : rf (coeffP4 α) = 4) : IsFZPD4 α := by
  have hfullzero : ∀ i, evalMap (coeffP4 α) (fullZ C i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    rcases i with q | j
    · exact universalZ_zero hα q
    · exact hzero j
  have hlower := finrank_Ef_ge_of_independent' α (fullZ C) hfullzero (fullZ_independent C)
  have hcard : Fintype.card (UniversalIdx ⊕ Fin 77) = 252 := by
    rw [Fintype.card_sum, universalIdx_card, Fintype.card_fin]
  rw [hcard] at hlower
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply isFZPDGen_of_finrank_ge
  have htarget : 4 ^ 4 - rf (coeffP4 α) = 252 := by
    rw [hrf]
    exact of_decide_eq_true rfl
  rw [htarget]
  exact hlower


/-- Build a restricted rank certificate from its packed monomial pairing. -/
def mkRestrictedRankCert {N : ℕ} (Z : RestrictedZeros N)
    (pivot : Fin N → Fin 81) (L : Matrix (Fin N) (Fin N) F2)
    (pair : L * (fun i j => (wCoordCode (pivot j) (Z.code i) : F2))ᵀ = 1) :
    RestrictedRankCert N where
  Z := Z
  pivot := pivot
  L := L
  pair := by
    change L * (fun i j => wCoordForm (pivot j) (fun s => bmat (Z.code i s)))ᵀ = 1
    apply Matrix.ext
    intro i j
    have h := congrFun (congrFun pair i) j
    simpa only [Matrix.mul_apply, Matrix.transpose, RestrictedZeros.Z,
      wCoordForm_bmat] using h

/-- A restricted rank certificate of size `N = 81 - r_f` proves positivity. -/
theorem isFZPD4_of_restrictedRank {N : ℕ} {α : P4c F2} (hα : MemV0 F2 α)
    (C : RestrictedRankCert N) (hzero : ∀ i, eval4 α (C.Z.Z i) = 0)
    (hcard : 175 + N = 4 ^ 4 - rf (coeffP4 α)) : IsFZPD4 α := by
  have hfullzero : ∀ i, evalMap (coeffP4 α) (fullZ C i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    rcases i with q | j
    · exact universalZ_zero hα q
    · exact hzero j
  have hlower := finrank_Ef_ge_of_independent' α (fullZ C) hfullzero (fullZ_independent C)
  have hcard' : Fintype.card (UniversalIdx ⊕ Fin N) = 4 ^ 4 - rf (coeffP4 α) := by
    rw [Fintype.card_sum, universalIdx_card, Fintype.card_fin]
    exact hcard
  rw [hcard'] at hlower
  exact (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
    (isFZPDGen_of_finrank_ge (coeffP4 α) hlower)



def zeroVecB : VecB := ![0, 0, 0, 0]

/-- The coded matrix addition. -/
def addVec2 (a b : VecB) : VecB :=
  ![add2 (a 0) (b 0), add2 (a 1) (b 1), add2 (a 2) (b 2), add2 (a 3) (b 3)]

/-- Multiplication of every entry by a coded scalar. -/
def smulVec2 (c : Nat) (a : VecB) : VecB :=
  ![mul2 c (a 0), mul2 c (a 1), mul2 c (a 2), mul2 c (a 3)]

/-- Multiplication of two coded `2 × 2` matrices. -/
def mmVec2 (a b : VecB) : VecB :=
  ![add2 (mul2 (a 0) (b 0)) (mul2 (a 1) (b 2)),
    add2 (mul2 (a 0) (b 1)) (mul2 (a 1) (b 3)),
    add2 (mul2 (a 2) (b 0)) (mul2 (a 3) (b 2)),
    add2 (mul2 (a 2) (b 1)) (mul2 (a 3) (b 3))]

/-- The word `j` evaluated on four coded matrices. -/
def wordVec2 (j : Fin 24) (x : Fin 4 → VecB) : VecB :=
  mmVec2 (mmVec2 (mmVec2 (x (Zpd.M2Deg4.w4 j 0)) (x (Zpd.M2Deg4.w4 j 1)))
    (x (Zpd.M2Deg4.w4 j 2))) (x (Zpd.M2Deg4.w4 j 3))

/-- A scaled word, with a lazily reducing zero-coefficient branch.  The branch
is important for kernel checks of sparse quartics: no matrix word is evaluated
when its coefficient is zero. -/
def termVec2 (c : Nat) (a : VecB) : VecB := if c = 0 then zeroVecB else smulVec2 c a

/-- A quartic form evaluated by packed natural-number arithmetic. -/
def evalVec2 (α : Fin 24 → Nat) (x : Fin 4 → VecB) : VecB :=
  addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (addVec2 (termVec2 (α 0) (wordVec2 0 x)) (termVec2 (α 1) (wordVec2 1 x))) (termVec2 (α 2) (wordVec2 2 x))) (termVec2 (α 3) (wordVec2 3 x))) (termVec2 (α 4) (wordVec2 4 x))) (termVec2 (α 5) (wordVec2 5 x))) (termVec2 (α 6) (wordVec2 6 x))) (termVec2 (α 7) (wordVec2 7 x))) (termVec2 (α 8) (wordVec2 8 x))) (termVec2 (α 9) (wordVec2 9 x))) (termVec2 (α 10) (wordVec2 10 x))) (termVec2 (α 11) (wordVec2 11 x))) (termVec2 (α 12) (wordVec2 12 x))) (termVec2 (α 13) (wordVec2 13 x))) (termVec2 (α 14) (wordVec2 14 x))) (termVec2 (α 15) (wordVec2 15 x))) (termVec2 (α 16) (wordVec2 16 x))) (termVec2 (α 17) (wordVec2 17 x))) (termVec2 (α 18) (wordVec2 18 x))) (termVec2 (α 19) (wordVec2 19 x))) (termVec2 (α 20) (wordVec2 20 x))) (termVec2 (α 21) (wordVec2 21 x))) (termVec2 (α 22) (wordVec2 22 x))) (termVec2 (α 23) (wordVec2 23 x))

/-- The zero coded matrix decodes to zero. -/
lemma matOfVec2_zeroVecB : matOfVec2 zeroVecB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Decoding respects matrix addition. -/
lemma matOfVec2_addVec2 (a b : VecB) :
    matOfVec2 (addVec2 a b) = matOfVec2 a + matOfVec2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact cast_add2 _ _

/-- Decoding respects scalar multiplication by a coded scalar. -/
lemma matOfVec2_smulVec2 (c : Nat) (a : VecB) :
    matOfVec2 (smulVec2 c a) = (c : F2) • matOfVec2 a := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact cast_mul2 _ _

/-- Decoding respects matrix multiplication. -/
lemma matOfVec2_mmVec2 (a b : VecB) :
    matOfVec2 (mmVec2 a b) = matOfVec2 a * matOfVec2 b := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change (add2 (mul2 (a 0) (b 0)) (mul2 (a 1) (b 2)) : F2) =
      (a 0 : F2) * (b 0) + (a 1) * (b 2)
    rw [cast_add2, cast_mul2, cast_mul2]
  · change (add2 (mul2 (a 0) (b 1)) (mul2 (a 1) (b 3)) : F2) =
      (a 0 : F2) * (b 1) + (a 1) * (b 3)
    rw [cast_add2, cast_mul2, cast_mul2]
  · change (add2 (mul2 (a 2) (b 0)) (mul2 (a 3) (b 2)) : F2) =
      (a 2 : F2) * (b 0) + (a 3) * (b 2)
    rw [cast_add2, cast_mul2, cast_mul2]
  · change (add2 (mul2 (a 2) (b 1)) (mul2 (a 3) (b 3)) : F2) =
      (a 2 : F2) * (b 1) + (a 3) * (b 3)
    rw [cast_add2, cast_mul2, cast_mul2]

/-- Decoding respects evaluation of a permutation word. -/
lemma matOfVec2_wordVec2 (j : Fin 24) (x : Fin 4 → VecB) :
    matOfVec2 (wordVec2 j x) = Zpd.M2Deg4.word4 j (fun s => matOfVec2 (x s)) := by
  simp only [wordVec2, Zpd.M2Deg4.word4, matOfVec2_mmVec2]

/-- Decoding a lazily scaled word agrees with scalar multiplication. -/
lemma matOfVec2_termVec2 (c : Nat) (a : VecB) :
    matOfVec2 (termVec2 c a) = (c : F2) • matOfVec2 a := by
  unfold termVec2
  split_ifs with h
  · subst c
    rw [matOfVec2_zeroVecB]
    simp only [Nat.cast_zero, zero_smul]
  · exact matOfVec2_smulVec2 c a

/-- Decoding respects full quartic evaluation. -/
lemma matOfVec2_evalVec2 {α : P4c F2} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F2) = α j) (x : Fin 4 → VecB) :
    matOfVec2 (evalVec2 ac x) = eval4 α (fun s => matOfVec2 (x s)) := by
  simp only [evalVec2, eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24,
    matOfVec2_addVec2, matOfVec2_termVec2, matOfVec2_wordVec2, hac]

/-- The coded matrix units decode to the basis used by `M4`. -/
lemma matOfVec2_basisVec2 (r : Fin 4) : matOfVec2 (basisVec2 r) = basisMat4 r := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl


/-- Decode a coded zero-tuple identity into the semantic `eval4` statement. -/
lemma eval4_bmat_eq_zero_of_evalVec2 {α : P4c F2} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F2) = α j) {x : Fin 4 → VecB}
    (hx : evalVec2 ac (fun s => stdOfB (x s)) = zeroVecB) :
    eval4 α (fun s => bmat (x s)) = 0 := by
  have h := matOfVec2_evalVec2 ac hac (fun s => stdOfB (x s))
  rw [hx] at h
  change matOfVec2 zeroVecB = eval4 α (fun s => bmat (x s)) at h
  rw [matOfVec2_zeroVecB] at h
  exact h.symm


end Zpd.FzpdM2.F2V0Negative
