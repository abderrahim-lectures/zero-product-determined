import Research.Zpd.FzpdM2Char3Coord
import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2G3Invariance

/-!
# Generic kernel for the `F₃` rank-four census certificates

A `RepCert` contains 18 additional zero triples, 60 selected pure
coordinates, and a 60-by-60 left inverse.  Together with the 42 shared
universal-zero triples from `Char3Semantics`, these data prove independence
of 60 zero evaluations and hence positivity by the rank criterion.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2

/-- A coded triple of four-entry matrices over `F₃`. -/
abbrev Trip3 := Fin 3 → Fin 4 → Nat

/-- The coefficient vector associated with six natural-number codes. -/
def αof (ac : Fin 6 → Nat) : P3c (ZMod 3) := fun i => (ac i : ZMod 3)

/-- The data and nondegeneracy proofs for one rank-four orbit representative. -/
structure RepCert where
  αcode : Fin 6 → Nat
  extraData : Fin 18 → Trip3
  colData : Fin 60 → Fin 64
  leftData : Fin 60 → Fin 60 → Nat
  hne : αof αcode ≠ 0
  hT : ¬ (Cplus (αof αcode) = 0 ∧ Cminus (αof αcode) = 0)

/-- A recursive natural-number sum with the same elimination order as `sumCP`. -/
def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n (fun i => f i.castSucc) + f (Fin.last n)

/-- The recursive natural sum agrees with the usual finite sum. -/
lemma sumNat_eq_sum (n : Nat) (f : Fin n → Nat) :
    sumNat n f = ∑ k, f k := by
  -- Both recursions remove the last index.
  induction n with
  | zero => exact rfl
  | succ n ih => rw [sumNat, Fin.sum_univ_castSucc, ih]

/-- A pure-tensor coordinate computed with modular natural arithmetic. -/
def pureData (z : Trip3) (q : Fin 64) : Nat :=
  (z 0 (entryIndex q 0) * z 1 (entryIndex q 1) * z 2 (entryIndex q 2)) % 3

/-- Evaluation of a coded coefficient vector on a coded triple. -/
def eval3Data (ac : Fin 6 → Nat) (z : Trip3) (k : Fin 4) : Nat :=
  (sumNat 6 (fun j => ac j * wordVec (wpat (lexInv3 j)) z k)) % 3

/-- All 60 coded points: the 42 shared base triples and 18 new triples. -/
def pointData (c : RepCert) : Fin 60 → Trip3 :=
  @Fin.addCases 42 18 (fun _ => Trip3)
    (fun b : Fin 42 => newNatTriple b) (fun i : Fin 18 => c.extraData i)

/-- The ordinary matrix triple associated with a coded certificate point. -/
noncomputable def pointF (c : RepCert) (i : Fin 60) : Fin 3 → M2 (ZMod 3) :=
  tripleF (pointData c i)

/-- The coordinate test form associated with a selected column. -/
noncomputable def formData (c : RepCert) (i : Fin 60) : WGen (ZMod 3) 3 :=
  coordMul (qProd (c.colData i))

/-- The coded pairing of test form `i` with point `j`. -/
def pairData (c : RepCert) (i j : Fin 60) : Nat :=
  pureData (pointData c j) (c.colData i)

/-- Kernel check that every additional point is a zero of the representative. -/
def zeroCheck (c : RepCert) : Bool :=
  allFin 18 fun i => allFin 4 fun k =>
    decide (eval3Data c.αcode (c.extraData i) k = 0)

/-- Kernel check that the exported left inverse times the pairing is one. -/
def leftCheck (c : RepCert) : Bool :=
  allFin 60 fun i => allFin 60 fun j =>
    decide ((sumNat 60 (fun k => c.leftData i k * pairData c k j)) % 3 =
      if i = j then 1 else 0)

/-- Coded pure-tensor evaluation agrees with `coordMul`. -/
lemma pureData_eq_coordMul (z : Trip3) (q : Fin 64) :
    coordMul (F := ZMod 3) (qProd q) (tripleF z) = (pureData z q : ZMod 3) := by
  simp only [coordMul_apply, qProd, coeffLM_apply, tripleF_apply,
    matOfVec_entry, pureData, natCast_mod_three, Nat.cast_mul]

/-- The coded word product agrees with the actual word map. -/
lemma wordEval_eq_coded (z : Trip3) (j : Fin 6) :
    Zpd.wordEval (ZMod 3) (Zpd.w (lexInv3 j)) (tripleF z) =
      matOfVec (wordVec (wpat (lexInv3 j)) z) := by
  rw [wordEval_eq_wordMap]
  have hσ : (fun k => Zpd.w (lexInv3 j) k) = wpat (lexInv3 j) := by
    funext k
    exact (wpat_spec (lexInv3 j) k).symm
  rw [wordMap_tripleF, hσ]

/-- Coded evaluation agrees with `eval3` entry by entry. -/
lemma eval3Data_semantics (ac : Fin 6 → Nat) (z : Trip3) :
    eval3 (αof ac) (tripleF z) =
      matOfVec (F := ZMod 3) (fun k => eval3Data ac z k) := by
  rw [Zpd.FzpdM2.DiagSlices.eval3_eq_sum_paper]
  ext i j
  simp only [wordEval_eq_coded, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    matOfVec, αof, eval3Data, sumNat_eq_sum, natCast_mod_three,
    Nat.cast_sum, Nat.cast_mul]

/-- A coded zero proof gives an actual `eval3` zero. -/
lemma eval3_eq_zero_of_data {ac : Fin 6 → Nat} {z : Trip3}
    (h : ∀ k, eval3Data ac z k = 0) : eval3 (αof ac) (tripleF z) = 0 := by
  rw [eval3Data_semantics]
  apply matOfVec_eq_zero_of_forall
  intro k
  rw [h k]

/-- Every universal zero is a zero of every degree-three form. -/
lemma eval3_eq_zero_of_universalZero {α : P3c (ZMod 3)} {x : Fin 3 → M2 (ZMod 3)}
    (hx : UniversalZero3 x) : eval3 α x = 0 := by
  rw [eval3_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hx i, smul_zero]

/-- A coded zero proof gives an `evalMap` zero. -/
lemma evalMap_eq_zero_of_data {ac : Fin 6 → Nat} {z : Trip3}
    (h : ∀ k, eval3Data ac z k = 0) :
    evalMap (coeffP3 (αof ac)) (tripleF z) = 0 := by
  rw [Zpd.FZPDM2.M7.evalMap_eq_toML3,
    Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
  exact eval3_eq_zero_of_data h

/-- A universal zero gives an `evalMap` zero. -/
lemma evalMap_eq_zero_of_universalZero {α : P3c (ZMod 3)}
    {x : Fin 3 → M2 (ZMod 3)} (hx : UniversalZero3 x) :
    evalMap (coeffP3 α) x = 0 := by
  rw [Zpd.FZPDM2.M7.evalMap_eq_toML3,
    Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
  exact eval3_eq_zero_of_universalZero hx

/-- Soundness of the additional-zero Boolean check. -/
lemma zeroCheck_sound (c : RepCert) (h : zeroCheck c = true) (i : Fin 18) :
    evalMap (coeffP3 (αof c.αcode)) (tripleF (c.extraData i)) = 0 := by
  apply evalMap_eq_zero_of_data
  intro k
  have hi := allFin_spec h i
  have hk := allFin_spec hi k
  exact of_decide_eq_true hk

/-- Every one of the 60 certificate points is an actual zero. -/
lemma point_zero (c : RepCert) (h : zeroCheck c = true) (i : Fin 60) :
    evalMap (coeffP3 (αof c.αcode)) (pointF c i) = 0 := by
  -- Split into the shared universal-zero points and the newly certified points.
  refine @Fin.addCases 42 18
    (fun i => evalMap (coeffP3 (αof c.αcode)) (pointF c i) = 0)
    (fun b => ?_) (fun j => ?_) i
  · simpa only [pointF, pointData, Fin.addCases_left, newTripleF] using
      (evalMap_eq_zero_of_universalZero (α := αof c.αcode)
        (newTripleF_universalZero (F := ZMod 3) b))
  · simpa only [pointF, pointData, Fin.addCases_right] using zeroCheck_sound c h j

/-- Soundness of the left-inverse Boolean check. -/
lemma leftCheck_sound (c : RepCert) (h : leftCheck c = true) :
    (show Matrix (Fin 60) (Fin 60) (ZMod 3) from
      fun i j => (c.leftData i j : ZMod 3)) *
      (show Matrix (Fin 60) (Fin 60) (ZMod 3) from
        fun i j => formData c i (pointF c j)) = 1 := by
  ext i j
  have hi := allFin_spec h i
  have hij := allFin_spec hi j
  have hmod := of_decide_eq_true hij
  have hcast : ((sumNat 60 (fun k => c.leftData i k * pairData c k j) : Nat) : ZMod 3) =
      if i = j then 1 else 0 := by
    calc
      ((sumNat 60 (fun k => c.leftData i k * pairData c k j) : Nat) : ZMod 3) =
          (((sumNat 60 (fun k => c.leftData i k * pairData c k j)) % 3 : Nat) : ZMod 3) :=
        (natCast_mod_three (F := ZMod 3) _).symm
      _ = ((if i = j then 1 else 0 : Nat) : ZMod 3) := by rw [hmod]
      _ = if i = j then (1 : ZMod 3) else 0 := by
        by_cases hEq : i = j <;>
          simp only [hEq, if_pos, if_neg, ite_true, ite_false, Nat.cast_one, Nat.cast_zero]
  have hpair (k : Fin 60) : formData c k (pointF c j) = (pairData c k j : ZMod 3) := by
    simpa only [formData, pointF, pairData] using
      (pureData_eq_coordMul (pointData c j) (c.colData k))
  -- Rewrite the matrix product entry, then evaluate every summand explicitly.
  rw [Matrix.mul_apply]
  calc
    (∑ k : Fin 60, (c.leftData i k : ZMod 3) * formData c k (pointF c j)) =
        ∑ k : Fin 60, (c.leftData i k : ZMod 3) * (pairData c k j : ZMod 3) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hpair k]
    _ = ((sumNat 60 (fun k => c.leftData i k * pairData c k j) : Nat) : ZMod 3) := by
      rw [sumNat_eq_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
    _ = if i = j then (1 : ZMod 3) else 0 := hcast
    _ = (1 : Matrix (Fin 60) (Fin 60) (ZMod 3)) i j := by
      by_cases hEq : i = j
      · subst j
        simp only [Matrix.one_apply, if_pos rfl, ite_true]
      · simp only [Matrix.one_apply, if_neg hEq, ite_false]

/-- A square left inverse of the test-form/point pairing proves independence
of the point evaluations. -/
lemma linearIndependent_evAt_of_leftInverse {N : Nat}
    (Z : Fin N → Fin 3 → M2 (ZMod 3)) (ψ : Fin N → WGen (ZMod 3) 3)
    (L : Matrix (Fin N) (Fin N) (ZMod 3))
    (hL : L * (show Matrix (Fin N) (Fin N) (ZMod 3) from
      fun i j => ψ i (Z j)) = 1) :
    LinearIndependent (ZMod 3) (fun i => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Evaluate the linear dependence against every test form.
  have hBv : (show Matrix (Fin N) (Fin N) (ZMod 3) from
      fun i j => ψ i (Z j)) *ᵥ g = 0 := by
    ext i
    have hi := congrArg (fun Φ : Module.Dual (ZMod 3) (WGen (ZMod 3) 3) => Φ (ψ i)) hg
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      evAt_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hi
  -- The square left inverse turns that matrix equation into `g = 0`.
  have hleft := congrArg (fun v : Fin N → ZMod 3 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * (show Matrix (Fin N) (Fin N) (ZMod 3) from
      fun i j => ψ i (Z j))) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L (fun i j => ψ i (Z j))).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- Independence of the 60 point evaluations for a checked certificate. -/
lemma linearIndependent_certPoints (c : RepCert) (h : leftCheck c = true) :
    LinearIndependent (ZMod 3) (fun i => evAt (pointF c i)) := by
  -- Supply the dimension explicitly so elaboration does not unfold the stored tables.
  have hleft := leftCheck_sound c h
  exact linearIndependent_evAt_of_leftInverse (N := 60) (pointF c) (formData c)
    (fun i j => (c.leftData i j : ZMod 3)) hleft

/-- Independent zero evaluations give a lower bound on `finrank Ef`. -/
lemma finrank_Ef_ge_of_independent {N : Nat} {α : P3c (ZMod 3)}
    (Z : Fin N → Fin 3 → M2 (ZMod 3))
    (hZ : ∀ i, evalMap (coeffP3 α) (Z i) = 0)
    (hli : LinearIndependent (ZMod 3) (fun i => evAt (Z i))) :
    N ≤ finrank (ZMod 3) (Ef (coeffP3 α)) := by
  let S : Submodule (ZMod 3) (Module.Dual (ZMod 3) (WGen (ZMod 3) 3)) :=
    Submodule.span (ZMod 3) (Set.range fun i => evAt (Z i))
  have hSle : S ≤ Ef (coeffP3 α) := by
    rw [Ef, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨Z i, hZ i⟩, rfl⟩
  have hfin : finrank (ZMod 3) S = N := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_fin N
  rw [← hfin]
  exact Submodule.finrank_mono hSle

/-- A checked rank-four representative certificate proves positivity. -/
lemma isFZPD3_of_repCert (c : RepCert) (hz : zeroCheck c = true)
    (hl : leftCheck c = true) : IsFZPD3 (αof c.αcode) := by
  have hrank : rf3 (αof c.αcode) = 4 :=
    (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank (ZMod 3) _ c.hne).2 c.hT
  have hge : 60 ≤ finrank (ZMod 3) (Ef (coeffP3 (αof c.αcode))) :=
    finrank_Ef_ge_of_independent (pointF c) (point_zero c hz)
      (linearIndependent_certPoints c hl)
  have hU : finrank (ZMod 3) (Uf (coeffP3 (αof c.αcode))) = 4 := by
    rw [← rf_eq_finrank_Uf]
    exact hrank
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Uf (coeffP3 (αof c.αcode)))
  have hsum' : 4 + finrank (ZMod 3)
      ((Uf (coeffP3 (αof c.αcode))).dualAnnihilator) = 64 := by
    calc
      4 + finrank (ZMod 3) ((Uf (coeffP3 (αof c.αcode))).dualAnnihilator) =
          finrank (ZMod 3) (Uf (coeffP3 (αof c.αcode))) +
            finrank (ZMod 3) ((Uf (coeffP3 (αof c.αcode))).dualAnnihilator) := by rw [hU]
      _ = finrank (ZMod 3) (WGen (ZMod 3) 3) := hsum
      _ = 64 := by rw [finrank_WGen]; norm_num
  have hdual : finrank (ZMod 3)
      ((Uf (coeffP3 (αof c.αcode))).dualAnnihilator) = 60 := by
    apply Nat.add_left_cancel (n := 4)
    calc
      4 + finrank (ZMod 3) ((Uf (coeffP3 (αof c.αcode))).dualAnnihilator) = 64 := hsum'
      _ = 4 + 60 := by norm_num
  have hupper : finrank (ZMod 3) (Ef (coeffP3 (αof c.αcode))) ≤ 60 := by
    rw [← hdual]
    exact Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf (coeffP3 (αof c.αcode)))
  have heq := Nat.le_antisymm hupper hge
  apply (isFZPDGen_iff_finrank_Ef (coeffP3 (αof c.αcode))).mpr
  rw [heq, show rf (coeffP3 (αof c.αcode)) = 4 from hrank]
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.pureData_eq_coordMul
#print axioms Zpd.FzpdM2.Char3Cert.eval3Data_semantics
#print axioms Zpd.FzpdM2.Char3Cert.point_zero
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_sound
#print axioms Zpd.FzpdM2.Char3Cert.linearIndependent_certPoints
#print axioms Zpd.FzpdM2.Char3Cert.isFZPD3_of_repCert
