import Research.Zpd.PaperNullstellensatzM2TotalSumReduction

/-!
# Operator factorization from finite evaluation relations

Pointwise zero-locus inclusion is only the singleton case of the relation
condition used here.  The full condition says that every finite formal linear
relation between values of `a` is also a relation between values of `b`.  We
prove that this condition is exactly equivalent to factorization `b = T ∘ a`
for a linear operator `T`.  The construction uses the range of the formal
linear-combination map and then extends the operator from that range.

The final two declarations specialize the equivalence and the singleton
zero-locus consequence to multilinear matrix evaluation.  No finite-relation
premise is derived from pointwise zero-locus inclusion, and no source-theorem
closure is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.OperatorFactorization

universe u v w z

variable {F : Type u} [Field F]
variable {X : Type v} {Y : Type w} {Z : Type z}
variable [AddCommGroup Y] [AddCommGroup Z] [Module F Y] [Module F Z]

/-- Every finite formal linear relation between values of `a` is also a
relation between values of `b`. -/
def EvaluationRelation (a : X → Y) (b : X → Z) : Prop :=
  ∀ r : X →₀ F, Finsupp.linearCombination F a r = 0 →
    Finsupp.linearCombination F b r = 0

/-- The relation condition is precisely kernel inclusion for the two formal
linear-combination maps. -/
theorem evaluationRelation_iff_ker_le_ker (a : X → Y) (b : X → Z) :
    EvaluationRelation (F := F) a b ↔
      LinearMap.ker (Finsupp.linearCombination F a) ≤
        LinearMap.ker (Finsupp.linearCombination F b) := by
  constructor
  · intro h r hr
    exact h r (LinearMap.mem_ker.mp hr)
  · intro h r hr
    exact LinearMap.mem_ker.mpr (h (LinearMap.mem_ker.mpr hr))

/-- Finite-relation preservation gives a linear operator on the whole target
space which factors `b` through `a`. -/
theorem exists_linearMap_comp_of_evaluationRelation {a : X → Y} {b : X → Z}
    (h : EvaluationRelation (F := F) a b) :
    ∃ T : Y →ₗ[F] Z, ∀ x, b x = T (a x) := by
  let A : (X →₀ F) →ₗ[F] Y := Finsupp.linearCombination F a
  let B : (X →₀ F) →ₗ[F] Z := Finsupp.linearCombination F b
  have hker : A.ker ≤ B.ker := by
    intro r hr
    exact h r (LinearMap.mem_ker.mp hr)
  have hkerR : A.rangeRestrict.ker ≤ B.ker := by
    rw [A.ker_rangeRestrict]
    exact hker
  let T₀ : A.range →ₗ[F] Z :=
    A.rangeRestrict.liftOfSurjective A.surjective_rangeRestrict ⟨B, hkerR⟩
  obtain ⟨T, hT⟩ := LinearMap.exists_extend T₀
  refine ⟨T, ?_⟩
  intro x
  let r : X →₀ F := Finsupp.single x 1
  have hsingle : T₀ (A.rangeRestrict r) = B r :=
    LinearMap.equivOfSurjective_apply A.surjective_rangeRestrict hkerR
  have hext := congrArg (fun L : A.range →ₗ[F] Z => L (A.rangeRestrict r)) hT
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hext
  calc
    b x = B r := by
      simp only [B, r, Finsupp.linearCombination_single, one_smul]
    _ = T₀ (A.rangeRestrict r) := hsingle.symm
    _ = T (A r) := hext.symm
    _ = T (a x) := by
      simp only [A, r, Finsupp.linearCombination_single, one_smul]

/-- Any linear factorization preserves every finite formal relation. -/
theorem evaluationRelation_of_exists_linearMap {a : X → Y} {b : X → Z}
    (h : ∃ T : Y →ₗ[F] Z, ∀ x, b x = T (a x)) :
    EvaluationRelation (F := F) a b := by
  obtain ⟨T, hT⟩ := h
  let A : (X →₀ F) →ₗ[F] Y := Finsupp.linearCombination F a
  let B : (X →₀ F) →ₗ[F] Z := Finsupp.linearCombination F b
  have hmaps : B = T.comp A := by
    apply Finsupp.lhom_ext
    intro x c
    simp only [B, A, Finsupp.linearCombination_single, LinearMap.comp_apply,
      map_smul, hT x]
  intro r hr
  change B r = 0
  rw [hmaps]
  simp only [LinearMap.comp_apply, show A r = 0 from hr, map_zero]

/-- Finite-relation preservation and linear operator factorization are
 equivalent, with no surjectivity or finite-dimensionality assumption. -/
theorem evaluationRelation_iff_exists_linearMap (a : X → Y) (b : X → Z) :
    EvaluationRelation (F := F) a b ↔ ∃ T : Y →ₗ[F] Z, ∀ x, b x = T (a x) := by
  constructor
  · exact exists_linearMap_comp_of_evaluationRelation
  · exact evaluationRelation_of_exists_linearMap

/-- Singleton relations recover ordinary pointwise zero-locus inclusion. -/
theorem zeroLocus_of_evaluationRelation {a : X → Y} {b : X → Z}
    (h : EvaluationRelation (F := F) a b) :
    ∀ x, a x = 0 → b x = 0 := by
  intro x hx
  let r : X →₀ F := Finsupp.single x 1
  have hr : Finsupp.linearCombination F a r = 0 := by
    simp only [r, Finsupp.linearCombination_single, one_smul, hx]
  have hz := h r hr
  simpa only [r, Finsupp.linearCombination_single, one_smul] using hz

/-- An ordered product whose factors are all `1` is `1`. -/
lemma wordProd_eq_one {A : Type*} [Monoid A] {m : ℕ} (x : Fin m → A)
    (hx : ∀ i, x i = 1) : Zpd.PaperM2.wordProd m x = 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [Zpd.PaperM2.wordProd_succ, hx 0, one_mul]
      exact ih (fun i => x i.succ) (fun i => hx i.succ)

/-- An ordered product with exactly one possibly nonunit factor `a`, at a
specified position, is `a`.  No commutativity is used. -/
lemma wordProd_eq_of_unique {A : Type*} [Monoid A] {m : ℕ}
    (x : Fin m → A) (a : A) (j : Fin m) (hxj : x j = a)
    (hx : ∀ i, i ≠ j → x i = 1) : Zpd.PaperM2.wordProd m x = a := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      rw [Zpd.PaperM2.wordProd_succ]
      cases j using Fin.cases with
      | zero =>
          rw [hxj]
          have htail : Zpd.PaperM2.wordProd n (fun i => x i.succ) = 1 :=
            wordProd_eq_one _ (fun i => hx i.succ (Fin.succ_ne_zero i))
          rw [htail, mul_one]
      | succ k =>
          have hxzero : x 0 = 1 := hx 0 (Fin.succ_ne_zero k).symm
          rw [hxzero, one_mul]
          apply ih (fun i => x i.succ) k hxj
          intro i hi
          exact hx i.succ (fun h => hi (Fin.succ_injective n h))

/-- The ordered word product at a tuple with `a` in one label and identities
in all other labels is `a`, independently of the word order. -/
lemma wordEvalPm_firstLabelOne {m d : ℕ} (z : Fin m)
    (a : Matrix (Fin d) (Fin d) F) (σ : Equiv.Perm (Fin m)) :
    Zpd.PaperM2.wordEvalPm F m d σ
      (fun i => if i = z then a else 1) = a := by
  unfold Zpd.PaperM2.wordEvalPm
  apply wordProd_eq_of_unique _ a (σ.symm z)
  · change (if σ (σ.symm z) = z then a else 1) = a
    rw [Equiv.apply_symm_apply, ite_eq_left rfl]
  · intro i hi
    have hσ : σ i ≠ z := by
      intro h
      apply hi
      apply σ.injective
      rw [h, Equiv.apply_symm_apply]
    exact ite_eq_right hσ

/-- Evaluation with one arbitrary matrix and identity matrices in every other
label is the total coefficient sum times that matrix. -/
lemma evalPm_firstLabelOne {m d : ℕ} (f : Equiv.Perm (Fin m) → F) (z : Fin m)
    (a : Matrix (Fin d) (Fin d) F) :
    Zpd.PaperM2.evalPm F m d f (fun i => if i = z then a else 1) =
      (∑ σ : Equiv.Perm (Fin m), f σ) • a := by
  unfold Zpd.PaperM2.evalPm
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro σ _hσ
  rw [wordEvalPm_firstLabelOne]

/-- Formal finite combinations of evaluations of a multilinear matrix
polynomial. -/
noncomputable def pmEvalCombination {m d : ℕ} (f : Equiv.Perm (Fin m) → F) :
    ((Fin m → Matrix (Fin d) (Fin d) F) →₀ F) →ₗ[F]
      Matrix (Fin d) (Fin d) F :=
  Finsupp.linearCombination F (Zpd.PaperM2.evalPm F m d f)

/-- Evaluation of a formal combination on one matrix tuple with unit
coefficient. -/
lemma pmEvalCombination_single {m d : ℕ} (f : Equiv.Perm (Fin m) → F)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    pmEvalCombination f (Finsupp.single x 1) = Zpd.PaperM2.evalPm F m d f x := by
  simp only [pmEvalCombination, Finsupp.linearCombination_single, one_smul]

/-- The finite-relation condition for two multilinear matrix polynomials. -/
def PmEvaluationRelation {m d : ℕ} (f g : Equiv.Perm (Fin m) → F) : Prop :=
  EvaluationRelation (F := F) (Zpd.PaperM2.evalPm F m d f)
    (Zpd.PaperM2.evalPm F m d g)

/-- For matrix polynomials, finite-relation preservation is exactly linear
operator factorization of matrix-valued evaluation. -/
theorem pmEvaluationRelation_iff_exists_linearMap {m d : ℕ}
    (f g : Equiv.Perm (Fin m) → F) :
    PmEvaluationRelation (d := d) f g ↔ ∃ T : Matrix (Fin d) (Fin d) F →ₗ[F]
      Matrix (Fin d) (Fin d) F,
      ∀ x, Zpd.PaperM2.evalPm F m d g x = T (Zpd.PaperM2.evalPm F m d f x) := by
  exact evaluationRelation_iff_exists_linearMap _ _

/-- Finite-relation preservation implies the original matrix zero-locus
inclusion, but the converse is not asserted. -/
theorem pmEvaluationRelation_zeroLocus {m d : ℕ}
    {f g : Equiv.Perm (Fin m) → F} (h : PmEvaluationRelation (d := d) f g) :
    Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g := by
  exact zeroLocus_of_evaluationRelation h

/-- A factorization through a multilinear matrix polynomial with nonzero
coefficient total forces the operator to be scalar on every matrix. -/
theorem linearMap_apply_eq_smul_of_sum_ne_zero {m d : ℕ}
    {f g : Equiv.Perm (Fin m) → F}
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) ≠ 0)
    (T : Matrix (Fin d) (Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F)
    (hT : ∀ x, Zpd.PaperM2.evalPm F m d g x =
      T (Zpd.PaperM2.evalPm F m d f x))
    (z : Fin m) (a : Matrix (Fin d) (Fin d) F) :
    T a = ((∑ σ : Equiv.Perm (Fin m), g σ) /
      (∑ σ : Equiv.Perm (Fin m), f σ)) • a := by
  let cf : F := ∑ σ : Equiv.Perm (Fin m), f σ
  let cg : F := ∑ σ : Equiv.Perm (Fin m), g σ
  have he := hT (fun i => if i = z then a else 1)
  rw [evalPm_firstLabelOne, evalPm_firstLabelOne, map_smul] at he
  change cg • a = cf • T a at he
  calc
    T a = cf⁻¹ • (cf • T a) := (inv_smul_smul₀ hf (T a)).symm
    _ = cf⁻¹ • (cg • a) := by rw [← he]
    _ = (cf⁻¹ * cg) • a := by rw [smul_smul]
    _ = (cg / cf) • a := by rw [div_eq_mul_inv, mul_comm]

/-- Finite-relation preservation and a nonzero source total give uniform
scalar proportionality of all matrix evaluations, without a degree bound. -/
theorem exists_smul_evalPm_of_pmEvaluationRelation_of_sum_ne_zero {m d : ℕ}
    {f g : Equiv.Perm (Fin m) → F} (h : PmEvaluationRelation (d := d) f g)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) ≠ 0) (z : Fin m) :
    ∃ lam : F, ∀ x, Zpd.PaperM2.evalPm F m d g x =
      lam • Zpd.PaperM2.evalPm F m d f x := by
  obtain ⟨T, hT⟩ := (pmEvaluationRelation_iff_exists_linearMap f g).mp h
  refine ⟨(∑ σ : Equiv.Perm (Fin m), g σ) /
    (∑ σ : Equiv.Perm (Fin m), f σ), ?_⟩
  intro x
  rw [hT x]
  exact linearMap_apply_eq_smul_of_sum_ne_zero hf T hT z
    (Zpd.PaperM2.evalPm F m d f x)

/-- Coefficient-level source corollary in the canonical range.  This is an
auxiliary conditional reduction: the finite-relation premise is not obtained
from ordinary zero-locus inclusion here. -/
theorem exists_smul_of_pmEvaluationRelation_of_sum_f_ne_zero {m d : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F} (h : PmEvaluationRelation (d := d) f g)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) ≠ 0) :
    ∃ lam : F, g = lam • f := by
  have hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g :=
    pmEvaluationRelation_zeroLocus h
  have hP : Zpd.PaperM2.PartitionKernel.PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
    f g hd hm hsource hP hf

/-- Pointwise zero-locus inclusion holds for the square of a scalar. -/
theorem zeroLocus_sq {F : Type u} [Field F] :
    ∀ x : F, x = 0 → x ^ 2 = 0 := by
  intro x hx
  rw [hx, zero_pow]
  exact of_decide_eq_true rfl

/-- In characteristic different from two, pointwise zero-locus inclusion does
not imply finite-relation preservation.  The two values `1` and `-1` have the
same sum under the identity but sum to `2` after squaring. -/
theorem not_evaluationRelation_sq {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ EvaluationRelation (F := F) (fun x : F => x) (fun x : F => x ^ 2) := by
  intro h
  let r : F →₀ F := Finsupp.single 1 1 + Finsupp.single (-1) 1
  have hr : Finsupp.linearCombination F (fun x : F => x) r = 0 := by
    simp only [r, map_add, Finsupp.linearCombination_single,
      one_smul, add_neg_cancel]
  have hz := h r hr
  have hcontra : (2 : F) = 0 := by
    have htwo : (1 : F) ^ 2 + (-1 : F) ^ 2 = 2 := by ring
    simpa only [r, map_add, Finsupp.linearCombination_single,
      one_smul, htwo] using hz
  exact h2 hcontra

end Zpd.PaperM2.OperatorFactorization
