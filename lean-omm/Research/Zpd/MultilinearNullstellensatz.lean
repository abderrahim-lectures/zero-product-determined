import Research.Zpd.Foundation

open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Research.Zpd

abbrev M2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F

abbrev P3 (F : Type*) [Field F] := Equiv.Perm (Fin 3) → F

def wordEval (F : Type*) [Field F] (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) : M2 F :=
  x (σ 0) * x (σ 1) * x (σ 2)

def evalP3 {F : Type*} [Field F] (f : P3 F) (x : Fin 3 → M2 F) : M2 F :=
  ∑ σ : Equiv.Perm (Fin 3), f σ • wordEval F σ x

lemma evalP3_add {F : Type*} [Field F] (f g : P3 F) (x : Fin 3 → M2 F) :
    evalP3 (f + g) x = evalP3 f x + evalP3 g x := by
  simp [evalP3, add_smul, Finset.sum_add_distrib]

lemma evalP3_smul {F : Type*} [Field F] (c : F) (f : P3 F) (x : Fin 3 → M2 F) :
    evalP3 (c • f) x = c • evalP3 f x := by
  simp [evalP3, smul_smul, Finset.smul_sum]

def ZP3 {F : Type*} [Field F] (f : P3 F) : Set (Fin 3 → M2 F) :=
  {x | evalP3 f x = 0}

def PI23 (F : Type*) [Field F] : Submodule F (P3 F) where
  carrier := {f | ∀ x, evalP3 f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP3_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    simp [evalP3]
  smul_mem' := by
    intro c f hf x
    rw [evalP3_smul, hf x, smul_zero]

abbrev E {F : Type*} [Field F] (i j : Fin 2) : M2 F :=
  fun k l => if k = i ∧ l = j then 1 else 0


def pv1 : Equiv.Perm (Fin 3) := 1
def pv2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def pv3 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
def pv4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def pv5 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
def pv6 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def permOf : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => pv1 | 1 => pv2 | 2 => pv3 | 3 => pv4 | 4 => pv5 | 5 => pv6

lemma permOf_bijective : Function.Bijective permOf := by decide

noncomputable def w : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective permOf permOf_bijective

@[simp] lemma pv1_0 : pv1 0 = 0 := rfl
@[simp] lemma pv1_1 : pv1 1 = 1 := rfl
@[simp] lemma pv1_2 : pv1 2 = 2 := rfl

@[simp] lemma pv2_0 : pv2 0 = 0 := by decide
@[simp] lemma pv2_1 : pv2 1 = 2 := by decide
@[simp] lemma pv2_2 : pv2 2 = 1 := by decide

@[simp] lemma pv3_0 : pv3 0 = 2 := by decide
@[simp] lemma pv3_1 : pv3 1 = 0 := by decide
@[simp] lemma pv3_2 : pv3 2 = 1 := by decide

@[simp] lemma pv4_0 : pv4 0 = 2 := by decide
@[simp] lemma pv4_1 : pv4 1 = 1 := by decide
@[simp] lemma pv4_2 : pv4 2 = 0 := by decide

@[simp] lemma pv5_0 : pv5 0 = 1 := by decide
@[simp] lemma pv5_1 : pv5 1 = 2 := by decide
@[simp] lemma pv5_2 : pv5 2 = 0 := by decide

@[simp] lemma pv6_0 : pv6 0 = 1 := by decide
@[simp] lemma pv6_1 : pv6 1 = 0 := by decide
@[simp] lemma pv6_2 : pv6 2 = 2 := by decide

@[simp] lemma w_zero : w 0 = pv1 := rfl
@[simp] lemma w_one : w 1 = pv2 := rfl
@[simp] lemma w_two : w 2 = pv3 := rfl
@[simp] lemma w_three : w 3 = pv4 := rfl
@[simp] lemma w_four : w 4 = pv5 := rfl
@[simp] lemma w_five : w 5 = pv6 := rfl

lemma evalP3_eq_sum6 {F : Type*} [Field F] (f : P3 F) (x : Fin 3 → M2 F) :
    evalP3 f x = ∑ i : Fin 6, f (w i) • wordEval F (w i) x := by
  rw [evalP3, ← Equiv.sum_comp w (fun σ => f σ • wordEval F σ x)]

end Research.Zpd

namespace Research.Zpd

def tr3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a | 1 => b | 2 => c

@[simp] lemma tr3_zero {α} (a b c : α) : tr3 a b c 0 = a := rfl
@[simp] lemma tr3_one {α} (a b c : α) : tr3 a b c 1 = b := rfl
@[simp] lemma tr3_two {α} (a b c : α) : tr3 a b c 2 = c := rfl

lemma smul_E_eq_zero {F : Type*} [Field F] {i j : Fin 2} {a : F}
    (h : a • (E i j : M2 F) = 0) : a = 0 := by
  have := congr_fun (congr_fun h i) j
  simpa [E] using this

-- Report Lemma 3.3, edge template (a): same third entry, base edge 123-213
lemma eval_edgeA {F : Type*} [Field F] (f : P3 F) (u v : F) :
    evalP3 f (tr3 (E 0 0 + E 0 1) (v • E 0 0 + u • E 0 1) (E 1 1))
      = (u * f pv1 + v * f pv6) • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E] <;> ring

-- Report Lemma 3.3, edge template (b): same first entry, base edge 123-132
lemma eval_edgeB {F : Type*} [Field F] (f : P3 F) (u v : F) :
    evalP3 f (tr3 (E 0 0) (E 0 1 + v • E 1 1) (E 0 1 + u • E 1 1))
      = (u * f pv1 + v * f pv2) • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E] <;> ring

end Research.Zpd

namespace Research.Zpd

def relabel {F : Type*} [Field F] (π : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    Fin 3 → M2 F :=
  fun i => x (π⁻¹ i)

def permCoeff {F : Type*} [Field F] (π : Equiv.Perm (Fin 3)) (f : P3 F) : P3 F :=
  fun τ => f (π * τ)

lemma wordEval_relabel {F : Type*} [Field F] (π σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → M2 F) :
    wordEval F σ (relabel π x) = wordEval F (π⁻¹ * σ) x := by
  simp [wordEval, relabel, Equiv.Perm.mul_apply]

lemma evalP3_relabel {F : Type*} [Field F] (π : Equiv.Perm (Fin 3)) (f : P3 F)
    (x : Fin 3 → M2 F) :
    evalP3 f (relabel π x) = evalP3 (permCoeff π f) x := by
  simp only [evalP3, permCoeff, wordEval_relabel]
  rw [← Equiv.sum_comp (Equiv.mulLeft π)
    (fun σ => f σ • wordEval F (π⁻¹ * σ) x)]
  simp [Equiv.mulLeft, mul_assoc]

end Research.Zpd

namespace Research.Zpd

-- support isolating evaluation at base tuple (123)
/-- Report Lemma 3.2, base matrix-unit tuple `(E11, E12, E22)` isolating `e_123`. -/
lemma eval_support_base {F : Type*} [Field F] (f : P3 F) :
    evalP3 f (tr3 (E 0 0) (E 0 1) (E 1 1)) = f pv1 • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E]

-- Report Lemma 3.4, distance-two template (1): 123-132-312
lemma eval_dist2A {F : Type*} [Field F] (f : P3 F) (p q : F) :
    evalP3 f (tr3 (E 0 0) (E 0 1) (p • E 0 0 + q • E 1 1))
      = (q * f pv1 + p * (f pv2 + f pv3)) • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E] <;> ring

-- Report Lemma 3.4, distance-two template (2): 132-312-321
lemma eval_dist2B {F : Type*} [Field F] (f : P3 F) (p q : F) :
    evalP3 f (tr3 (p • E 0 0 + q • E 1 1) (E 0 0) (E 1 0))
      = (q * f pv2 + p * (f pv3 + f pv4)) • (E 1 0 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E] <;> ring

end Research.Zpd

namespace Research.Zpd

def diag2 {F : Type*} [Field F] (a b : F) : M2 F :=
  fun i j => if i = j then (if i = 0 then a else b) else 0

lemma eval_opp_diag {F : Type*} [Field F] (f : P3 F) (r0 : F) :
    evalP3 f (tr3 (diag2 1 r0) (E 0 1) (E 0 0 + E 1 1))
      = (f pv1 + f pv2 + f pv3 + f pv4 * r0 + r0 * f pv5 + r0 * f pv6) • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E, diag2] <;> ring

lemma eval_opp_q {F : Type*} [Field F] (f : P3 F) :
    evalP3 f (tr3 (E 1 1) (E 0 1) (E 0 0))
      = f pv4 • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6, Fin.sum_univ_six, wordEval, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, E]

end Research.Zpd

namespace Research.Zpd

/-- Report Lemma 3.1 (two-variable proportionality). -/
lemma two_var_prop {F : Type*} [Field F] {x y x' y' : F}
    (H : ∀ u v : F, x * u + y * v = 0 → x' * u + y' * v = 0) :
    ∃ c : F, x' = c * x ∧ y' = c * y := by
  by_cases hx : x = 0
  · have hx' : x' = 0 := by
      have h := H 1 0 (by simp [hx])
      simpa using h
    by_cases hy : y = 0
    · have hy' : y' = 0 := by
        have h := H 0 1 (by simp [hy])
        simpa using h
      refine ⟨0, ?_, ?_⟩ <;> simp [hx', hx, hy, hy']
    · refine ⟨y' / y, ?_, ?_⟩
      · simp [hx', hx]
      · field_simp [hy]
  · refine ⟨x' / x, ?_, ?_⟩
    · field_simp [hx]
    · have hzero : x * (-y / x) + y * 1 = 0 := by
        field_simp [hx]
        ring
      have h := H (-y / x) 1 hzero
      simp only [mul_one] at h
      have hmul : (x' * (-y / x) + y') * x = 0 := by
        calc (x' * (-y / x) + y') * x = 0 * x := congrArg (fun t => t * x) h
          _ = 0 := zero_mul x
      have hsimp : (x' * (-y / x) + y') * x = y' * x - x' * y := by
        field_simp [hx]
        ring
      rw [hsimp] at hmul
      have hyrel : y' * x = x' * y := sub_eq_zero.mp hmul
      field_simp [hx]
      exact hyrel

end Research.Zpd

namespace Research.Zpd

lemma two_var_prop' {F : Type*} [Field F] {x y x' y' : F}
    (H : ∀ u v : F, u * x + v * y = 0 → u * x' + v * y' = 0) :
    ∃ c : F, x' = c * x ∧ y' = c * y := by
  apply two_var_prop (x := x) (y := y) (x' := x') (y' := y')
  intro u v h
  simpa [mul_comm] using H u v (by simpa [mul_comm] using h)

lemma eval_edgeA_relabel {F : Type*} [Field F] (f : P3 F)
    (π : Equiv.Perm (Fin 3)) (u v : F) :
    evalP3 f (relabel π (tr3 (E 0 0 + E 0 1) (v • E 0 0 + u • E 0 1) (E 1 1)))
      = (u * f π + v * f (π * pv6)) • (E 0 1 : M2 F) := by
  rw [evalP3_relabel, eval_edgeA]
  simp [permCoeff, pv1]

lemma eval_edgeB_relabel {F : Type*} [Field F] (f : P3 F)
    (π : Equiv.Perm (Fin 3)) (u v : F) :
    evalP3 f (relabel π (tr3 (E 0 0) (E 0 1 + v • E 1 1) (E 0 1 + u • E 1 1)))
      = (u * f π + v * f (π * pv2)) • (E 0 1 : M2 F) := by
  rw [evalP3_relabel, eval_edgeB]
  simp [permCoeff, pv1]

lemma eval_dist2A_relabel {F : Type*} [Field F] (f : P3 F)
    (π : Equiv.Perm (Fin 3)) (p q : F) :
    evalP3 f (relabel π (tr3 (E 0 0) (E 0 1) (p • E 0 0 + q • E 1 1)))
      = (q * f π + p * (f (π * pv2) + f (π * pv3))) • (E 0 1 : M2 F) := by
  rw [evalP3_relabel, eval_dist2A]
  simp [permCoeff, pv1]

lemma eval_dist2B_relabel {F : Type*} [Field F] (f : P3 F)
    (π : Equiv.Perm (Fin 3)) (p q : F) :
    evalP3 f (relabel π (tr3 (p • E 0 0 + q • E 1 1) (E 0 0) (E 1 0)))
      = (q * f (π * pv2) + p * (f (π * pv3) + f (π * pv4))) • (E 1 0 : M2 F) := by
  rw [evalP3_relabel, eval_dist2B]
  simp [permCoeff]

lemma eval_support_relabel {F : Type*} [Field F] (f : P3 F)
    (π : Equiv.Perm (Fin 3)) :
    evalP3 f (relabel π (tr3 (E 0 0) (E 0 1) (E 1 1)))
      = f π • (E 0 1 : M2 F) := by
  rw [evalP3_relabel, eval_support_base]
  simp [permCoeff, pv1]

/-- Report Lemma 3.2 (support inclusion `supp(beta) ⊆ supp(alpha)`). -/
lemma support_inclusion {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    {σ : Equiv.Perm (Fin 3)} (hf : f σ = 0) : g σ = 0 := by
  have hf0 : evalP3 f (relabel σ (tr3 (E 0 0) (E 0 1) (E 1 1))) = 0 := by
    rw [eval_support_relabel, hf, zero_smul]
  have hg0 := hZ _ hf0
  rw [eval_support_relabel] at hg0
  exact smul_E_eq_zero hg0

end Research.Zpd

namespace Research.Zpd

/-- Report Lemma 3.3 for the edge orbit `(π, π * pv6)`. -/
lemma edge_prop_A {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (π : Equiv.Perm (Fin 3)) :
    ∃ c : F, g π = c * f π ∧ g (π * pv6) = c * f (π * pv6) := by
  apply two_var_prop' (x := f π) (y := f (π * pv6)) (x' := g π) (y' := g (π * pv6))
  intro u v h
  have hf0 : evalP3 f (relabel π (tr3 (E 0 0 + E 0 1) (v • E 0 0 + u • E 0 1) (E 1 1))) = 0 := by
    rw [eval_edgeA_relabel, h, zero_smul]
  have hg0 := hZ _ hf0
  rw [eval_edgeA_relabel] at hg0
  exact smul_E_eq_zero hg0

/-- Report Lemma 3.3 for the edge orbit `(π, π * pv2)`. -/
lemma edge_prop_B {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (π : Equiv.Perm (Fin 3)) :
    ∃ c : F, g π = c * f π ∧ g (π * pv2) = c * f (π * pv2) := by
  apply two_var_prop' (x := f π) (y := f (π * pv2)) (x' := g π) (y' := g (π * pv2))
  intro u v h
  have hf0 : evalP3 f (relabel π (tr3 (E 0 0) (E 0 1 + v • E 1 1) (E 0 1 + u • E 1 1))) = 0 := by
    rw [eval_edgeB_relabel, h, zero_smul]
  have hg0 := hZ _ hf0
  rw [eval_edgeB_relabel] at hg0
  exact smul_E_eq_zero hg0

/-- Report Lemma 3.4 for consecutive triples `(π, π * pv2, π * pv3)`. -/
lemma dist2_prop_A {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (π : Equiv.Perm (Fin 3)) (hfmid : f (π * pv2) = 0) (hgmid : g (π * pv2) = 0) :
    ∃ c : F, g π = c * f π ∧ g (π * pv3) = c * f (π * pv3) := by
  apply two_var_prop' (x := f π) (y := f (π * pv3)) (x' := g π) (y' := g (π * pv3))
  intro q p h
  have hf0 : evalP3 f (relabel π (tr3 (E 0 0) (E 0 1) (p • E 0 0 + q • E 1 1))) = 0 := by
    rw [eval_dist2A_relabel]
    have hred : q * f π + p * (f (π * pv2) + f (π * pv3)) = q * f π + p * f (π * pv3) := by
      rw [hfmid, zero_add]
    rw [hred, h, zero_smul]
  have hg0 := hZ _ hf0
  rw [eval_dist2A_relabel] at hg0
  have hcoeff := smul_E_eq_zero hg0
  rw [hgmid, zero_add] at hcoeff
  exact hcoeff

/-- Report Lemma 3.4 for consecutive triples `(π * pv2, π * pv3, π * pv4)`. -/
lemma dist2_prop_B {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (π : Equiv.Perm (Fin 3)) (hfmid : f (π * pv3) = 0) (hgmid : g (π * pv3) = 0) :
    ∃ c : F, g (π * pv2) = c * f (π * pv2) ∧ g (π * pv4) = c * f (π * pv4) := by
  apply two_var_prop' (x := f (π * pv2)) (y := f (π * pv4))
    (x' := g (π * pv2)) (y' := g (π * pv4))
  intro q p h
  have hf0 : evalP3 f (relabel π (tr3 (p • E 0 0 + q • E 1 1) (E 0 0) (E 1 0))) = 0 := by
    rw [eval_dist2B_relabel]
    have hred : q * f (π * pv2) + p * (f (π * pv3) + f (π * pv4))
        = q * f (π * pv2) + p * f (π * pv4) := by
      rw [hfmid, zero_add]
    rw [hred, h, zero_smul]
  have hg0 := hZ _ hf0
  rw [eval_dist2B_relabel] at hg0
  have hcoeff := smul_E_eq_zero hg0
  rw [hgmid, zero_add] at hcoeff
  exact hcoeff

/-- Report Lemma 3.5 (opposite pair `{123, 321}`). -/
lemma opposite_base {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (hf : ∀ σ : Equiv.Perm (Fin 3), σ ≠ pv1 → σ ≠ pv4 → f σ = 0) :
    ∃ c : F, g pv1 = c * f pv1 ∧ g pv4 = c * f pv4 := by
  have hg : ∀ σ : Equiv.Perm (Fin 3), σ ≠ pv1 → σ ≠ pv4 → g σ = 0 := by
    intro σ h1 h4
    exact support_inclusion f g hZ (hf σ h1 h4)
  have hf2 : f pv2 = 0 := hf pv2 (by decide) (by decide)
  have hf3 : f pv3 = 0 := hf pv3 (by decide) (by decide)
  have hf5 : f pv5 = 0 := hf pv5 (by decide) (by decide)
  have hf6 : f pv6 = 0 := hf pv6 (by decide) (by decide)
  have hg2 : g pv2 = 0 := hg pv2 (by decide) (by decide)
  have hg3 : g pv3 = 0 := hg pv3 (by decide) (by decide)
  have hg5 : g pv5 = 0 := hg pv5 (by decide) (by decide)
  have hg6 : g pv6 = 0 := hg pv6 (by decide) (by decide)
  have hdiag_f : ∀ r0 : F,
      evalP3 f (tr3 (diag2 1 r0) (E 0 1) (E 0 0 + E 1 1))
        = (f pv1 + f pv4 * r0) • (E 0 1 : M2 F) := by
    intro r0
    rw [eval_opp_diag]
    simp [hf2, hf3, hf5, hf6]
  have hdiag_g : ∀ r0 : F,
      evalP3 g (tr3 (diag2 1 r0) (E 0 1) (E 0 0 + E 1 1))
        = (g pv1 + g pv4 * r0) • (E 0 1 : M2 F) := by
    intro r0
    rw [eval_opp_diag]
    simp [hg2, hg3, hg5, hg6]
  by_cases hp : f pv1 = 0
  · by_cases hq : f pv4 = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [support_inclusion f g hZ hp]
      · simp [support_inclusion f g hZ hq]
    · -- p=0, q≠0: support tuple isolates g pv1
      have hf0 : evalP3 f (tr3 (E 0 0) (E 0 1) (E 1 1)) = 0 := by
        rw [eval_support_base, hp, zero_smul]
      have hg0 := hZ _ hf0
      rw [eval_support_base] at hg0
      have hg1 : g pv1 = 0 := smul_E_eq_zero hg0
      refine ⟨g pv4 / f pv4, ?_, ?_⟩
      · simp [hg1, hp]
      · field_simp [hq]
  · by_cases hq : f pv4 = 0
    · -- p≠0, q=0: eval_opp_q isolates g pv4
      have hf0 : evalP3 f (tr3 (E 1 1) (E 0 1) (E 0 0)) = 0 := by
        rw [eval_opp_q, hq, zero_smul]
      have hg0 := hZ _ hf0
      rw [eval_opp_q] at hg0
      have hg4 : g pv4 = 0 := smul_E_eq_zero hg0
      refine ⟨g pv1 / f pv1, ?_, ?_⟩
      · field_simp [hp]
      · simp [hg4, hq]
    · -- both nonzero
      let r0 : F := -f pv1 / f pv4
      have hfzero : evalP3 f (tr3 (diag2 1 r0) (E 0 1) (E 0 0 + E 1 1)) = 0 := by
        rw [hdiag_f r0]
        have : f pv1 + f pv4 * r0 = 0 := by
          simp only [r0]
          field_simp [hq]
          ring
        rw [this, zero_smul]
      have hgzero := hZ _ hfzero
      rw [hdiag_g r0] at hgzero
      have hrel : g pv1 + g pv4 * r0 = 0 := smul_E_eq_zero hgzero
      have hrel' : g pv1 + g pv4 * (-f pv1 / f pv4) = 0 := by
        simpa [r0] using hrel
      refine ⟨g pv1 / f pv1, ?_, ?_⟩
      · field_simp [hp]
      · have hsp : g pv1 * f pv4 = g pv4 * f pv1 := by
          have h2 := congrArg (fun t => t * f pv4) hrel'
          field_simp [hq] at h2
          simp only [mul_zero] at h2
          exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2)
        field_simp [hp]
        simpa [mul_comm] using hsp.symm

end Research.Zpd

namespace Research.Zpd

def mulPv2 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
def mulPv3 : Fin 6 → Fin 6
  | 0 => 2 | 1 => 5 | 2 => 4 | 3 => 1 | 4 => 0 | 5 => 3
def mulPv4 : Fin 6 → Fin 6
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
def mulPv6 : Fin 6 → Fin 6
  | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0
def succ6 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0

lemma permOf_mulPv2 (i : Fin 6) : permOf (mulPv2 i) = permOf i * pv2 := by
  fin_cases i <;> decide
lemma permOf_mulPv3 (i : Fin 6) : permOf (mulPv3 i) = permOf i * pv3 := by
  fin_cases i <;> decide
lemma permOf_mulPv4 (i : Fin 6) : permOf (mulPv4 i) = permOf i * pv4 := by
  fin_cases i <;> decide
lemma permOf_mulPv6 (i : Fin 6) : permOf (mulPv6 i) = permOf i * pv6 := by
  fin_cases i <;> decide

lemma ratio_eq_of_prop {F : Type*} [Field F] {x y x' y' : F}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∃ c : F, x' = c * x ∧ y' = c * y) : x' / x = y' / y := by
  obtain ⟨c, hx', hy'⟩ := h
  rw [hx', hy']
  field_simp [hx, hy]

end Research.Zpd

namespace Research.Zpd

lemma edgeA_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (mulPv6 i)) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (mulPv6 i)) / f (permOf (mulPv6 i)) := by
  apply ratio_eq_of_prop h1 h2
  have h := edge_prop_A f g hZ (permOf i)
  simpa [← permOf_mulPv6 i] using h

lemma edgeB_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (mulPv2 i)) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (mulPv2 i)) / f (permOf (mulPv2 i)) := by
  apply ratio_eq_of_prop h1 h2
  have h := edge_prop_B f g hZ (permOf i)
  simpa [← permOf_mulPv2 i] using h

lemma dist2A_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (hmid : f (permOf (mulPv2 i)) = 0)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (mulPv3 i)) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (mulPv3 i)) / f (permOf (mulPv3 i)) := by
  have hmid' : f (permOf i * pv2) = 0 := by simpa [permOf_mulPv2 i] using hmid
  have hgmid : g (permOf (mulPv2 i)) = 0 := support_inclusion f g hZ hmid
  have hgmid' : g (permOf i * pv2) = 0 := by simpa [permOf_mulPv2 i] using hgmid
  apply ratio_eq_of_prop h1 h2
  have h := dist2_prop_A f g hZ (permOf i) hmid' hgmid'
  simpa [← permOf_mulPv3 i] using h

lemma dist2B_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (hmid : f (permOf (mulPv3 i)) = 0)
    (h1 : f (permOf (mulPv2 i)) ≠ 0) (h2 : f (permOf (mulPv4 i)) ≠ 0) :
    g (permOf (mulPv2 i)) / f (permOf (mulPv2 i))
      = g (permOf (mulPv4 i)) / f (permOf (mulPv4 i)) := by
  have hmid' : f (permOf i * pv3) = 0 := by simpa [permOf_mulPv3 i] using hmid
  have hgmid : g (permOf (mulPv3 i)) = 0 := support_inclusion f g hZ hmid
  have hgmid' : g (permOf i * pv3) = 0 := by simpa [permOf_mulPv3 i] using hgmid
  apply ratio_eq_of_prop h1 h2
  have h := dist2_prop_B f g hZ (permOf i) hmid' hgmid'
  simpa [← permOf_mulPv2 i, ← permOf_mulPv4 i] using h

lemma opposite_prop {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (π : Equiv.Perm (Fin 3))
    (hfsupp : ∀ τ : Equiv.Perm (Fin 3), τ ≠ π → τ ≠ π * pv4 → f τ = 0) :
    ∃ c : F, g π = c * f π ∧ g (π * pv4) = c * f (π * pv4) := by
  let f' : P3 F := permCoeff π f
  let g' : P3 F := permCoeff π g
  have hf' : ∀ τ : Equiv.Perm (Fin 3), τ ≠ pv1 → τ ≠ pv4 → f' τ = 0 := by
    intro τ h1 h4
    have hτ1 : π * τ ≠ π := by
      intro h
      apply h1
      have h2 := congrArg (fun x => π⁻¹ * x) h
      simpa [pv1] using h2
    have hτ4 : π * τ ≠ π * pv4 := by
      intro heq
      apply h4
      have h2 := congrArg (fun x => π⁻¹ * x) heq
      simpa using h2
    exact hfsupp (π * τ) hτ1 hτ4
  have hZ' : ∀ x : Fin 3 → M2 F, evalP3 f' x = 0 → evalP3 g' x = 0 := by
    intro x hx
    have hx' : evalP3 f (relabel π x) = 0 := by
      rw [evalP3_relabel]
      exact hx
    have hg := hZ _ hx'
    rw [evalP3_relabel] at hg
    exact hg
  have h := opposite_base f' g' hZ' hf'
  simpa [f', g', permCoeff, pv1] using h

lemma opp_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (hout : ∀ k : Fin 6, k ≠ i → k ≠ mulPv4 i → f (permOf k) = 0)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (mulPv4 i)) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (mulPv4 i)) / f (permOf (mulPv4 i)) := by
  have hfsupp : ∀ σ : Equiv.Perm (Fin 3), σ ≠ permOf i → σ ≠ permOf i * pv4 → f σ = 0 := by
    intro σ hσi hσ4
    let k : Fin 6 := w.symm σ
    have hk : permOf k = σ := w.apply_symm_apply σ
    rw [← hk]
    apply hout k
    · intro hki
      apply hσi
      rw [← hk, hki]
    · intro hk4
      apply hσ4
      rw [← hk, hk4, permOf_mulPv4]
  have h := opposite_prop f g hZ (permOf i) hfsupp
  apply ratio_eq_of_prop h1 h2
  simpa [permOf_mulPv4 i] using h

end Research.Zpd

namespace Research.Zpd

lemma succ_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (succ6 i)) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (succ6 i)) / f (permOf (succ6 i)) := by
  fin_cases i
  · simpa [succ6, mulPv2] using edgeB_ratio_fin f g hZ 0 h1 h2
  · simpa [succ6, mulPv6] using edgeA_ratio_fin f g hZ 1 h1 h2
  · simpa [succ6, mulPv2] using edgeB_ratio_fin f g hZ 2 h1 h2
  · simpa [succ6, mulPv6] using edgeA_ratio_fin f g hZ 3 h1 h2
  · simpa [succ6, mulPv2] using edgeB_ratio_fin f g hZ 4 h1 h2
  · simpa [succ6, mulPv6] using edgeA_ratio_fin f g hZ 5 h1 h2

lemma dist2_step_ratio_fin {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) (i : Fin 6)
    (hmid : f (permOf (succ6 i)) = 0)
    (h1 : f (permOf i) ≠ 0) (h2 : f (permOf (succ6 (succ6 i))) ≠ 0) :
    g (permOf i) / f (permOf i) = g (permOf (succ6 (succ6 i))) / f (permOf (succ6 (succ6 i))) := by
  fin_cases i
  · simpa [succ6, mulPv2, mulPv3] using dist2A_ratio_fin f g hZ 0 (by simpa [succ6, mulPv2] using hmid) h1 h2
  · simpa [succ6, mulPv2, mulPv3, mulPv4] using dist2B_ratio_fin f g hZ 0 (by simpa [succ6, mulPv3] using hmid) h1 h2
  · simpa [succ6, mulPv2, mulPv3] using dist2A_ratio_fin f g hZ 2 (by simpa [succ6, mulPv2] using hmid) h1 h2
  · simpa [succ6, mulPv2, mulPv3, mulPv4] using dist2B_ratio_fin f g hZ 2 (by simpa [succ6, mulPv3] using hmid) h1 h2
  · simpa [succ6, mulPv2, mulPv3] using dist2A_ratio_fin f g hZ 4 (by simpa [succ6, mulPv2] using hmid) h1 h2
  · simpa [succ6, mulPv2, mulPv3, mulPv4] using dist2B_ratio_fin f g hZ 4 (by simpa [succ6, mulPv3] using hmid) h1 h2

end Research.Zpd

namespace Research.Zpd

def D1 (i j : Fin 6) : Prop := j = succ6 i ∨ i = succ6 j
def D2 (i j : Fin 6) : Prop := j = succ6 (succ6 i) ∨ i = succ6 (succ6 j)
def Opp (i j : Fin 6) : Prop := j = mulPv4 i ∨ i = mulPv4 j

lemma pair_cases_all : ∀ i j : Fin 6, i = j ∨ D1 i j ∨ D2 i j ∨ Opp i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [D1, D2, Opp, succ6, mulPv4]

lemma opp_other_all : ∀ i j k : Fin 6, Opp i j → k ≠ i → k ≠ j →
    (D1 i k ∨ D2 i k) ∧ (D1 k j ∨ D2 k j) := by
  intro i j k hij hki hkj
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [D1, D2, Opp, succ6, mulPv4] at hij hki hkj ⊢

end Research.Zpd

namespace Research.Zpd

/-- Report §3.6 assembly: all supported coefficients have the same ratio. -/
lemma assembly_const {F : Type*} [Field F] (f g : P3 F)
    (hZ : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0)
    (hne : ∃ i0 : Fin 6, f (permOf i0) ≠ 0) :
    ∃ c : F, ∀ i : Fin 6, g (permOf i) = c * f (permOf i) := by
  let S : Fin 6 → Prop := fun i => f (permOf i) ≠ 0
  let r : Fin 6 → F := fun i => g (permOf i) / f (permOf i)
  rcases hne with ⟨i0, hi0⟩
  have hS0 : S i0 := hi0
  have good1 : ∀ i j, D1 i j → S i → S j → r i = r j := by
    intro i j hij hi hj
    rcases hij with h | h
    · subst j
      exact succ_ratio_fin f g hZ i hi hj
    · subst i
      exact (succ_ratio_fin f g hZ j hj hi).symm
  have good2_fwd : ∀ i, S i → S (succ6 (succ6 i)) → r i = r (succ6 (succ6 i)) := by
    intro i hi hj
    by_cases hm : S (succ6 i)
    · exact (good1 i (succ6 i) (Or.inl rfl) hi hm).trans
        (good1 (succ6 i) (succ6 (succ6 i)) (Or.inl rfl) hm hj)
    · have hmidzero : f (permOf (succ6 i)) = 0 := by
        by_contra hne'
        exact hm hne'
      exact dist2_step_ratio_fin f g hZ i hmidzero hi hj
  have good2 : ∀ i j, D2 i j → S i → S j → r i = r j := by
    intro i j hij hi hj
    rcases hij with h | h
    · subst j
      exact good2_fwd i hi hj
    · subst i
      exact (good2_fwd j hj hi).symm
  have good3_fwd : ∀ i, S i → S (mulPv4 i) → r i = r (mulPv4 i) := by
    intro i hi h4
    by_cases hother : ∃ k : Fin 6, k ≠ i ∧ k ≠ mulPv4 i ∧ S k
    · rcases hother with ⟨k, hki, hk4, hk⟩
      have hfacts := opp_other_all i (mulPv4 i) k (Or.inl rfl) hki hk4
      obtain ⟨hik, hkj⟩ := hfacts
      have h1 : r i = r k := by
        rcases hik with h | h
        · exact good1 i k h hi hk
        · exact good2 i k h hi hk
      have h2 : r k = r (mulPv4 i) := by
        rcases hkj with h | h
        · exact good1 k (mulPv4 i) h hk h4
        · exact good2 k (mulPv4 i) h hk h4
      exact h1.trans h2
    · have hout : ∀ k : Fin 6, k ≠ i → k ≠ mulPv4 i → f (permOf k) = 0 := by
        intro k hki hk4
        by_contra hfk
        exact hother ⟨k, hki, hk4, hfk⟩
      exact opp_ratio_fin f g hZ i hout hi h4
  have good3 : ∀ i j, Opp i j → S i → S j → r i = r j := by
    intro i j hij hi hj
    rcases hij with h | h
    · subst j
      exact good3_fwd i hi hj
    · subst i
      exact (good3_fwd j hj hi).symm
  refine ⟨r i0, ?_⟩
  intro i
  by_cases hi : S i
  · have hr : r i = r i0 := by
      have hpart := pair_cases_all i i0
      rcases hpart with h0 | h1 | h2 | h3
      · subst i
        rfl
      · exact good1 i i0 h1 hi hS0
      · exact good2 i i0 h2 hi hS0
      · exact good3 i i0 h3 hi hS0
    have hfne : f (permOf i) ≠ 0 := hi
    have hr' : g (permOf i) / f (permOf i) = r i0 := hr
    have hmul : g (permOf i) = (g (permOf i) / f (permOf i)) * f (permOf i) := by
      field_simp [hfne]
    rw [hmul, hr']
  · have hf0 : f (permOf i) = 0 := by
      by_contra hne'
      exact hi hne'
    have hg0 : g (permOf i) = 0 := support_inclusion f g hZ hf0
    rw [hg0, hf0, mul_zero]

end Research.Zpd

namespace Research.Zpd

theorem P3_nullstellensatz {F : Type*} [Field F] (f g : P3 F)
    (h : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0) :
    ∃ lam : F, g = lam • f := by
  by_cases hf : ∀ σ : Equiv.Perm (Fin 3), f σ = 0
  · have hg : ∀ σ : Equiv.Perm (Fin 3), g σ = 0 := fun σ =>
      support_inclusion f g h (hf σ)
    have hg0 : g = 0 := funext hg
    refine ⟨0, ?_⟩
    simp [hg0]
  · rw [not_forall] at hf
    rcases hf with ⟨σ0, hσ0⟩
    let i0 : Fin 6 := w.symm σ0
    have hi0 : permOf i0 = σ0 := w.apply_symm_apply σ0
    have hS0 : f (permOf i0) ≠ 0 := by simpa [hi0] using hσ0
    obtain ⟨c, hc⟩ := assembly_const f g h ⟨i0, hS0⟩
    refine ⟨c, ?_⟩
    funext σ
    let i : Fin 6 := w.symm σ
    have hi : permOf i = σ := w.apply_symm_apply σ
    have hi' := hc i
    rw [hi] at hi'
    simpa using hi'

theorem P3_nullstellensatz_ZP3 {F : Type*} [Field F] (f g : P3 F)
    (h : ZP3 f ⊆ ZP3 g) : ∃ lam : F, g = lam • f := by
  apply P3_nullstellensatz f g
  intro x hx
  exact h hx

theorem PI23_eq_bot (F : Type*) [Field F] : PI23 F = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  have hfv : ∀ x : Fin 3 → M2 F, evalP3 f x = 0 := hf
  obtain ⟨c, hc⟩ := P3_nullstellensatz (0 : P3 F) f (by
    intro x _
    exact hfv x)
  have hf0 : f = 0 := by simpa using hc
  rw [Submodule.mem_bot]
  exact hf0

end Research.Zpd

namespace Research.Zpd

lemma comm_trace_zero {F : Type*} [Field F] (a b : M2 F) :
    (a * b - b * a) 0 0 + (a * b - b * a) 1 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
  ring

lemma trace_mul_comm {F : Type*} [Field F] (U V : M2 F) :
    (U * V) 0 0 + (U * V) 1 1 = (V * U) 0 0 + (V * U) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma traceless_anticomm {F : Type*} [Field F] (U V : M2 F)
    (hU : U 0 0 + U 1 1 = 0) (hV : V 0 0 + V 1 1 = 0) :
    U * V + V * U =
      ((U * V) 0 0 + (U * V) 1 1) • (1 : M2 F) := by
  have hU1 : U 1 1 = - U 0 0 := by linear_combination hU
  have hV1 : V 1 1 = - V 0 0 := by linear_combination hV
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      hU1, hV1] <;> ring

lemma comm_zero_iff {F : Type*} [Field F] (U V : M2 F)
    (hU : U 0 0 + U 1 1 = 0) (hV : V 0 0 + V 1 1 = 0) :
    U * V = 0 ↔ V * U = 0 := by
  constructor
  · intro h
    have hid := traceless_anticomm U V hU hV
    have htr : (U * V) 0 0 + (U * V) 1 1 = 0 := by simp [h]
    calc V * U = 0 + V * U := (zero_add _).symm
      _ = U * V + V * U := by rw [h]
      _ = ((U * V) 0 0 + (U * V) 1 1) • (1 : M2 F) := hid
      _ = 0 := by rw [htr, zero_smul]
  · intro h
    have hid := traceless_anticomm U V hU hV
    have htr : (U * V) 0 0 + (U * V) 1 1 = 0 := by
      rw [trace_mul_comm U V]
      simp [h]
    calc U * V = U * V + 0 := (add_zero _).symm
      _ = U * V + V * U := by rw [h]
      _ = ((U * V) 0 0 + (U * V) 1 1) • (1 : M2 F) := hid
      _ = 0 := by rw [htr, zero_smul]

/-- Degree-4 witness of report §5.3: `f4 = [x0,x1][x2,x3]`. -/
def f4 {F : Type*} [Field F] (x : Fin 4 → M2 F) : M2 F :=
  (x 0 * x 1 - x 1 * x 0) * (x 2 * x 3 - x 3 * x 2)

/-- Degree-4 witness of report §5.3: `g4 = [x2,x3][x0,x1]`. -/
def g4 {F : Type*} [Field F] (x : Fin 4 → M2 F) : M2 F :=
  (x 2 * x 3 - x 3 * x 2) * (x 0 * x 1 - x 1 * x 0)

/-- Report §5.3 witness: `Z(f4) = Z(g4)` over every field. -/
theorem f4_zero_iff_g4_zero {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    f4 x = 0 ↔ g4 x = 0 := by
  have hU := comm_trace_zero (x 0) (x 1)
  have hV := comm_trace_zero (x 2) (x 3)
  exact comm_zero_iff _ _ hU hV

end Research.Zpd
