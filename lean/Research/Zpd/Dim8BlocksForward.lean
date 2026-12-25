import Research.Zpd.Dim8FactorReduction
import Research.Zpd.Dim8Mixed
import Research.Zpd.Dim8Loop
import Research.Zpd.Dim8SplitLift
import Research.Zpd.Dim8CensusExistence
import Research.Zpd.Dim8WedderburnMalcev

/-!
# Forward classification of the split `M₂(F)`-block strata

This module develops the Peirce-decomposition and dimension arguments needed
for the `M₂(F)`-block branch of the eight-dimensional classification.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace Zpd
namespace Dim8BlocksFwd

noncomputable section

section CompleteOrthogonal

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (e : κ → A)
  (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
  (he_sum : ∑ p : κ, e p = 1)

/-- The Peirce corner of an ideal `I` for a pair of block idempotents. -/
def peirceSub (I : Ideal A) (p q : κ) : Submodule F A where
  carrier := {x : A | x ∈ I ∧ e p * x * e q = x}
  add_mem' := by
    intro x y hx hy
    refine ⟨I.add_mem hx.1 hy.1, ?_⟩
    rw [mul_add, add_mul, hx.2, hy.2]
  zero_mem' := by
    refine ⟨I.zero_mem, ?_⟩
    rw [mul_zero, zero_mul]
  smul_mem' := by
    intro c x hx
    refine ⟨?_, ?_⟩
    · rw [Algebra.smul_def]
      exact I.smul_mem (algebraMap F A c) hx.1
    · let r : A := algebraMap F A c
      have hcent : e p * r = r * e p := (Algebra.commutes c (e p)).symm
      calc e p * (c • x) * e q = e p * (r * x) * e q := by rw [Algebra.smul_def]
        _ = (e p * r) * x * e q := by rw [mul_assoc (e p) r x]
        _ = (r * e p) * x * e q := by rw [hcent]
        _ = r * (e p * x * e q) := by noncomm_ring
        _ = r * x := by rw [hx.2]
        _ = c • x := by rw [Algebra.smul_def]


/-- The F-submodule underlying an ideal. -/
def idealSubmoduleF (I : Ideal A) : Submodule F A :=
  (I : Submodule A A).restrictScalars F

lemma mem_idealSubmoduleF {I : Ideal A} {x : A} :
    x ∈ idealSubmoduleF (F := F) I ↔ x ∈ I := Iff.rfl

lemma he_idem (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (p : κ) : e p * e p = e p := by
  have h := hmul p p
  rw [if_pos rfl] at h
  exact h

lemma he_orth (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {p q : κ} (h : p ≠ q) : e p * e q = 0 := by
  have h' := hmul p q
  rw [if_neg h] at h'
  exact h' 

/-- Every element of an ideal has its Peirce components in the corners. -/
def peirceComponent (I : Ideal A) [I.IsTwoSided]
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (p q : κ) (z : idealSubmoduleF (F := F) I) :
    peirceSub (F := F) e I p q :=
  ⟨e p * (z : A) * e q,
    ⟨by
      have h1 : (z : A) * e q ∈ I := I.mul_mem_right (e q) z.2
      have h2 : e p * ((z : A) * e q) ∈ I := I.mul_mem_left (e p) h1
      simpa only [mul_assoc] using h2, by
      calc e p * (e p * (z : A) * e q) * e q
          = (e p * e p) * (z : A) * (e q * e q) := by noncomm_ring
        _ = e p * (z : A) * e q := by
          rw [he_idem e hmul p, he_idem e hmul q]⟩⟩

/-- Peirce decomposition of an ideal along a complete orthogonal family of
block idempotents. -/
noncomputable def peirceEquiv (I : Ideal A) [I.IsTwoSided]
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (hsum : ∑ p : κ, e p = 1) :
    idealSubmoduleF (F := F) I ≃ₗ[F]
      (∀ p : κ, ∀ q : κ, peirceSub (F := F) e I p q) where
  toFun := fun z p q => peirceComponent (F := F) e I hmul p q z
  invFun f :=
    ⟨∑ p : κ, ∑ q : κ, (f p q : A), by
      rw [mem_idealSubmoduleF]
      exact I.sum_mem (fun p _ => I.sum_mem (fun q _ => (f p q).2.1))⟩
  map_add' := by
    intro z w
    funext p q
    apply Subtype.ext
    change e p * ((z : A) + (w : A)) * e q =
      e p * (z : A) * e q + e p * (w : A) * e q
    noncomm_ring
  map_smul' := by
    intro c z
    funext p q
    apply Subtype.ext
    change e p * (c • (z : A)) * e q = c • (e p * (z : A) * e q)
    rw [Algebra.smul_def, Algebra.smul_def]
    let r : A := algebraMap F A c
    calc e p * (r * (z : A)) * e q
        = (e p * r) * (z : A) * e q := by rw [mul_assoc (e p) r (z : A)]
      _ = (r * e p) * (z : A) * e q := by rw [← Algebra.commutes c (e p)]
      _ = r * (e p * (z : A) * e q) := by noncomm_ring
  left_inv := by
    intro z
    apply Subtype.ext
    change (∑ p : κ, ∑ q : κ, e p * (z : A) * e q) = (z : A)
    calc
      (∑ p : κ, ∑ q : κ, e p * (z : A) * e q)
          = ∑ p : κ, e p * (z : A) * (∑ q : κ, e q) := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.mul_sum]
      _ = ∑ p : κ, e p * (z : A) := by rw [hsum]; simp only [mul_one]
      _ = (∑ p : κ, e p) * (z : A) := by rw [Finset.sum_mul]
      _ = (z : A) := by rw [hsum, one_mul]
  right_inv := by
    intro f
    funext p q
    apply Subtype.ext
    change e p * (∑ a : κ, ∑ b : κ, (f a b : A)) * e q = (f p q : A)
    have hpush :
        e p * (∑ a : κ, ∑ b : κ, (f a b : A)) * e q =
          ∑ a : κ, ∑ b : κ, e p * (f a b : A) * e q := by
      calc
        e p * (∑ a : κ, ∑ b : κ, (f a b : A)) * e q
            = ∑ a : κ, e p * (∑ b : κ, (f a b : A)) * e q := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ a : κ, ∑ b : κ, e p * (f a b : A) * e q := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              calc
                e p * (∑ b : κ, (f a b : A)) * e q
                    = e p * ((∑ b : κ, (f a b : A)) * e q) := by rw [mul_assoc]
                _ = e p * (∑ b : κ, (f a b : A) * e q) := by rw [Finset.sum_mul]
                _ = ∑ b : κ, e p * ((f a b : A) * e q) := by rw [Finset.mul_sum]
                _ = ∑ b : κ, e p * (f a b : A) * e q := by
                      refine Finset.sum_congr rfl (fun b _ => ?_)
                      rw [mul_assoc]
    rw [hpush]
    have hzero_left {a b : κ} (ha : a ≠ p) :
        e p * (f a b : A) * e q = 0 := by
      have h := (f a b).2.2
      calc e p * (f a b : A) * e q
          = e p * (e a * (f a b : A) * e b) * e q := by rw [h]
        _ = (e p * e a) * (f a b : A) * (e b * e q) := by noncomm_ring
        _ = 0 := by rw [he_orth e hmul (Ne.symm ha), zero_mul, zero_mul]
    have hzero_right {a b : κ} (hb : b ≠ q) :
        e p * (f a b : A) * e q = 0 := by
      have h := (f a b).2.2
      calc e p * (f a b : A) * e q
          = e p * (e a * (f a b : A) * e b) * e q := by rw [h]
        _ = (e p * e a) * (f a b : A) * (e b * e q) := by noncomm_ring
        _ = 0 := by rw [he_orth e hmul hb, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · exact (f p q).2.2
      · intro b _ hb
        exact hzero_right hb
      · intro hq
        exact absurd (Finset.mem_univ q) hq
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      exact hzero_left ha
    · intro hp
      exact absurd (Finset.mem_univ p) hp

/-- In the Peirce decomposition, the component of a sum of corner elements is
the corresponding corner element. -/
lemma peirceSub_mul_mem {I : Ideal A} [I.IsTwoSided]
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {p q r s : κ} {x y : A}
    (hx : x ∈ peirceSub (F := F) e I p q)
    (hy : y ∈ peirceSub (F := F) e I r s) (hqr : q = r) :
    x * y ∈ peirceSub (F := F) e I p s := by
  subst hqr
  refine ⟨?_, ?_⟩
  · exact Ideal.mul_le_left (I := I) (J := I) (Ideal.mul_mem_mul hx.1 hy.1)
  · have hxy : (e p * x * e q) * (e q * y * e s) = x * y := by
      rw [hx.2, hy.2]
    rw [← hxy]
    calc e p * ((e p * x * e q) * (e q * y * e s)) * e s
        = (e p * e p) * x * (e q * e q) * y * (e s * e s) := by
          noncomm_ring
      _ = e p * x * e q * y * e s := by
          rw [he_idem e hmul p, he_idem e hmul q, he_idem e hmul s]
      _ = (e p * x * e q) * (e q * y * e s) := by
          symm
          calc (e p * x * e q) * (e q * y * e s)
              = e p * x * (e q * e q) * y * e s := by noncomm_ring
            _ = e p * x * e q * y * e s := by rw [he_idem e hmul q]

lemma peirceSub_mul_eq_zero {I : Ideal A}
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {p q r s : κ} {x y : A}
    (hx : x ∈ peirceSub (F := F) e I p q)
    (hy : y ∈ peirceSub (F := F) e I r s) (hqr : q ≠ r) :
    x * y = 0 := by
  calc x * y = (e p * x * e q) * (e r * y * e s) := by rw [hx.2, hy.2]
    _ = (e p * x) * (e q * e r) * (y * e s) := by noncomm_ring
    _ = 0 := by rw [he_orth e hmul hqr, mul_zero, zero_mul]
/-- Dimension of an ideal is the sum of the dimensions of its Peirce corners. -/
lemma finrank_ideal_eq_sum_peirce (I : Ideal A) [I.IsTwoSided]
    [FiniteDimensional F A]
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (hsum : ∑ p : κ, e p = 1) :
    Module.finrank F (idealSubmoduleF (F := F) I) =
      ∑ p : κ, ∑ q : κ, Module.finrank F (peirceSub (F := F) e I p q) := by
  calc Module.finrank F (idealSubmoduleF (F := F) I)
      = Module.finrank F (∀ p : κ, ∀ q : κ, peirceSub (F := F) e I p q) :=
        (peirceEquiv (F := F) e I hmul hsum).finrank_eq
    _ = ∑ p : κ, Module.finrank F (∀ q : κ, peirceSub (F := F) e I p q) := by
        rw [Module.finrank_pi_fintype]
    _ = ∑ p : κ, ∑ q : κ, Module.finrank F (peirceSub (F := F) e I p q) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Module.finrank_pi_fintype]

end CompleteOrthogonal

section FinrankBounds

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- A submodule containing a nonzero element has dimension at least one. -/
lemma one_le_finrank_of_mem_ne_zero {W : Submodule F A} {x : A}
    (hx : x ∈ W) (hx0 : x ≠ 0) : 1 ≤ Module.finrank F W := by
  let f : F →ₗ[F] W :=
    { toFun := fun c => ⟨c • x, W.smul_mem c hx⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        change (c + d) • x = c • x + d • x
        rw [add_smul]
      map_smul' := by
        intro r c
        apply Subtype.ext
        change (r * c) • x = r • (c • x)
        rw [smul_smul] }
  have hinj : Function.Injective f := by
    intro c d hcd
    have hval : c • x = d • x := congrArg Subtype.val hcd
    have hsub : (c - d) • x = 0 := by
      rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hxzero
    · exact sub_eq_zero.mp hc
    · exact absurd hxzero hx0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hle
  exact hle

/-- Two linearly independent elements of a submodule force dimension at least
two. -/
lemma two_le_finrank_of_pair_indep {W : Submodule F A} {u v : A}
    (huW : u ∈ W) (hvW : v ∈ W)
    (hlin : ∀ c d : F, c • u + d • v = 0 → c = 0 ∧ d = 0) :
    2 ≤ Module.finrank F W := by
  let f : F × F →ₗ[F] W :=
    { toFun := fun p =>
        ⟨p.1 • u + p.2 • v, W.add_mem (W.smul_mem p.1 huW) (W.smul_mem p.2 hvW)⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        change (p.1 + q.1) • u + (p.2 + q.2) • v =
          (p.1 • u + p.2 • v) + (q.1 • u + q.2 • v)
        rw [add_smul, add_smul]
        abel
      map_smul' := by
        intro r p
        apply Subtype.ext
        change (r • p).1 • u + (r • p).2 • v = r • (p.1 • u + p.2 • v)
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul] }
  have hinj : Function.Injective f := by
    intro p q hpq
    have hval : p.1 • u + p.2 • v = q.1 • u + q.2 • v :=
      congrArg Subtype.val hpq
    have hzero : (p.1 - q.1) • u + (p.2 - q.2) • v = 0 := by
      rw [sub_smul, sub_smul]
      calc (p.1 • u - q.1 • u) + (p.2 • v - q.2 • v)
          = (p.1 • u + p.2 • v) - (q.1 • u + q.2 • v) := by abel
        _ = 0 := by rw [hval, sub_self]
    obtain ⟨h1, h2⟩ := hlin (p.1 - q.1) (p.2 - q.2) hzero
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank F (F × F) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hdom] at hle
  exact hle

/-- A left idempotent projection separates two nonzero vectors into linearly
independent vectors. -/
lemma pair_indep_of_left_idem {P u v : A}
    (huP : P * u = u) (hvP : P * v = 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∀ c d : F, c • u + d • v = 0 → c = 0 ∧ d = 0 := by
  intro c d hcd
  have hPcd : P * (c • u + d • v) = 0 := by rw [hcd, mul_zero]
  rw [mul_add, mul_smul_comm, mul_smul_comm, huP, hvP, smul_zero, add_zero] at hPcd
  have hc : c = 0 := by
    rcases smul_eq_zero.mp hPcd with h | h
    · exact h
    · exact absurd h hu0
  refine ⟨hc, ?_⟩
  rw [hc, zero_smul, zero_add] at hcd
  rcases smul_eq_zero.mp hcd with h | h
  · exact h
  · exact absurd h hv0

/-- A right idempotent projection separates two nonzero vectors into linearly
independent vectors. -/
lemma pair_indep_of_right_idem {P u v : A}
    (huP : u * P = u) (hvP : v * P = 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∀ c d : F, c • u + d • v = 0 → c = 0 ∧ d = 0 := by
  intro c d hcd
  have hPcd : (c • u + d • v) * P = 0 := by rw [hcd, zero_mul]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, huP, hvP, smul_zero, add_zero] at hPcd
  have hc : c = 0 := by
    rcases smul_eq_zero.mp hPcd with h | h
    · exact h
    · exact absurd h hu0
  refine ⟨hc, ?_⟩
  rw [hc, zero_smul, zero_add] at hcd
  rcases smul_eq_zero.mp hcd with h | h
  · exact h
  · exact absurd h hv0

/-- If a finite-dimensional submodule has dimension one and contains a nonzero
element `x`, every element of the submodule is a scalar multiple of `x`. -/
lemma exists_smul_eq_of_finrank_eq_one {W : Submodule F A}
    (hW : Module.finrank F W = 1) {x : A} (hxW : x ∈ W) (hx0 : x ≠ 0)
    {y : A} (hyW : y ∈ W) : ∃ c : F, c • x = y := by
  by_contra hno
  push Not at hno
  have hy0 : y ≠ 0 := by
    intro hy
    exact hno 0 (by rw [zero_smul, hy])
  have hlin : ∀ c d : F, c • x + d • y = 0 → c = 0 ∧ d = 0 := by
    intro c d hcd
    have hc : c = 0 := by
      by_contra hcne
      have hx_eq : c • x = -(d • y) := by
        calc c • x = (c • x + d • y) - d • y := by abel
          _ = -(d • y) := by rw [hcd, zero_sub]
      have hx_scaled : x = (-(c⁻¹ * d)) • y := by
        calc x = c⁻¹ • (c • x) := by
              rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
          _ = c⁻¹ • (-(d • y)) := by rw [hx_eq]
          _ = -((c⁻¹ * d) • y) := by rw [smul_neg, smul_smul]
          _ = (-(c⁻¹ * d)) • y := (neg_smul (c⁻¹ * d) y).symm
      have hcoef : -(c⁻¹ * d) ≠ 0 := by
        intro hzero
        apply hx0
        rw [hx_scaled, hzero, zero_smul]
      have hy_scaled : y = (-(c⁻¹ * d))⁻¹ • x := by
        calc y = (-(c⁻¹ * d))⁻¹ • ((-(c⁻¹ * d)) • y) := by
              rw [smul_smul, inv_mul_cancel₀ hcoef, one_smul]
          _ = (-(c⁻¹ * d))⁻¹ • x := by rw [← hx_scaled]
      exact hno _ (hy_scaled.symm)
    refine ⟨hc, ?_⟩
    rw [hc, zero_smul, zero_add] at hcd
    rcases smul_eq_zero.mp hcd with h | h
    · exact h
    · exact absurd h hy0
  have h2 := two_le_finrank_of_pair_indep hxW hyW hlin
  rw [hW] at h2
  norm_num at h2

end FinrankBounds

section BlockSetup

variable {F : Type*} [Field F]

/-- The split semisimple algebra `M₂(F) × F^t`. -/
abbrev BlockQuot (F : Type*) [Field F] (t : ℕ) : Type _ :=
  Matrix (Fin 2) (Fin 2) F × (Fin t → F)

/-- The `Field`-factor idempotent function at `i`. -/
noncomputable def fieldOne (t : ℕ) (i : Fin t) : Fin t → F :=
  Pi.single i (1 : F)

@[simp] lemma fieldOne_apply (t : ℕ) (i c : Fin t) :
    fieldOne (F := F) t i c = if c = i then 1 else 0 := by
  simp only [fieldOne, Pi.single_apply]

/-- The `Option`-indexed block identities of `M₂(F) × F^t`: `none` is the
whole matrix factor, and `some i` is the `i`-th field factor. -/
noncomputable def blockComp (t : ℕ) : Option (Fin t) → BlockQuot F t
  | none => (1, 0)
  | some i => (0, fieldOne (F := F) t i)

lemma blockComp_none_mul_some (t : ℕ) (i : Fin t) :
    blockComp (F := F) t none * blockComp (F := F) t (some i) = 0 := by
  apply Prod.ext
  · change (1 * (0 : Matrix (Fin 2) (Fin 2) F)) = 0
    exact mul_zero 1
  · funext c
    change (0 : Fin t → F) c * (fieldOne (F := F) t i) c = 0
    exact zero_mul _

lemma blockComp_some_mul_none (t : ℕ) (i : Fin t) :
    blockComp (F := F) t (some i) * blockComp (F := F) t none = 0 := by
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) * 1 = 0
    exact zero_mul 1
  · funext c
    change (fieldOne (F := F) t i) c * (0 : Fin t → F) c = 0
    exact mul_zero _

lemma blockComp_some_mul_some (t : ℕ) (i j : Fin t) :
    blockComp (F := F) t (some i) * blockComp (F := F) t (some j) =
      if i = j then blockComp (F := F) t (some i) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    apply Prod.ext
    · change (0 : Matrix (Fin 2) (Fin 2) F) * 0 = 0
      exact zero_mul 0
    · funext c
      change (fieldOne (F := F) t i) c * (fieldOne (F := F) t i) c =
        (fieldOne (F := F) t i) c
      simp only [fieldOne_apply]
      by_cases hc : c = i
      · subst hc
        simp only [if_true, mul_one]
      · simp only [if_neg hc, mul_zero]
  · rw [if_neg hij]
    apply Prod.ext
    · change (0 : Matrix (Fin 2) (Fin 2) F) * 0 = 0
      exact zero_mul 0
    · funext c
      change (fieldOne (F := F) t i) c * (fieldOne (F := F) t j) c = 0
      simp only [fieldOne_apply]
      by_cases hci : c = i
      · subst hci
        simp only [if_true, if_neg hij, one_mul, mul_zero]
      · simp only [if_neg hci, zero_mul]

lemma blockComp_mul (t : ℕ) (o p : Option (Fin t)) :
    blockComp (F := F) t o * blockComp (F := F) t p =
      if o = p then blockComp (F := F) t o else 0 := by
  cases o with
  | none =>
    cases p with
    | none =>
      change ((1 : Matrix (Fin 2) (Fin 2) F) * 1, (0 : Fin t → F) * 0) =
        if none = none then ((1, 0) : BlockQuot F t) else 0
      rw [if_pos rfl]
      apply Prod.ext
      · change (1 : Matrix (Fin 2) (Fin 2) F) * 1 = 1
        exact mul_one 1
      · funext c
        change (0 : Fin t → F) c * (0 : Fin t → F) c = 0
        exact mul_zero _
    | some j =>
      rw [if_neg (by intro h; cases h)]
      exact blockComp_none_mul_some (F := F) t j
  | some i =>
    cases p with
    | none =>
      rw [if_neg (by intro h; cases h)]
      exact blockComp_some_mul_none (F := F) t i
    | some j =>
      simpa only [Option.some.injEq] using blockComp_some_mul_some (F := F) t i j

lemma blockComp_sum (t : ℕ) :
    ∑ o : Option (Fin t), blockComp (F := F) t o = 1 := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_one, blockComp,
      Finset.sum_const_zero, add_zero]
  · funext c
    simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_one, blockComp, fieldOne,
      Finset.sum_apply, Pi.single_apply, Pi.one_apply, zero_add]
    rw [Finset.sum_eq_single c]
    · rw [if_pos rfl]
    · intro i _ hci
      rw [if_neg (Ne.symm hci)]
    · intro hc
      exact absurd (Finset.mem_univ c) hc

end BlockSetup

section LiftedMatrixUnits

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] {t : ℕ}

/-- The standard matrix units of the lifted `M₂(F)` block and the block
identity `e0` of the whole factor. -/
structure Mat2Units (A : Type*) [Ring A] where
  e0 : A
  P : A
  Q : A
  U : A
  V : A
  sum_PQ : P + Q = e0
  PP : P * P = P
  QQ : Q * Q = Q
  PQ : P * Q = 0
  QP : Q * P = 0
  UV : U * V = P
  VU : V * U = Q
  PU : P * U = U
  UQ : U * Q = U
  UP : U * P = 0
  QU : Q * U = 0
  PV : P * V = 0
  QV : Q * V = V
  VP : V * P = V
  VQ : V * Q = 0

/-- Lift the matrix units of `M₂(F) × F^t` through an algebra homomorphism
`σ`. -/
noncomputable def liftE (σ : BlockQuot F t →ₐ[F] A) (i j : Fin 2) : A :=
  σ (Dim8Blocks.bE (F := F) (ι := Fin t) i j)

lemma liftE_mul (σ : BlockQuot F t →ₐ[F] A) (i j k l : Fin 2) :
    liftE σ i j * liftE σ k l = if j = k then liftE σ i l else 0 := by
  dsimp only [liftE]
  rw [← map_mul, Dim8Blocks.bE_mul_bE]
  split_ifs with h
  · rfl
  · exact map_zero σ

lemma bE_zero_zero_add_bE_one_one (t : ℕ) :
    Dim8Blocks.bE (F := F) (ι := Fin t) 0 0 +
      Dim8Blocks.bE (F := F) (ι := Fin t) 1 1 = (1, 0) := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dim8Blocks.bE, Matrix.one_apply]
  · funext c
    simp [Dim8Blocks.bE]

noncomputable def liftedM2 (σ : BlockQuot F t →ₐ[F] A) : Mat2Units A where
  e0 := σ ((1, 0) : BlockQuot F t)
  P := liftE σ 0 0
  Q := liftE σ 1 1
  U := liftE σ 0 1
  V := liftE σ 1 0
  sum_PQ := by
    dsimp only [liftE]
    rw [← map_add]
    exact congrArg σ (bE_zero_zero_add_bE_one_one t)
  PP := by
    rw [liftE_mul]
    rfl
  QQ := by
    rw [liftE_mul]
    rfl
  PQ := by
    rw [liftE_mul]
    rfl
  QP := by
    rw [liftE_mul]
    rfl
  UV := by
    rw [liftE_mul]
    rfl
  VU := by
    rw [liftE_mul]
    rfl
  PU := by
    rw [liftE_mul]
    rfl
  UQ := by
    rw [liftE_mul]
    rfl
  UP := by
    rw [liftE_mul]
    rfl
  QU := by
    rw [liftE_mul]
    rfl
  PV := by
    rw [liftE_mul]
    rfl
  QV := by
    rw [liftE_mul]
    rfl
  VP := by
    rw [liftE_mul]
    rfl
  VQ := by
    rw [liftE_mul]
    rfl

lemma liftedM2_e0 (σ : BlockQuot F t →ₐ[F] A) :
    (liftedM2 σ).e0 = σ ((1, 0) : BlockQuot F t) := rfl

end LiftedMatrixUnits

section PeirceBlockBounds

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {e : κ → A}

/-- A Peirce-corner element is fixed by left multiplication by its first block
idempotent. -/
lemma peirce_left_of_mem (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} {p q : κ} {x : A}
    (hx : x ∈ peirceSub (F := F) e I p q) : e p * x = x := by
  have h := hx.2
  calc e p * x = e p * (e p * x * e q) := by rw [h]
    _ = (e p * e p) * x * e q := by noncomm_ring
    _ = e p * x * e q := by rw [he_idem e he_mul p]
    _ = x := h

/-- A Peirce-corner element is fixed by right multiplication by its second
block idempotent. -/
lemma peirce_right_of_mem (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} {p q : κ} {x : A}
    (hx : x ∈ peirceSub (F := F) e I p q) : x * e q = x := by
  have h := hx.2
  calc x * e q = (e p * x * e q) * e q := by rw [h]
    _ = e p * x * (e q * e q) := by noncomm_ring
    _ = e p * x * e q := by rw [he_idem e he_mul q]
    _ = x := h

lemma Mat2Units.e0_mul_P (M : Mat2Units A) : M.e0 * M.P = M.P := by
  rw [← M.sum_PQ, add_mul, M.PP, M.QP, add_zero]

lemma Mat2Units.e0_mul_Q (M : Mat2Units A) : M.e0 * M.Q = M.Q := by
  rw [← M.sum_PQ, add_mul, M.PQ, M.QQ, zero_add]

lemma Mat2Units.e0_mul_U (M : Mat2Units A) : M.e0 * M.U = M.U := by
  rw [← M.sum_PQ, add_mul, M.PU, M.QU, add_zero]

lemma Mat2Units.e0_mul_V (M : Mat2Units A) : M.e0 * M.V = M.V := by
  rw [← M.sum_PQ, add_mul, M.PV, M.QV, zero_add]

lemma Mat2Units.P_mul_e0 (M : Mat2Units A) : M.P * M.e0 = M.P := by
  rw [← M.sum_PQ, mul_add, M.PP, M.PQ, add_zero]

lemma Mat2Units.Q_mul_e0 (M : Mat2Units A) : M.Q * M.e0 = M.Q := by
  rw [← M.sum_PQ, mul_add, M.QP, M.QQ, zero_add]

lemma Mat2Units.U_mul_e0 (M : Mat2Units A) : M.U * M.e0 = M.U := by
  rw [← M.sum_PQ, mul_add, M.UP, M.UQ, zero_add]

lemma Mat2Units.V_mul_e0 (M : Mat2Units A) : M.V * M.e0 = M.V := by
  rw [← M.sum_PQ, mul_add, M.VP, M.VQ, add_zero]

/-- Left multiplication by an element of the lifted matrix block preserves the
`none → some i` Peirce corner of an ideal. -/
lemma left_mul_mem_cross_left {I : Ideal A} [I.IsTwoSided] {t : ℕ}
    {eO : Option (Fin t) → A}
    (hmulO : ∀ p q : Option (Fin t), eO p * eO q = if p = q then eO p else 0)
    (M : Mat2Units A) (h_e0 : M.e0 = eO none) {i : Fin t} {x a : A}
    (hx : x ∈ peirceSub (F := F) eO I none (some i))
    (he0a : M.e0 * a = a) :
    a * x ∈ peirceSub (F := F) eO I none (some i) := by
  refine ⟨I.mul_mem_left a hx.1, ?_⟩
  have hxr : x * eO (some i) = x := peirce_right_of_mem hmulO hx
  have he0x : eO none = M.e0 := h_e0.symm
  calc eO none * (a * x) * eO (some i)
      = M.e0 * (a * x) * eO (some i) := by rw [he0x]
    _ = (M.e0 * a) * x * eO (some i) := by noncomm_ring
    _ = a * x * eO (some i) := by rw [he0a]
    _ = a * (x * eO (some i)) := by rw [mul_assoc]
    _ = a * x := by rw [hxr]

/-- Right multiplication by an element of the lifted matrix block preserves the
`some i → none` Peirce corner of an ideal. -/
lemma right_mul_mem_cross_right {I : Ideal A} [I.IsTwoSided] {t : ℕ}
    {eO : Option (Fin t) → A}
    (hmulO : ∀ p q : Option (Fin t), eO p * eO q = if p = q then eO p else 0)
    (M : Mat2Units A) (h_e0 : M.e0 = eO none) {i : Fin t} {x a : A}
    (hx : x ∈ peirceSub (F := F) eO I (some i) none)
    (ha : a * M.e0 = a) :
    x * a ∈ peirceSub (F := F) eO I (some i) none := by
  refine ⟨I.mul_mem_right a hx.1, ?_⟩
  have hxl : eO (some i) * x = x := peirce_left_of_mem hmulO hx
  have he0x : eO none = M.e0 := h_e0.symm
  calc eO (some i) * (x * a) * eO none
      = (eO (some i) * x) * a * M.e0 := by rw [he0x]; noncomm_ring
    _ = x * a * M.e0 := by rw [hxl]
    _ = x * (a * M.e0) := by rw [mul_assoc]
    _ = x * a := by rw [ha]

/-- A nonzero `M₂(F)`-to-field corner has dimension at least two. -/
lemma cross_left_dim_ge_two {I : Ideal A} [I.IsTwoSided] {t : ℕ}
    {eO : Option (Fin t) → A}
    (hmulO : ∀ p q : Option (Fin t), eO p * eO q = if p = q then eO p else 0)
    (M : Mat2Units A) (h_e0 : M.e0 = eO none) {i : Fin t} {z : A}
    (hzW : z ∈ peirceSub (F := F) eO I none (some i)) (hz0 : z ≠ 0) :
    2 ≤ Module.finrank F (peirceSub (F := F) eO I none (some i)) := by
  classical
  let W := peirceSub (F := F) eO I none (some i)
  have hz_left : eO none * z = z := peirce_left_of_mem hmulO hzW
  have hz_right : z * eO (some i) = z := peirce_right_of_mem hmulO hzW
  have hsum_e : M.P + M.Q = eO none := M.sum_PQ.trans h_e0
  have hz_split : M.P * z + M.Q * z = z := by
    have h1 : (M.P + M.Q) * z = z := by rw [hsum_e, hz_left]
    rw [add_mul] at h1
    exact h1
  by_cases hPz : M.P * z = 0
  · have hQz : M.Q * z = z := by
      rw [hPz, zero_add] at hz_split
      exact hz_split
    have hUzW : M.U * z ∈ W :=
      left_mul_mem_cross_left hmulO M h_e0 hzW M.e0_mul_U
    have hUz0 : M.U * z ≠ 0 := by
      intro hUzero
      have h := congrArg (fun w => M.V * w) hUzero
      rw [mul_zero, ← mul_assoc, M.VU, hQz] at h
      exact hz0 h
    have hPV : M.P * (M.U * z) = M.U * z := by
      rw [← mul_assoc, M.PU]
    have hPz0 : M.P * z = 0 := hPz
    have hlin := pair_indep_of_left_idem (F := F) (P := M.P) (u := M.U * z) (v := z)
      hPV hPz0 hUz0 hz0
    exact two_le_finrank_of_pair_indep (F := F) hUzW hzW hlin
  · have hPzW : M.P * z ∈ W :=
      left_mul_mem_cross_left hmulO M h_e0 hzW M.e0_mul_P
    have hVzW : M.V * z ∈ W :=
      left_mul_mem_cross_left hmulO M h_e0 hzW M.e0_mul_V
    have hVz0 : M.V * z ≠ 0 := by
      intro hVzero
      have h := congrArg (fun w => M.U * w) hVzero
      rw [mul_zero, ← mul_assoc, M.UV] at h
      exact hPz h
    have hPP : M.P * (M.P * z) = M.P * z := by
      rw [← mul_assoc, M.PP]
    have hPVzero : M.P * (M.V * z) = 0 := by
      rw [← mul_assoc, M.PV, zero_mul]
    have hlin := pair_indep_of_left_idem (F := F) (P := M.P) (u := M.P * z) (v := M.V * z)
      hPP hPVzero hPz hVz0
    exact two_le_finrank_of_pair_indep (F := F) hPzW hVzW hlin

/-- A nonzero field-to-`M₂(F)` corner has dimension at least two. -/
lemma cross_right_dim_ge_two {I : Ideal A} [I.IsTwoSided] {t : ℕ}
    {eO : Option (Fin t) → A}
    (hmulO : ∀ p q : Option (Fin t), eO p * eO q = if p = q then eO p else 0)
    (M : Mat2Units A) (h_e0 : M.e0 = eO none) {i : Fin t} {z : A}
    (hzW : z ∈ peirceSub (F := F) eO I (some i) none) (hz0 : z ≠ 0) :
    2 ≤ Module.finrank F (peirceSub (F := F) eO I (some i) none) := by
  classical
  let W := peirceSub (F := F) eO I (some i) none
  have hz_left : eO (some i) * z = z := peirce_left_of_mem hmulO hzW
  have hz_right : z * eO none = z := peirce_right_of_mem hmulO hzW
  have hsum_e : M.P + M.Q = eO none := M.sum_PQ.trans h_e0
  have hz_split : z * M.P + z * M.Q = z := by
    have h1 : z * (M.P + M.Q) = z := by rw [hsum_e, hz_right]
    rw [mul_add] at h1
    exact h1
  by_cases hzP : z * M.P = 0
  · have hzQ : z * M.Q = z := by
      rw [hzP, zero_add] at hz_split
      exact hz_split
    have hzVW : z * M.V ∈ W :=
      right_mul_mem_cross_right hmulO M h_e0 hzW M.V_mul_e0
    have hzV0 : z * M.V ≠ 0 := by
      intro hVzero
      have h := congrArg (fun w => w * M.U) hVzero
      rw [zero_mul, mul_assoc, M.VU, hzQ] at h
      exact hz0 h
    have hVP : (z * M.V) * M.P = z * M.V := by
      rw [mul_assoc, M.VP]
    have hlin := pair_indep_of_right_idem (F := F) (P := M.P) (u := z * M.V) (v := z)
      hVP hzP hzV0 hz0
    exact two_le_finrank_of_pair_indep (F := F) hzVW hzW hlin
  · have hzPW : z * M.P ∈ W :=
      right_mul_mem_cross_right hmulO M h_e0 hzW M.P_mul_e0
    have hzUW : z * M.U ∈ W :=
      right_mul_mem_cross_right hmulO M h_e0 hzW M.U_mul_e0
    have hzU0 : z * M.U ≠ 0 := by
      intro hUzero
      have h := congrArg (fun w => w * M.V) hUzero
      rw [zero_mul, mul_assoc, M.UV] at h
      exact hzP h
    have hzPP : (z * M.P) * M.P = z * M.P := by
      rw [mul_assoc, M.PP]
    have hzUP : (z * M.U) * M.P = 0 := by
      rw [mul_assoc, M.UP, mul_zero]
    have hlin := pair_indep_of_right_idem (F := F) (P := M.P) (u := z * M.P) (v := z * M.U)
      hzPP hzUP hzP hzU0
    exact two_le_finrank_of_pair_indep (F := F) hzPW hzUW hlin

end PeirceBlockBounds

section PeirceZeroCorners

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {e : κ → A}

/-- A Peirce corner of dimension zero is the zero submodule. -/
lemma peirceSub_eq_bot_of_finrank_zero
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} {p q : κ}
    (h0 : Module.finrank F (peirceSub (F := F) e I p q) = 0) :
    peirceSub (F := F) e I p q = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  have h1 := one_le_finrank_of_mem_ne_zero (W := peirceSub (F := F) e I p q) hx hx0
  rw [h0] at h1
  norm_num at h1

/-- Any element of a zero-dimensional Peirce corner is zero. -/
lemma eq_zero_of_mem_peirceSub_of_finrank_zero
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} {p q : κ} {x : A}
    (h0 : Module.finrank F (peirceSub (F := F) e I p q) = 0)
    (hx : x ∈ peirceSub (F := F) e I p q) : x = 0 := by
  have hbot := peirceSub_eq_bot_of_finrank_zero (F := F) he_mul h0
  have hx' : x ∈ (⊥ : Submodule F A) := by
    rw [← hbot]
    exact hx
  exact (Submodule.mem_bot F).mp hx'

/-- The sum of all Peirce components of an ideal element reconstructs the
element. -/
lemma sum_peirceComponent_eq
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} [I.IsTwoSided]
    (hsum : ∑ p : κ, e p = 1)
    (z : idealSubmoduleF (F := F) I) :
    (∑ p : κ, ∑ q : κ,
      ((peirceComponent (F := F) e I he_mul p q z :
        peirceSub (F := F) e I p q) : A)) = (z : A) := by
  have hcomp : ∀ p q : κ,
      ((peirceComponent (F := F) e I he_mul p q z :
        peirceSub (F := F) e I p q) : A) = e p * (z : A) * e q := fun p q => rfl
  calc
    (∑ p : κ, ∑ q : κ,
      ((peirceComponent (F := F) e I he_mul p q z :
        peirceSub (F := F) e I p q) : A))
        = ∑ p : κ, ∑ q : κ, e p * (z : A) * e q := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
          exact hcomp p q
    _ = ∑ p : κ, e p * (z : A) * (∑ q : κ, e q) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
    _ = ∑ p : κ, e p * (z : A) := by
          rw [hsum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [mul_one]
    _ = (∑ p : κ, e p) * (z : A) := by rw [Finset.sum_mul]
    _ = (z : A) := by rw [hsum, one_mul]

/-- If all corners except a specified subfamily vanish, any element of the ideal
is the sum of its components in the surviving corners. -/
lemma eq_sum_surviving_peirceComponents
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} [I.IsTwoSided]
    (hsum : ∑ p : κ, e p = 1)
    (S : κ → κ → Prop) [DecidableRel S]
    (hzero : ∀ p q : κ, ¬ S p q →
      Module.finrank F (peirceSub (F := F) e I p q) = 0)
    (z : idealSubmoduleF (F := F) I) :
    (z : A) = ∑ p : κ, ∑ q : κ,
      if S p q then
        ((peirceComponent (F := F) e I he_mul p q z :
          peirceSub (F := F) e I p q) : A)
      else 0 := by
  classical
  rw [← sum_peirceComponent_eq (F := F) he_mul hsum z]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  by_cases hS : S p q
  · rw [if_pos hS]
  · rw [if_neg hS]
    exact eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul
      (hzero p q hS) (peirceComponent (F := F) e I he_mul p q z).2

end PeirceZeroCorners

section PeirceSupport

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {e : κ → A}

/-- If an ideal is supported on a set `S` of Peirce corners and the product of
any two surviving corners either chains through unequal indices or lands in a
non-surviving (hence zero-dimensional) corner, then the ideal squares to
zero. -/
lemma ideal_mul_eq_bot_of_peirce_support
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (he_sum : ∑ p : κ, e p = 1)
    {I : Ideal A} [I.IsTwoSided]
    (S : κ → κ → Prop)
    (hzero : ∀ p q : κ, ¬ S p q →
      Module.finrank F (peirceSub (F := F) e I p q) = 0)
    (hsupp : ∀ p q r s : κ, S p q → S r s → q = r → ¬ S p s) :
    I * I = ⊥ := by
  classical
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  let xs : idealSubmoduleF (F := F) I := ⟨x, hx⟩
  let ys : idealSubmoduleF (F := F) I := ⟨y, hy⟩
  let fx : κ → κ → A := fun p q =>
    if S p q then
      ((peirceComponent (F := F) e I he_mul p q xs :
        peirceSub (F := F) e I p q) : A)
    else 0
  let fy : κ → κ → A := fun p q =>
    if S p q then
      ((peirceComponent (F := F) e I he_mul p q ys :
        peirceSub (F := F) e I p q) : A)
    else 0
  have hxsum : x = ∑ p : κ, ∑ q : κ, fx p q :=
    eq_sum_surviving_peirceComponents (F := F) he_mul he_sum S hzero xs
  have hysum : y = ∑ r : κ, ∑ s : κ, fy r s :=
    eq_sum_surviving_peirceComponents (F := F) he_mul he_sum S hzero ys
  have hmul : x * y = ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, fx p q * fy r s := by
    calc x * y = (∑ p : κ, ∑ q : κ, fx p q) * (∑ r : κ, ∑ s : κ, fy r s) := by
          rw [hxsum, hysum]
      _ = ∑ p : κ, (∑ q : κ, fx p q) * (∑ r : κ, ∑ s : κ, fy r s) := by
          rw [Finset.sum_mul]
      _ = ∑ p : κ, ∑ q : κ, fx p q * (∑ r : κ, ∑ s : κ, fy r s) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, fx p q * (∑ s : κ, fy r s) := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
          rw [Finset.mul_sum]
      _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, fx p q * fy r s := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
            Finset.sum_congr rfl (fun r _ => ?_)))
          rw [Finset.mul_sum]
  rw [hmul]
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro s _
  by_cases hpq : S p q
  · by_cases hrs : S r s
    · dsimp only [fx, fy]
      rw [if_pos hpq, if_pos hrs]
      by_cases hqr : q = r
      · have hnotS : ¬ S p s := hsupp p q r s hpq hrs hqr
        have hxcorner : (peirceComponent (F := F) e I he_mul p q xs :
            peirceSub (F := F) e I p q).1 ∈ peirceSub (F := F) e I p q :=
          (peirceComponent (F := F) e I he_mul p q xs).2
        have hycorner : (peirceComponent (F := F) e I he_mul r s ys :
            peirceSub (F := F) e I r s).1 ∈ peirceSub (F := F) e I r s :=
          (peirceComponent (F := F) e I he_mul r s ys).2
        have hmem := peirceSub_mul_mem (F := F) e he_mul hxcorner hycorner hqr
        have hprod0 := eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul
          (hzero p s hnotS) hmem
        simpa only using hprod0
      · have hxcorner : (peirceComponent (F := F) e I he_mul p q xs :
            peirceSub (F := F) e I p q).1 ∈ peirceSub (F := F) e I p q :=
          (peirceComponent (F := F) e I he_mul p q xs).2
        have hycorner : (peirceComponent (F := F) e I he_mul r s ys :
            peirceSub (F := F) e I r s).1 ∈ peirceSub (F := F) e I r s :=
          (peirceComponent (F := F) e I he_mul r s ys).2
        exact peirceSub_mul_eq_zero (F := F) e he_mul hxcorner hycorner hqr
    · dsimp only [fx, fy]
      rw [if_pos hpq, if_neg hrs, mul_zero]
  · dsimp only [fx, fy]
    rw [if_neg hpq, zero_mul]

end PeirceSupport

end
end Dim8BlocksFwd
end Zpd
