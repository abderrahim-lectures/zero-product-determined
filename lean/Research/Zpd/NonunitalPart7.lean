import Mathlib
import Research.Zpd.NonunitalPart6

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1000000

namespace ZpdPapers

/-- Proposition `prop:tensor` (both papers): the tensor-kernel characterization of zpd. -/
theorem prop_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) =
        Z2Algebra (K := K) (A := A) :=
  isZPD_iff_ker_eq _

/-- Lemma `lem:rank-recall` of the second paper (same as `lem:rank` of the first). -/
theorem lemma_rank_recall (K : Type*) [Field K] (r : ℕ)
    {T : Matrix (Fin r) (Fin r) K}
    (hT : T ∈ K0Submodule K r) (hr : T.rank ≤ r - 1) :
    T ∈ strictUpperSubmodule K r :=
  lemma_rank K r hT hr




section Triangular

variable {K A1 A2 M : Type*}
  [Field K]
  [Ring A1] [Algebra K A1]
  [Ring A2] [Algebra K A2]
  [AddCommGroup M] [Module K M]
  [Module A1 M] [Module A2ᵐᵒᵖ M]
  [SMulCommClass A1 A2ᵐᵒᵖ M]
  [IsScalarTower K A1 M] [IsScalarTower K A2ᵐᵒᵖ M]

/-- Upper triangular 2×2 matrices `[[a₁, m], [0, a₂]]` with `aᵢ ∈ Aᵢ` and
`m ∈ M`, where the right `A₂`-action on `M` is encoded as a left
`A₂ᵐᵒᵖ`-action. -/
structure Tri (K : Type*) [Field K] (A1 M A2 : Type*)
    [Ring A1] [Algebra K A1] [Ring A2] [Algebra K A2]
    [AddCommGroup M] [Module K M] [Module A1 M] [Module A2ᵐᵒᵖ M] where
  fst : A1
  mid : M
  thd : A2

instance : Add (Tri K A1 M A2) where
  add x y := ⟨x.fst + y.fst, x.mid + y.mid, x.thd + y.thd⟩
instance : Zero (Tri K A1 M A2) := ⟨0, 0, 0⟩
instance : Neg (Tri K A1 M A2) where
  neg x := ⟨-x.fst, -x.mid, -x.thd⟩
instance : Mul (Tri K A1 M A2) where
  mul x y := ⟨x.fst * y.fst,
    x.fst • y.mid + MulOpposite.op y.thd • x.mid,
    x.thd * y.thd⟩
instance : One (Tri K A1 M A2) := ⟨1, 0, 1⟩
instance : SMul K (Tri K A1 M A2) where
  smul c x := ⟨c • x.fst, c • x.mid, c • x.thd⟩

@[ext]
theorem Tri.ext {x y : Tri K A1 M A2} (h1 : x.fst = y.fst) (h2 : x.mid = y.mid)
    (h3 : x.thd = y.thd) : x = y := by
  cases x
  cases y
  simp only [Tri.mk.injEq]
  exact ⟨h1, h2, h3⟩

namespace Tri

@[simp] lemma add_fst (x y : Tri K A1 M A2) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_mid (x y : Tri K A1 M A2) : (x + y).mid = x.mid + y.mid := rfl
@[simp] lemma add_thd (x y : Tri K A1 M A2) : (x + y).thd = x.thd + y.thd := rfl
@[simp] lemma zero_fst : (0 : Tri K A1 M A2).fst = 0 := rfl
@[simp] lemma zero_mid : (0 : Tri K A1 M A2).mid = 0 := rfl
@[simp] lemma zero_thd : (0 : Tri K A1 M A2).thd = 0 := rfl
@[simp] lemma neg_fst (x : Tri K A1 M A2) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_mid (x : Tri K A1 M A2) : (-x).mid = -x.mid := rfl
@[simp] lemma neg_thd (x : Tri K A1 M A2) : (-x).thd = -x.thd := rfl
@[simp] lemma mul_fst (x y : Tri K A1 M A2) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_mid (x y : Tri K A1 M A2) :
    (x * y).mid = x.fst • y.mid + MulOpposite.op y.thd • x.mid := rfl
@[simp] lemma mul_thd (x y : Tri K A1 M A2) : (x * y).thd = x.thd * y.thd := rfl
@[simp] lemma one_fst : (1 : Tri K A1 M A2).fst = 1 := rfl
@[simp] lemma one_mid : (1 : Tri K A1 M A2).mid = 0 := rfl
@[simp] lemma one_thd : (1 : Tri K A1 M A2).thd = 1 := rfl
@[simp] lemma smul_fst (c : K) (x : Tri K A1 M A2) : (c • x).fst = c • x.fst := rfl
@[simp] lemma smul_mid (c : K) (x : Tri K A1 M A2) : (c • x).mid = c • x.mid := rfl
@[simp] lemma smul_thd (c : K) (x : Tri K A1 M A2) : (c • x).thd = c • x.thd := rfl

end Tri

instance : Ring (Tri K A1 M A2) :=
  Ring.ofMinimalAxioms
    (by intro x y z; ext <;> simp [add_assoc])
    (by intro x; ext <;> simp only [Tri.add_fst, Tri.add_mid, Tri.add_thd, Tri.zero_fst,
      Tri.zero_mid, Tri.zero_thd, zero_add])
    (by intro x; ext <;> simp only [Tri.add_fst, Tri.add_mid, Tri.add_thd, Tri.neg_fst,
      Tri.neg_mid, Tri.neg_thd, Tri.zero_fst, Tri.zero_mid, Tri.zero_thd, neg_add_cancel])
    (by
      intro x y z
      ext
      · simp only [Tri.mul_fst, mul_assoc]
      · simp only [Tri.mul_fst, Tri.mul_mid, Tri.mul_thd, smul_add, add_smul, smul_smul,
          MulOpposite.op_mul]
        rw [smul_comm x.fst (MulOpposite.op z.thd) y.mid]
        abel
      · simp only [Tri.mul_thd, mul_assoc])
    (by
      intro x
      ext
      · simp only [Tri.mul_fst, Tri.one_fst, one_mul]
      · simp only [Tri.mul_mid, Tri.one_fst, Tri.one_thd, Tri.one_mid, one_smul,
          MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
      · simp only [Tri.mul_thd, Tri.one_thd, one_mul])
    (by
      intro x
      ext
      · simp only [Tri.mul_fst, Tri.one_fst, mul_one]
      · simp only [Tri.mul_mid, Tri.one_thd, Tri.one_mid, Tri.one_fst, zero_smul, smul_zero,
          zero_add, MulOpposite.op_one, one_smul]
      · simp only [Tri.mul_thd, Tri.one_thd, mul_one])
    (by
      intro x y z
      ext
      · simp only [Tri.mul_fst, Tri.add_fst, mul_add]
      · simp only [Tri.mul_mid, Tri.add_fst, Tri.add_mid, Tri.add_thd, smul_add,
          MulOpposite.op_add, add_smul, add_assoc, add_left_comm, add_comm]
      · simp only [Tri.mul_thd, Tri.add_thd, mul_add])
    (by
      intro x y z
      ext
      · simp only [Tri.mul_fst, Tri.add_fst, add_mul]
      · simp only [Tri.mul_mid, Tri.add_fst, Tri.add_mid, Tri.add_thd, add_smul, smul_add,
          add_mul, add_assoc, add_left_comm, add_comm]
      · simp only [Tri.mul_thd, Tri.add_thd, add_mul])


instance : Module K (Tri K A1 M A2) where
  smul := (· • ·)
  one_smul := by
    intro x
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, one_smul]
  mul_smul := by
    intro c d x
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, smul_smul]
  smul_zero := by
    intro c
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.zero_fst, Tri.zero_mid,
      Tri.zero_thd, smul_zero]
  smul_add := by
    intro c x y
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.add_fst, Tri.add_mid,
      Tri.add_thd, smul_add]
  add_smul := by
    intro c d x
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.add_fst, Tri.add_mid,
      Tri.add_thd, add_smul]
  zero_smul := by
    intro x
    ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.zero_fst, Tri.zero_mid,
      Tri.zero_thd, zero_smul]

instance : Algebra K (Tri K A1 M A2) :=
  Algebra.ofModule
    (by
      intro r x y
      ext
      · simp only [Tri.smul_fst, Tri.mul_fst, smul_mul_assoc]
      · simp only [Tri.smul_fst, Tri.smul_mid, Tri.mul_mid, smul_add, smul_assoc,
          MulOpposite.op_smul]
        rw [← smul_comm r (MulOpposite.op y.thd) x.mid]
      · simp only [Tri.smul_thd, Tri.mul_thd, smul_mul_assoc])
    (by
      intro r x y
      ext
      · simp only [Tri.smul_fst, Tri.mul_fst, mul_smul_comm]
      · simp only [Tri.smul_mid, Tri.smul_thd, Tri.mul_mid, Tri.mul_thd, smul_add, smul_assoc,
          MulOpposite.op_smul]
        rw [← smul_comm r x.fst y.mid]
      · simp only [Tri.smul_thd, Tri.mul_thd, mul_smul_comm])


section GeneratedByIdempotents

lemma tri_diag_idem {e1 : A1} (h1 : IsIdempotentElem e1) {e2 : A2}
    (h2 : IsIdempotentElem e2) :
    IsIdempotentElem (⟨e1, (0 : M), e2⟩ : Tri K A1 M A2) := by
  rw [IsIdempotentElem] at h1 h2 ⊢
  ext <;> simp only [Tri.mul_fst, Tri.mul_mid, Tri.mul_thd, smul_zero,
    MulOpposite.op_zero, zero_smul, add_zero, h1, h2]

lemma tri_e11_idem :
    IsIdempotentElem (⟨(1 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) :=
  tri_diag_idem
    (by rw [IsIdempotentElem]; simp only [one_mul])
    (by rw [IsIdempotentElem]; simp only [zero_mul])

lemma tri_e22_idem :
    IsIdempotentElem (⟨(0 : A1), (0 : M), (1 : A2)⟩ : Tri K A1 M A2) :=
  tri_diag_idem
    (by rw [IsIdempotentElem]; simp only [zero_mul])
    (by rw [IsIdempotentElem]; simp only [one_mul])

lemma tri_e12_idem (m : M) :
    IsIdempotentElem (⟨(1 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) := by
  rw [IsIdempotentElem]
  ext <;> simp only [Tri.mul_fst, Tri.mul_mid, Tri.mul_thd, Tri.one_fst, Tri.one_mid,
    Tri.one_thd, one_mul, zero_mul, one_smul, MulOpposite.op_zero, zero_smul, smul_zero,
    add_zero]

theorem tri_generatedByIdempotents
    (h1 : GeneratedByIdempotents (K := K) (A := A1))
    (h2 : GeneratedByIdempotents (K := K) (A := A2)) :
    GeneratedByIdempotents (K := K) (A := Tri K A1 M A2) := by
  let R : Subalgebra K (Tri K A1 M A2) :=
    Algebra.adjoin K {e : Tri K A1 M A2 | IsIdempotentElem e}
  have hR11 : (⟨(1 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R :=
    Algebra.subset_adjoin tri_e11_idem
  have hR22 : (⟨(0 : A1), (0 : M), (1 : A2)⟩ : Tri K A1 M A2) ∈ R :=
    Algebra.subset_adjoin tri_e22_idem
  have hR_mid : ∀ m : M, (⟨(0 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) ∈ R := by
    intro m
    have hmem : (⟨(1 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) ∈ R :=
      Algebra.subset_adjoin (tri_e12_idem m)
    have hsub : (⟨(1 : A1), m, (0 : A2)⟩ - ⟨(1 : A1), (0 : M), (0 : A2)⟩ :
        Tri K A1 M A2) ∈ R := Subalgebra.sub_mem R hmem hR11
    have heq : (⟨(0 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) =
        ⟨(1 : A1), m, (0 : A2)⟩ - ⟨(1 : A1), (0 : M), (0 : A2)⟩ := by
      ext <;> simp [sub_eq_add_neg]
    rw [heq]
    exact hsub
  have hR_mid' : ∀ m : M, (⟨(0 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) ∈ R := hR_mid
  have hR1 : ∀ a : A1, (⟨a, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R := by
    let S1 : Subalgebra K A1 :=
      { carrier := {a : A1 | (⟨a, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R}
        mul_mem' := by
          intro a b ha hb
          have hmul : (⟨a, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) *
              ⟨b, (0 : M), (0 : A2)⟩ = ⟨a * b, (0 : M), (0 : A2)⟩ := by
            ext <;> simp only [Tri.mul_fst, Tri.mul_mid, Tri.mul_thd, smul_zero,
              MulOpposite.op_zero, zero_smul, zero_mul, add_zero]
          change (⟨a * b, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
          rw [← hmul]
          exact Subalgebra.mul_mem R ha hb
        add_mem' := by
          intro a b ha hb
          have hadd : (⟨a, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) +
              ⟨b, (0 : M), (0 : A2)⟩ = ⟨a + b, (0 : M), (0 : A2)⟩ := by
            ext <;> simp only [Tri.add_fst, Tri.add_mid, Tri.add_thd, add_zero]
          change (⟨a + b, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
          rw [← hadd]
          exact Subalgebra.add_mem R ha hb
        zero_mem' := by
          show (⟨(0 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
          have h0 : (⟨(0 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) = 0 := by
            ext <;> rfl
          rw [h0]
          exact Subalgebra.zero_mem R
        one_mem' := hR11
        algebraMap_mem' := by
          intro c
          show (⟨algebraMap K A1 c, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
          have hc : (⟨algebraMap K A1 c, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) =
              c • (⟨(1 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) := by
            rw [Algebra.algebraMap_eq_smul_one (A := A1)]
            ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.one_fst,
              Tri.one_mid, Tri.one_thd, smul_zero]
          rw [hc]
          exact Subalgebra.smul_mem R hR11 c }
    have hS1_le : Algebra.adjoin K {e : A1 | IsIdempotentElem e} ≤ S1 := by
      rw [Algebra.adjoin_le_iff]
      intro e he
      show (⟨e, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
      exact Algebra.subset_adjoin
        (tri_diag_idem he (e2 := (0 : A2)) (by rw [IsIdempotentElem]; simp only [zero_mul]))
    have hS1_top : S1 = ⊤ := by
      rw [h1] at hS1_le
      exact top_unique hS1_le
    intro a
    have ha : a ∈ S1 := by
      rw [hS1_top]
      trivial
    exact ha
  have hR2 : ∀ a : A2, (⟨(0 : A1), (0 : M), a⟩ : Tri K A1 M A2) ∈ R := by
    let S2 : Subalgebra K A2 :=
      { carrier := {a : A2 | (⟨(0 : A1), (0 : M), a⟩ : Tri K A1 M A2) ∈ R}
        mul_mem' := by
          intro a b ha hb
          have hmul : (⟨(0 : A1), (0 : M), a⟩ : Tri K A1 M A2) *
              ⟨(0 : A1), (0 : M), b⟩ = ⟨(0 : A1), (0 : M), a * b⟩ := by
            ext <;> simp only [Tri.mul_fst, Tri.mul_mid, Tri.mul_thd, zero_mul, zero_smul,
              smul_zero, zero_add]
          change (⟨(0 : A1), (0 : M), a * b⟩ : Tri K A1 M A2) ∈ R
          rw [← hmul]
          exact Subalgebra.mul_mem R ha hb
        add_mem' := by
          intro a b ha hb
          have hadd : (⟨(0 : A1), (0 : M), a⟩ : Tri K A1 M A2) +
              ⟨(0 : A1), (0 : M), b⟩ = ⟨(0 : A1), (0 : M), a + b⟩ := by
            ext <;> simp only [Tri.add_fst, Tri.add_mid, Tri.add_thd, add_zero]
          change (⟨(0 : A1), (0 : M), a + b⟩ : Tri K A1 M A2) ∈ R
          rw [← hadd]
          exact Subalgebra.add_mem R ha hb
        zero_mem' := by
          show (⟨(0 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R
          have h0 : (⟨(0 : A1), (0 : M), (0 : A2)⟩ : Tri K A1 M A2) = 0 := by
            ext <;> rfl
          rw [h0]
          exact Subalgebra.zero_mem R
        one_mem' := hR22
        algebraMap_mem' := by
          intro c
          show (⟨(0 : A1), (0 : M), algebraMap K A2 c⟩ : Tri K A1 M A2) ∈ R
          have hc : (⟨(0 : A1), (0 : M), algebraMap K A2 c⟩ : Tri K A1 M A2) =
              c • (⟨(0 : A1), (0 : M), (1 : A2)⟩ : Tri K A1 M A2) := by
            rw [Algebra.algebraMap_eq_smul_one (A := A2)]
            ext <;> simp only [Tri.smul_fst, Tri.smul_mid, Tri.smul_thd, Tri.one_fst,
              Tri.one_mid, Tri.one_thd, smul_zero]
          rw [hc]
          exact Subalgebra.smul_mem R hR22 c }
    have hS2_le : Algebra.adjoin K {e : A2 | IsIdempotentElem e} ≤ S2 := by
      rw [Algebra.adjoin_le_iff]
      intro e he
      show (⟨(0 : A1), (0 : M), e⟩ : Tri K A1 M A2) ∈ R
      exact Algebra.subset_adjoin
        (tri_diag_idem (e1 := (0 : A1)) (by rw [IsIdempotentElem]; simp only [zero_mul]) he)
    have hS2_top : S2 = ⊤ := by
      rw [h2] at hS2_le
      exact top_unique hS2_le
    intro a
    have ha : a ∈ S2 := by
      rw [hS2_top]
      trivial
    exact ha
  change R = ⊤
  rw [eq_top_iff]
  intro x _
  obtain ⟨a1, m, a2⟩ := x
  have h1mem : (⟨a1, (0 : M), (0 : A2)⟩ : Tri K A1 M A2) ∈ R := hR1 a1
  have hmid : (⟨(0 : A1), m, (0 : A2)⟩ : Tri K A1 M A2) ∈ R := hR_mid' m
  have h2mem : (⟨(0 : A1), (0 : M), a2⟩ : Tri K A1 M A2) ∈ R := hR2 a2
  have hsum := Subalgebra.add_mem R (Subalgebra.add_mem R h1mem hmid) h2mem
  convert hsum using 1
  ext <;> simp only [Tri.add_fst, Tri.add_mid, Tri.add_thd, add_zero, zero_add]

end GeneratedByIdempotents

/-- Corollary `cor:217(b)`: the triangular algebra `Tri(A₁, M, A₂)` is zpd
when `A₁` and `A₂` are unital `K`-algebras generated by idempotents and `M`
is a unital `(A₁, A₂)`-bimodule (right `A₂`-action encoded as a left
`A₂ᵐᵒᵖ`-action). -/
theorem cor_217_b
    (h1 : GeneratedByIdempotents (K := K) (A := A1))
    (h2 : GeneratedByIdempotents (K := K) (A := A2)) :
    IsZPDAlgebra (K := K) (A := Tri K A1 M A2) :=
  isZPD_of_generatedByIdempotents (K := K) (A := Tri K A1 M A2)
    (tri_generatedByIdempotents h1 h2)

end Triangular


end ZpdPapers

namespace ZpdPapers

section DimHelpers

variable (K : Type*) [Field K]

/-- Number of strictly upper positions `i < j` in `Fin d`. -/
lemma card_fin_lt (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) / 2 := by
  classical
  let e : {p : Fin d × Fin d // p.1 < p.2} ≃
      Σ i : Fin d, {j : Fin d // i < j} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro s; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcard : ∀ i : Fin d, Fintype.card {j : Fin d // i < j} = d - 1 - i.val := by
    intro i
    let e : {j : Fin d // i < j} ≃ ↥(Finset.Ioi i) :=
      { toFun := fun j => ⟨j.1, (Finset.mem_Ioi).mpr j.2⟩
        invFun := fun j => ⟨j.1, (Finset.mem_Ioi).mp j.2⟩
        left_inv := by intro j; rfl
        right_inv := by intro j; rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Fin.card_Ioi]
  simp only [hcard]
  rw [Fin.sum_univ_eq_sum_range]
  calc (∑ j ∈ Finset.range d, (d - 1 - j))
      = ∑ j ∈ Finset.range d, j := Finset.sum_range_reflect (fun j => j) d
    _ = d * (d - 1) / 2 := Finset.sum_range_id d

/-- The strictly upper triangular matrices are spanned by matrix units
`E_{ij}` with `i < j`. -/
lemma strictUpper_eq_span_single (d : ℕ) :
    strictUpperSubmodule K d =
      Submodule.span K
        {M : Matrix (Fin d) (Fin d) K |
          ∃ (i j : Fin d), i < j ∧ M = Matrix.single i j (1 : K)} := by
  classical
  apply le_antisymm
  · intro M hM
    rw [Matrix.matrix_eq_sum_single M]
    apply Submodule.sum_mem
    intro i _
    have hsum : (∑ j : Fin d, Matrix.single i j (M i j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), Matrix.single i j (M i j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≤ i := not_lt.mp hx
      rw [hM i x hxi, Matrix.single_zero]
    rw [hsum]
    apply Submodule.sum_mem
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hterm : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hterm]
    exact Submodule.smul_mem _ (M i j)
      (Submodule.subset_span ⟨i, j, hij, rfl⟩)
  · rw [Submodule.span_le]
    rintro M ⟨i, j, hij, rfl⟩
    intro a b hba
    rw [Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (not_le_of_gt hij hba).elim
    · rfl

/-- Linear independence of the matrix units indexed by `i < j`. -/
lemma strictUpper_single_linearIndependent (d : ℕ) :
    LinearIndependent K
      (fun p : {p : Fin d × Fin d // p.1 < p.2} =>
        Matrix.single p.1.1 p.1.2 (1 : K)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p hp
  have hval := congrFun (congrFun hc p.1.1) p.1.2
  rw [Matrix.sum_apply] at hval
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hval
  have hsingle : (∑ q ∈ s,
      (if q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 then c q else 0)) = c p := by
    rw [Finset.sum_eq_single p]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro q hq hqp
      rw [if_neg]
      intro hcond
      exact hqp (Subtype.ext (Prod.ext hcond.1 hcond.2))
    · intro hnot; exact (hnot hp).elim
  rw [hsingle] at hval
  exact hval

/-- Dimension of the strictly upper triangular matrices. -/
lemma finrank_strictUpper (d : ℕ) :
    Module.finrank K (strictUpperSubmodule K d) = d * (d - 1) / 2 := by
  classical
  let b := strictUpper_single_linearIndependent K d
  have hspan : Submodule.span K
      (Set.range (fun p : {p : Fin d × Fin d // p.1 < p.2} =>
        Matrix.single p.1.1 p.1.2 (1 : K))) = strictUpperSubmodule K d := by
    rw [strictUpper_eq_span_single K d]
    congr 1
    ext M
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1.1, p.1.2, p.2, rfl⟩
    · rintro ⟨i, j, hij, rfl⟩; exact ⟨⟨(i, j), hij⟩, rfl⟩
  have hfin := finrank_span_eq_card b
  rw [hspan] at hfin
  rw [hfin, card_fin_lt d]

end DimHelpers

end ZpdPapers

namespace ZpdPapers

section DictDimension

variable (K : Type*) [Field K]

/-- The line spanned by the identity matrix in `M_d(K)`. -/
noncomputable def oneMatrixSubmodule (d : ℕ) : Submodule K (Matrix (Fin d) (Fin d) K) :=
  Submodule.span K {(1 : Matrix (Fin d) (Fin d) K)}

lemma finrank_oneMatrixSubmodule (d : ℕ) (hd : 0 < d) :
    Module.finrank K (oneMatrixSubmodule K d) = 1 := by
  have hne : (1 : Matrix (Fin d) (Fin d) K) ≠ 0 := by
    intro h
    let i : Fin d := ⟨0, hd⟩
    have := congrFun (congrFun h i) i
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at this
    exact one_ne_zero this
  exact finrank_span_singleton hne

lemma K0_eq_one_sup_strictUpper (d : ℕ) :
    K0Submodule K d = oneMatrixSubmodule K d ⊔ strictUpperSubmodule K d := by
  apply le_antisymm
  · rintro T ⟨lam, U, hU, rfl⟩
    rw [Submodule.mem_sup]
    refine ⟨lam • (1 : Matrix (Fin d) (Fin d) K), ?_, U, hU, rfl⟩
    exact Submodule.smul_mem _ lam
      (Submodule.subset_span (Set.mem_singleton (1 : Matrix (Fin d) (Fin d) K)))
  · intro T hT
    rw [Submodule.mem_sup] at hT
    rcases hT with ⟨a, ha, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨lam, rfl⟩
    exact ⟨lam, u, hu, rfl⟩

lemma one_inf_strictUpper_eq_bot (d : ℕ) (hd : 0 < d) :
    oneMatrixSubmodule K d ⊓ strictUpperSubmodule K d = ⊥ := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hxone, hxup⟩
    rcases Submodule.mem_span_singleton.mp hxone with ⟨c, rfl⟩
    let i : Fin d := ⟨0, hd⟩
    have hdiag : (c • (1 : Matrix (Fin d) (Fin d) K)) i i = 0 :=
      hxup i i le_rfl
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hdiag
    rw [hdiag, zero_smul]
    exact Submodule.zero_mem _
  · exact bot_le

lemma finrank_K0 (d : ℕ) (hd : 0 < d) :
    Module.finrank K (K0Submodule K d) = 1 + d * (d - 1) / 2 := by
  rw [K0_eq_one_sup_strictUpper K d]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (oneMatrixSubmodule K d) (strictUpperSubmodule K d)
  rw [one_inf_strictUpper_eq_bot K d hd,
    finrank_oneMatrixSubmodule K d hd,
    finrank_strictUpper K d] at hsum
  have hbot : Module.finrank K (⊥ : Submodule K (Matrix (Fin d) (Fin d) K)) = 0 :=
    (Submodule.finrank_eq_zero (R := K)).mpr rfl
  rw [hbot, add_zero] at hsum
  exact hsum

end DictDimension

end ZpdPapers

namespace ZpdPapers

section DimensionCounterAlgebra

variable (K : Type*) [Field K]

lemma div2_mul (n : ℕ) (h : Even n) : 2 * (n / 2) = n :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp h)

lemma nat_dim_formula (d : ℕ) (hd : 0 < d) :
    d + (d * d - (1 + d * (d - 1) / 2)) = d + d * (d + 1) / 2 - 1 := by
  let X := d * (d - 1) / 2
  let Y := d * (d + 1) / 2
  have h0 : 2 * X = d * (d - 1) := div2_mul (d * (d - 1)) (Nat.even_mul_pred_self d)
  have h1 : 2 * Y = d * (d + 1) := div2_mul (d * (d + 1)) (Nat.even_mul_succ_self d)
  have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hd).symm
  have hle1 : 1 + X ≤ d * d := by
    nlinarith [h0, hd', Nat.zero_le (d - 1)]
  have hle2 : 1 ≤ d + Y := by nlinarith [h1, hd]
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle2]
  have h0q : (2 : ℚ) * (X : ℚ) = (d : ℚ) * ((d : ℚ) - 1) := by
    have hcast : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hd), Nat.cast_one]
    have := congrArg (fun n : ℕ => (n : ℚ)) h0
    push_cast at this
    rwa [hcast] at this
  have h1q : (2 : ℚ) * (Y : ℚ) = (d : ℚ) * ((d : ℚ) + 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h1
    push_cast at this
    simpa using this
  norm_num
  nlinarith [h0q, h1q]

lemma nat_dim_formula_succ (n : ℕ) (hn : 2 ≤ n) :
    (n + 1) + (n + 1) * (n + 2) / 2 - 1 = (n ^ 2 + 5 * n + 2) / 2 := by
  have h0 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
    div2_mul ((n + 1) * (n + 2)) (Nat.even_mul_succ_self (n + 1))
  have h1 : 2 * ((n ^ 2 + 5 * n + 2) / 2) = n ^ 2 + 5 * n + 2 := by
    apply div2_mul
    have : (n ^ 2 + 5 * n + 2) = (n + 1) * (n + 2) + (2 * n) := by ring
    rw [this]
    exact (Nat.even_mul_succ_self (n + 1)).add (even_two_mul n)
  have hle1 : 1 ≤ (n + 1) + (n + 1) * (n + 2) / 2 := by
    nlinarith [Nat.zero_le n]
  have hle2 : 1 ≤ (n + 1) * (n + 2) / 2 := by nlinarith [h0, hn]
  let X := (n + 1) * (n + 2) / 2
  let Y := (n ^ 2 + 5 * n + 2) / 2
  have hX : 2 * X = (n + 1) * (n + 2) := h0
  have hY : 2 * Y = n ^ 2 + 5 * n + 2 := h1
  apply Nat.cast_injective (R := ℚ)
  have hleft : (((n + 1) + X - 1 : ℕ) : ℚ) = (n : ℚ) + (X : ℚ) := by
    rw [Nat.cast_sub hle1]
    push_cast
    ring
  have hXq : (2 : ℚ) * (X : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
    have := congrArg (fun m : ℕ => (m : ℚ)) hX
    push_cast at this
    simpa using this
  have hYq : (2 : ℚ) * (Y : ℚ) = (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2 := by
    have := congrArg (fun m : ℕ => (m : ℚ)) hY
    push_cast at this
    simpa using this
  change (((n + 1) + X - 1 : ℕ) : ℚ) = (Y : ℚ)
  rw [hleft]
  nlinarith [hXq, hYq]

lemma finrank_QuotP (d : ℕ) (hd : 0 < d) :
    Module.finrank K (QuotP K d) = d * d - (1 + d * (d - 1) / 2) := by
  rw [Submodule.finrank_quotient]
  rw [Module.finrank_matrix, finrank_K0 K d hd]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one]

lemma finrank_CounterAlgebra (d : ℕ) (hd : 0 < d) :
    Module.finrank K (CounterAlgebra K d) = d + d * (d + 1) / 2 - 1 := by
  rw [Module.finrank_prod, Module.finrank_pi, finrank_QuotP K d hd]
  simp only [Fintype.card_fin]
  exact nat_dim_formula d hd

/-- Corollary `cor:dimension`: the dimension of the counterexample algebra. -/
theorem cor_dimension (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K (CounterAlgebra K (n + 1)) =
      (n ^ 2 + 5 * n + 2) / 2 := by
  rw [finrank_CounterAlgebra K (n + 1) (Nat.succ_pos n)]
  simpa [Nat.add_assoc] using nat_dim_formula_succ n hn

end DimensionCounterAlgebra

end ZpdPapers

namespace ZpdPapers

section CounterMaps

variable (K : Type*) [Field K] (d : ℕ)

/-- Projection of the counterexample algebra `A = W ⊕ P` onto `W`. -/
def counterProjW : CounterAlgebra K d →ₗ[K] (Fin d → K) where
  toFun x := x.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

@[simp] lemma counterProjW_apply (x : CounterAlgebra K d) :
    counterProjW K d x = x.1 := rfl

lemma counterProjW_surjective : Function.Surjective (counterProjW K d) := by
  intro w
  exact ⟨(w, 0), rfl⟩

/-- The map `W ⊗ W → M_d(K)` induced by `w ⊗ v ↦ w vᵀ`. -/
noncomputable def outerMap :
    (Fin d → K) ⊗[K] (Fin d → K) →ₗ[K] Matrix (Fin d) (Fin d) K :=
  TensorProduct.lift <|
    LinearMap.mk₂ K (fun w v => outerMatrix K d w v)
      (fun w₁ w₂ v => outerMatrix_add_left K d w₁ w₂ v)
      (fun c w v => outerMatrix_smul_left K d c w v)
      (fun w v₁ v₂ => outerMatrix_add_right K d w v₁ v₂)
      (fun c w v => outerMatrix_smul_right K d c w v)

@[simp] lemma outerMap_tmul (w v : Fin d → K) :
    outerMap K d (w ⊗ₜ[K] v) = outerMatrix K d w v := rfl

lemma outerMap_surjective : Function.Surjective (outerMap K d) := by
  intro M
  refine ⟨∑ i : Fin d, ∑ j : Fin d,
      M i j • ((Pi.single i (1 : K)) ⊗ₜ[K] (Pi.single j (1 : K))), ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, outerMap_tmul, outer_basisElem]
  simpa using (Matrix.matrix_eq_sum_single M).symm

lemma outerMap_injective : Function.Injective (outerMap K d) := by
  have hsurj := outerMap_surjective K d
  have hrange : (outerMap K d).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (outerMap K d)
  rw [hrange, Module.finrank_tensorProduct, Module.finrank_pi, Fintype.card_fin] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Matrix (Fin d) (Fin d) K)) = d * d := by
    rw [show Module.finrank K (⊤ : Submodule K (Matrix (Fin d) (Fin d) K)) =
        Module.finrank K (Matrix (Fin d) (Fin d) K) from by simp]
    rw [Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
  rw [htop] at hrn
  have hzero : Module.finrank K (outerMap K d).ker = 0 := by
    have h1 : d * d + Module.finrank K (outerMap K d).ker = d * d + 0 := by
      rw [Nat.add_zero]
      exact hrn
    exact Nat.add_left_cancel h1
  have hker : (outerMap K d).ker = ⊥ := (Submodule.finrank_eq_zero (R := K)).mp hzero
  exact LinearMap.ker_eq_bot.mp hker

end CounterMaps

end ZpdPapers

namespace ZpdPapers

section CounterProjection

variable (K : Type*) [Field K] (d : ℕ)

lemma strictUpper_le_K0 : strictUpperSubmodule K d ≤ K0Submodule K d := by
  intro U hU
  exact ⟨0, U, hU, by simp⟩

/-- The map `A ⊗ A → M_d(K)` sending `x ⊗ y` to `x_W y_Wᵀ`. -/
noncomputable def matrixProj : CounterAlgebra K d ⊗[K] CounterAlgebra K d →ₗ[K]
    Matrix (Fin d) (Fin d) K :=
  (outerMap K d).comp (TensorProduct.map (counterProjW K d) (counterProjW K d))

@[simp] lemma matrixProj_tmul (x y : CounterAlgebra K d) :
    matrixProj K d (x ⊗ₜ[K] y) = outerMatrix K d x.1 y.1 := rfl

lemma matrixProj_surjective : Function.Surjective (matrixProj K d) := by
  have hmap : Function.Surjective
      (TensorProduct.map (counterProjW K d) (counterProjW K d)) :=
    TensorProduct.map_surjective (counterProjW_surjective K d) (counterProjW_surjective K d)
  intro M
  obtain ⟨t, rfl⟩ := outerMap_surjective K d M
  obtain ⟨s, rfl⟩ := hmap t
  exact ⟨s, rfl⟩

lemma ker_matrixProj_eq_ker_map :
    (matrixProj K d).ker =
      (TensorProduct.map (counterProjW K d) (counterProjW K d)).ker := by
  ext t
  simp only [LinearMap.mem_ker, matrixProj]
  constructor
  · intro h
    apply outerMap_injective K d
    simpa using h
  · intro h
    simp [h]

lemma outerMatrix_rank_le_one (w v : Fin d → K) :
    (outerMatrix K d w v).rank ≤ 1 := by
  have h := rank_sum_outer_le K d 1 (fun _ : Fin 1 => w) (fun _ : Fin 1 => v)
  simpa using h

lemma rank_outerMatrix_le_pred {d : ℕ} (hd : 2 ≤ d) (w v : Fin d → K) :
    (outerMatrix K d w v).rank ≤ d - 1 := by
  have h1 : (outerMatrix K d w v).rank ≤ 1 := outerMatrix_rank_le_one K d w v
  have h2 : 1 ≤ d - 1 :=
    Nat.le_sub_of_add_le hd
  exact le_trans h1 h2

/-- `ker(matrixProj)` is contained in the zero-product tensor span. -/
lemma ker_matrixProj_le_Z2 :
    (matrixProj K d).ker ≤ Z2Algebra (K := K) (A := CounterAlgebra K d) := by
  classical
  rw [ker_matrixProj_eq_ker_map]
  let f : CounterAlgebra K d →ₗ[K] (Fin d → K) := counterProjW K d
  have hexact : Function.Exact f.ker.subtype f := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨k, hk⟩
      change k.1 = x at hk
      rw [← hk]
      exact k.2
  have hsurj : Function.Surjective f := counterProjW_surjective K d
  have hker := TensorProduct.map_ker (R := K) hexact hsurj hexact hsurj
  change (TensorProduct.map f f).ker ≤ Z2Algebra (K := K) (A := CounterAlgebra K d)
  rw [hker]
  apply sup_le
  · -- `lTensor A f.ker.subtype` range
    intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    induction x using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero]
        exact Submodule.zero_mem _
    | tmul a k =>
        have hk : k.1.1 = 0 := k.2
        have hprod : a * k.1 = 0 := by
          apply Prod.ext
          · rfl
          · rw [counter_mul_apply, hk, outerMatrix_zero_right]
            exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr
              (Submodule.zero_mem _)
        have hmem : a ⊗ₜ[K] k.1 ∈ Z2Algebra (K := K) (A := CounterAlgebra K d) :=
          tmul_mem_Z2 (μ := mulBilin (K := K) (A := CounterAlgebra K d))
            (by simpa [mulBilin] using hprod)
        have hl : LinearMap.lTensor (CounterAlgebra K d) f.ker.subtype
            (a ⊗ₜ[K] k) = a ⊗ₜ[K] k.1 := by
          simp [LinearMap.lTensor]
        rw [hl]
        exact hmem
    | add x y ihx ihy =>
        simp only [map_add]
        exact Submodule.add_mem _ ihx ihy
  · -- `rTensor A f.ker.subtype` range
    intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    induction x using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero]
        exact Submodule.zero_mem _
    | tmul k a =>
        have hk : k.1.1 = 0 := k.2
        have hprod : k.1 * a = 0 := by
          apply Prod.ext
          · rfl
          · rw [counter_mul_apply, hk, outerMatrix_zero_left]
            exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr
              (Submodule.zero_mem _)
        have hmem : k.1 ⊗ₜ[K] a ∈ Z2Algebra (K := K) (A := CounterAlgebra K d) :=
          tmul_mem_Z2 (μ := mulBilin (K := K) (A := CounterAlgebra K d))
            (by simpa [mulBilin] using hprod)
        have hr : LinearMap.rTensor (CounterAlgebra K d) f.ker.subtype
            (k ⊗ₜ[K] a) = k.1 ⊗ₜ[K] a := by
          simp [LinearMap.rTensor]
        rw [hr]
        exact hmem
    | add x y ihx ihy =>
        simp only [map_add]
        exact Submodule.add_mem _ ihx ihy

/-- The zero-product tensor span is the preimage of the strictly upper triangle. -/
lemma Z2Algebra_eq_comap_strictUpper (hd : 2 ≤ d) :
    Z2Algebra (K := K) (A := CounterAlgebra K d) =
      Submodule.comap (matrixProj K d) (strictUpperSubmodule K d) := by
  classical
  apply le_antisymm
  · rw [Z2Algebra_eq_span, Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change matrixProj K d (x ⊗ₜ[K] y) ∈ strictUpperSubmodule K d
    rw [matrixProj_tmul]
    have hmemK0 : outerMatrix K d x.1 y.1 ∈ K0Submodule K d := by
      have h0 := congrArg Prod.snd hxy
      rw [counter_mul_snd_apply] at h0
      exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mp h0
    exact lemma_rank K d hmemK0 (rank_outerMatrix_le_pred (K := K) hd x.1 y.1)
  · -- reverse inclusion
    intro t ht
    rw [Submodule.mem_comap] at ht
    -- strictUpper is contained in the image of Z2
    have hle_image : strictUpperSubmodule K d ≤
        Submodule.map (matrixProj K d) (Z2Algebra (K := K) (A := CounterAlgebra K d)) := by
      rw [strictUpper_eq_span_single K d, Submodule.span_le]
      rintro M ⟨i, j, hij, rfl⟩
      apply Submodule.mem_map.mpr
      refine ⟨basisElem K d i ⊗ₜ[K] basisElem K d j, ?_, ?_⟩
      · have hmemK0 : Matrix.single i j (1 : K) ∈ K0Submodule K d :=
          strictUpper_le_K0 K d (by
            intro a b hba
            rw [Matrix.single_apply]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              exact (not_le_of_gt hij hba).elim
            · rfl)
        have hprod : basisElem K d i * basisElem K d j = 0 := by
          rw [basisElem_mul_basisElem]
          apply Prod.ext
          · rfl
          · exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr hmemK0
        exact tmul_mem_Z2 (μ := mulBilin (K := K) (A := CounterAlgebra K d))
          (by simpa [mulBilin] using hprod)
      · simp [matrixProj_tmul, outer_basisElem]
    obtain ⟨z, hzZ2, hzmap⟩ := Submodule.mem_map.mp (hle_image ht)
    have hdiff : t - z ∈ (matrixProj K d).ker := by
      rw [LinearMap.mem_ker, map_sub, hzmap, sub_self]
    have hdiffZ2 := ker_matrixProj_le_Z2 K d hdiff
    have ht_eq : t = z + (t - z) := by abel
    rw [ht_eq]
    exact Submodule.add_mem _ hzZ2 hdiffZ2

end CounterProjection

end ZpdPapers

namespace ZpdPapers

section TensorRankCounter

variable (K : Type*) [Field K]

lemma mulMap_counter_eq (d : ℕ) (t : CounterAlgebra K d ⊗[K] CounterAlgebra K d) :
    mulMap (K := K) (A := CounterAlgebra K d) t =
      (0, Submodule.Quotient.mk (p := K0Submodule K d) (matrixProj K d t)) := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y => simp [mulMap_tmul, matrixProj_tmul, counter_mul_apply]
  | add x y ihx ihy => simp [ihx, ihy]

lemma ker_mulMap_eq_comap_K0 (d : ℕ) :
    (mulMap (K := K) (A := CounterAlgebra K d)).ker =
      Submodule.comap (matrixProj K d) (K0Submodule K d) := by
  ext t
  rw [LinearMap.mem_ker, Submodule.mem_comap, mulMap_counter_eq]
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    simpa using h2
  · intro h
    apply Prod.ext
    · rfl
    · exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr h

lemma finrank_eq_of_submodule_eq {V : Type*} [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (h : S = T) :
    Module.finrank K S = Module.finrank K T := by
  classical
  let e : S ≃ₗ[K] T :=
    { toFun := fun x => ⟨x.1, by rw [← h]; exact x.2⟩
      invFun := fun y => ⟨y.1, by rw [h]; exact y.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intro x z; rfl
      map_smul' := by intro c x; rfl }
  exact e.finrank_eq

/-- A submodule of `ker f` corresponding to the image of `S ≤ V`. -/
def submoduleInKer {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (S : Submodule K V) : Submodule K (LinearMap.ker f) :=
  Submodule.comap (LinearMap.ker f).subtype S

/-- The quotient `ker f / S`. -/
noncomputable abbrev kerQuotZ2 {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V) : Type _ :=
  (↥(LinearMap.ker f)) ⧸ submoduleInKer (K := K) f S

lemma finrank_submoduleInKer {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V)
    (hS : S ≤ LinearMap.ker f) :
    Module.finrank K (submoduleInKer (K := K) f S) = Module.finrank K S := by
  classical
  let e : S ≃ₗ[K] submoduleInKer (K := K) f S :=
    { toFun := fun x => ⟨⟨x.1, hS x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intro x z; rfl
      map_smul' := by intro c x; rfl }
  exact e.finrank_eq.symm

lemma finrank_comap_eq_of_surjective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (S : Submodule K W) :
    Module.finrank K (Submodule.comap f S) =
      Module.finrank K (LinearMap.ker f) + Module.finrank K S := by
  classical
  let P : Submodule K V := Submodule.comap f S
  let h : P →ₗ[K] W := f.domRestrict P
  have hh : ∀ x : P, h x ∈ S := by
    intro x
    exact x.2
  let g : P →ₗ[K] S := LinearMap.codRestrict S h hh
  have hrange : g.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro s
    obtain ⟨v, hv⟩ := hf s.1
    refine ⟨⟨v, ?_⟩, ?_⟩
    · change f v ∈ S
      rw [hv]
      exact s.2
    · ext
      exact hv
  have hker : Module.finrank K g.ker = Module.finrank K (LinearMap.ker f) := by
    let e : (LinearMap.ker f) ≃ₗ[K] g.ker :=
      { toFun := fun x =>
          ⟨⟨x.1, by
              change f x.1 ∈ S
              rw [x.2]
              exact S.zero_mem⟩,
            by
              change g ⟨x.1, _⟩ = 0
              apply Subtype.ext
              change f x.1 = 0
              exact x.2⟩
        invFun := fun y =>
          ⟨y.1.1, by
            have hy := congrArg Subtype.val y.2
            change f y.1.1 = 0 at hy
            exact hy⟩
        left_inv := by intro x; rfl
        right_inv := by intro y; rfl
        map_add' := by intro x z; rfl
        map_smul' := by intro c x; rfl }
    exact e.finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker] at hrn
  have htop : Module.finrank K (⊤ : Submodule K S) = Module.finrank K S :=
    (Submodule.topEquiv (R := K) (M := S)).finrank_eq
  rw [htop] at hrn
  rw [add_comm] at hrn
  exact hrn.symm

lemma Rn_counter_le_Z2 (n : ℕ) (hn : 2 ≤ n) :
    Rn (K := K) (A := CounterAlgebra K (n + 1)) n ≤
      Z2Algebra (K := K) (A := CounterAlgebra K (n + 1)) := by
  classical
  have hd : 2 ≤ n + 1 := le_trans hn (Nat.le_succ n)
  rw [Z2Algebra_eq_comap_strictUpper (K := K) (d := n + 1) hd, Rn, Submodule.span_le]
  rintro t ⟨m, hm, a, b, hprod, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have htker : (∑ j : Fin m, a j ⊗ₜ[K] b j) ∈
      LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K (n + 1))) := by
    rw [LinearMap.mem_ker]
    change mulMap (K := K) (A := CounterAlgebra K (n + 1))
      (∑ j : Fin m, a j ⊗ₜ[K] b j) = 0
    rw [map_sum]
    simp only [mulMap_tmul]
    exact hprod
  have hmemK0 : matrixProj K (n + 1) (∑ j : Fin m, a j ⊗ₜ[K] b j) ∈
      K0Submodule K (n + 1) := by
    have := (ker_mulMap_eq_comap_K0 K (n + 1)).symm ▸ htker
    exact this
  have hrank : (matrixProj K (n + 1) (∑ j : Fin m, a j ⊗ₜ[K] b j)).rank ≤ n := by
    have hsum : matrixProj K (n + 1) (∑ j : Fin m, a j ⊗ₜ[K] b j) =
        ∑ j : Fin m, outerMatrix K (n + 1) (a j).1 (b j).1 := by
      rw [map_sum]
      simp [matrixProj_tmul]
    rw [hsum]
    have hr := rank_sum_outer_le K (n + 1) m (fun j => (a j).1) (fun j => (b j).1)
    exact le_trans hr hm
  have hrank' : (matrixProj K (n + 1) (∑ j : Fin m, a j ⊗ₜ[K] b j)).rank ≤ (n + 1) - 1 := by
    simpa using hrank
  exact lemma_rank K (n + 1) hmemK0 hrank'

lemma Z2_counter_le_Rn (n : ℕ) (hn : 2 ≤ n) :
    Z2Algebra (K := K) (A := CounterAlgebra K (n + 1)) ≤
      Rn (K := K) (A := CounterAlgebra K (n + 1)) n := by
  rw [Z2Algebra_eq_Rn_one]
  exact Rn_mono (le_trans (show 1 ≤ 2 from by norm_num) hn)

lemma Z2_counter_le_ker_mulMap (n : ℕ) :
    Z2Algebra (K := K) (A := CounterAlgebra K (n + 1)) ≤
      LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K (n + 1))) := by
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact Z2_le_ker_tensorMul (mulBilin (K := K) (A := CounterAlgebra K (n + 1)))

end TensorRankCounter

end ZpdPapers

namespace ZpdPapers

section CorTensorRank

variable (K : Type*) [Field K]

/-- Corollary `cor:tensor-rank`: for the counterexample algebra `A`,
`R_n(A) = Z_2(A)` and `dim(ker m_A / Z_2(A)) = 1`. -/
theorem cor_tensor_rank (n : ℕ) (hn : 2 ≤ n) :
    Rn (K := K) (A := CounterAlgebra K (n + 1)) n =
        Z2Algebra (K := K) (A := CounterAlgebra K (n + 1)) ∧
      Module.finrank K
        (kerQuotZ2 (K := K)
          (mulMap (K := K) (A := CounterAlgebra K (n + 1)))
          (Z2Algebra (K := K) (A := CounterAlgebra K (n + 1)))) = 1 := by
  constructor
  · apply le_antisymm (Rn_counter_le_Z2 K n hn) (Z2_counter_le_Rn K n hn)
  · let d := n + 1
    let A := CounterAlgebra K d
    let f : A ⊗[K] A →ₗ[K] A := mulMap (K := K) (A := A)
    let Z : Submodule K (A ⊗[K] A) := Z2Algebra (K := K) (A := A)
    have hZle : Z ≤ LinearMap.ker f := Z2_counter_le_ker_mulMap K n
    have hd : 2 ≤ d := le_trans hn (Nat.le_succ n)
    change Module.finrank K (kerQuotZ2 (K := K) f Z) = 1
    have hquot : Module.finrank K (kerQuotZ2 (K := K) f Z) =
        Module.finrank K (↥f.ker) - Module.finrank K (submoduleInKer (K := K) f Z) := by
      dsimp [kerQuotZ2]
      exact Submodule.finrank_quotient _
    rw [hquot]
    rw [finrank_submoduleInKer (K := K) f Z hZle]
    have hker : Module.finrank K (LinearMap.ker f) =
        Module.finrank K (matrixProj K d).ker +
          Module.finrank K (K0Submodule K d) := by
      have hEq : LinearMap.ker f =
          Submodule.comap (matrixProj K d) (K0Submodule K d) := by
        dsimp [f, A]
        exact ker_mulMap_eq_comap_K0 K d
      exact (finrank_eq_of_submodule_eq (K := K) hEq).trans
        (finrank_comap_eq_of_surjective K (matrixProj K d)
          (matrixProj_surjective K d) (K0Submodule K d))
    have hZ : Module.finrank K Z =
        Module.finrank K (matrixProj K d).ker +
          Module.finrank K (strictUpperSubmodule K d) := by
      have hEq : Z = Submodule.comap (matrixProj K d) (strictUpperSubmodule K d) := by
        dsimp [Z, A]
        exact Z2Algebra_eq_comap_strictUpper K d hd
      exact (finrank_eq_of_submodule_eq (K := K) hEq).trans
        (finrank_comap_eq_of_surjective K (matrixProj K d)
          (matrixProj_surjective K d) (strictUpperSubmodule K d))
    rw [hker, hZ, finrank_K0 K d (Nat.succ_pos n), finrank_strictUpper K d]
    set a : ℕ := Module.finrank K (matrixProj K d).ker
    set q : ℕ := d * (d - 1) / 2
    have hq : a + (1 + q) = 1 + (a + q) := by ring
    rw [hq, Nat.add_sub_cancel]

end CorTensorRank

end ZpdPapers

namespace ZpdPapers

section MatrixTensorEquiv

variable {K : Type*} [Field K]

lemma tmul_smul_eq_smul {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (c : K) (m : M) (n : N) :
    m ⊗ₜ[K] (c • n) = c • (m ⊗ₜ[K] n) :=
  (TensorProduct.smul_tmul c m n).symm.trans (TensorProduct.smul_tmul' c m n).symm

/-- Matrix entries as a tensor product `M_n(A) ≃ M_n(K) ⊗ A`. -/
noncomputable def matTensorEquiv {A : Type*} [AddCommGroup A] [Module K A] (n : ℕ) :
    Matrix (Fin n) (Fin n) A ≃ₗ[K] Matrix (Fin n) (Fin n) K ⊗[K] A := by
  classical
  let toLin : Matrix (Fin n) (Fin n) A →ₗ[K] Matrix (Fin n) (Fin n) K ⊗[K] A :=
    { toFun := fun X => ∑ i : Fin n, ∑ j : Fin n,
        Matrix.single i j (1 : K) ⊗ₜ[K] X i j
      map_add' := by
        intro X Y
        simp only [Matrix.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        simp only [Matrix.smul_apply, tmul_smul_eq_smul, Finset.smul_sum, RingHom.id_apply] }
  let invLin : Matrix (Fin n) (Fin n) K ⊗[K] A →ₗ[K] Matrix (Fin n) (Fin n) A :=
    TensorProduct.lift <|
      LinearMap.mk₂ K (fun M a => Matrix.of fun i j => M i j • a)
        (by
          intro M N a
          ext i j
          change (M i j + N i j) • a = M i j • a + N i j • a
          rw [add_smul])
        (by
          intro c M a
          ext i j
          change (c * M i j) • a = c • (M i j • a)
          rw [mul_smul])
        (by
          intro M a b
          ext i j
          change M i j • (a + b) = M i j • a + M i j • b
          rw [smul_add])
        (by
          intro c M a
          ext i j
          change M i j • (c • a) = c • (M i j • a)
          rw [smul_smul, smul_smul, mul_comm])
  refine LinearEquiv.ofLinear toLin invLin ?_ ?_
  · -- toLin ∘ invLin = id
    apply TensorProduct.ext'
    intro M a
    change toLin (invLin (M ⊗ₜ[K] a)) = M ⊗ₜ[K] a
    have hinv : invLin (M ⊗ₜ[K] a) = Matrix.of fun i j => M i j • a := by
      simp [invLin]
    rw [hinv]
    change (∑ i : Fin n, ∑ j : Fin n,
      Matrix.single i j (1 : K) ⊗ₜ[K] (M i j • a)) = M ⊗ₜ[K] a
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j) :=
      Matrix.matrix_eq_sum_single M
    conv_rhs => rw [hM]
    simp only [TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hsingle : Matrix.single i j (M i j) =
        M i j • Matrix.single i j (1 : K) := by
      ext p q
      simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsingle]
    exact (TensorProduct.smul_tmul (M i j) (Matrix.single i j (1 : K)) a).symm
  · -- invLin ∘ toLin = id
    apply LinearMap.ext
    intro X
    change invLin (∑ i : Fin n, ∑ j : Fin n,
      Matrix.single i j (1 : K) ⊗ₜ[K] X i j) = X
    rw [map_sum]
    simp only [map_sum]
    ext p q
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [invLin, Matrix.single_apply]
      · intro j _ hj
        simp [invLin, Matrix.single_apply, hj]
      · intro h; exact (h (Finset.mem_univ q)).elim
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [invLin, Matrix.single_apply, hi]
    · intro h; exact (h (Finset.mem_univ p)).elim

end MatrixTensorEquiv

end ZpdPapers

namespace ZpdPapers

section MatrixTensorEquivLemmas

variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]

lemma matTensorEquiv_single (n : ℕ) (i j : Fin n) (a : A) :
    matTensorEquiv (K := K) (A := A) n (Matrix.single i j a) =
      Matrix.single i j (1 : K) ⊗ₜ[K] a := by
  classical
  change (∑ p : Fin n, ∑ q : Fin n,
    Matrix.single p q (1 : K) ⊗ₜ[K] (Matrix.single i j a p q)) =
      Matrix.single i j (1 : K) ⊗ₜ[K] a
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single_apply]
    · intro q _ hq
      have hc : ¬ (j = q) := by intro h; exact hq h.symm
      simp [Matrix.single_apply, hc]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    have hc : ¬ (i = p) := by intro h; exact hp h.symm
    simp [Matrix.single_apply, hc]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma matTensorEquiv_symm_tmul (n : ℕ) (M : Matrix (Fin n) (Fin n) K) (a : A) :
    (matTensorEquiv (K := K) (A := A) n).symm (M ⊗ₜ[K] a) =
      Matrix.of fun i j => M i j • a := by
  apply (matTensorEquiv (K := K) (A := A) n).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  classical
  change (∑ p : Fin n, ∑ q : Fin n,
    Matrix.single p q (1 : K) ⊗ₜ[K] ((Matrix.of fun i j => M i j • a) p q)) =
      M ⊗ₜ[K] a
  have hM : M = ∑ p : Fin n, ∑ q : Fin n, Matrix.single p q (M p q) :=
    Matrix.matrix_eq_sum_single M
  conv_rhs => rw [hM]
  simp only [TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  have hsingle : Matrix.single p q (M p q) =
      M p q • Matrix.single p q (1 : K) := by
    ext r s
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsingle]
  simp only [Matrix.of_apply]
  exact (TensorProduct.smul_tmul (M p q) (Matrix.single p q (1 : K)) a).symm

end MatrixTensorEquivLemmas

end ZpdPapers

namespace ZpdPapers

section TensorReorder

variable {K : Type*} [Field K]

/-- Reorder `(M ⊗ N) ⊗ (P ⊗ Q) ≃ (M ⊗ P) ⊗ (N ⊗ Q)`. -/
noncomputable def tensorReorder (M N P Q : Type*)
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] :
    (M ⊗[K] N) ⊗[K] (P ⊗[K] Q) ≃ₗ[K] (M ⊗[K] P) ⊗[K] (N ⊗[K] Q) :=
  let eN : N ⊗[K] (P ⊗[K] Q) ≃ₗ[K] P ⊗[K] (N ⊗[K] Q) :=
    (TensorProduct.assoc K N P Q).symm.trans
      ((TensorProduct.congr (TensorProduct.comm K N P) (LinearEquiv.refl K Q)).trans
        (TensorProduct.assoc K P N Q))
  (TensorProduct.assoc K M N (P ⊗[K] Q)).trans
    ((TensorProduct.congr (LinearEquiv.refl K M) eN).trans
      (TensorProduct.assoc K M P (N ⊗[K] Q)).symm)

lemma tensorReorder_tmul (M N P Q : Type*)
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (m : M) (n : N) (p : P) (q : Q) :
    tensorReorder (K := K) M N P Q ((m ⊗ₜ[K] n) ⊗ₜ[K] (p ⊗ₜ[K] q)) =
      (m ⊗ₜ[K] p) ⊗ₜ[K] (n ⊗ₜ[K] q) := by
  dsimp [tensorReorder]

end TensorReorder

section MatrixTensorProduct

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- `M_n(A) ⊗ M_n(A) ≃ (M_n(K) ⊗ M_n(K)) ⊗ (A ⊗ A)`. -/
noncomputable def matrixTensorEquiv2 (n : ℕ) :
    Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) ⊗[K] (A ⊗[K] A) :=
  (TensorProduct.congr (matTensorEquiv (K := K) (A := A) n)
      (matTensorEquiv (K := K) (A := A) n)).trans
    (tensorReorder (K := K) (Matrix (Fin n) (Fin n) K) A (Matrix (Fin n) (Fin n) K) A)

lemma matrixTensorEquiv2_tmul_single (n : ℕ) (i j k l : Fin n) (a b : A) :
    matrixTensorEquiv2 (K := K) (A := A) n
      (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b) =
      (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single k l (1 : K)) ⊗ₜ[K]
        (a ⊗ₜ[K] b) := by
  dsimp [matrixTensorEquiv2]
  rw [matTensorEquiv_single, matTensorEquiv_single]
  exact tensorReorder_tmul (K := K) _ _ _ _ _ _ _ _

lemma matrixTensorEquiv2_symm_tensor_tmul (n : ℕ)
    (P Q : Matrix (Fin n) (Fin n) K) (a b : A) :
    (matrixTensorEquiv2 (K := K) (A := A) n).symm
      ((P ⊗ₜ[K] Q) ⊗ₜ[K] (a ⊗ₜ[K] b)) =
      (matTensorEquiv (K := K) (A := A) n).symm (P ⊗ₜ[K] a) ⊗ₜ[K]
        (matTensorEquiv (K := K) (A := A) n).symm (Q ⊗ₜ[K] b) := by
  apply (matrixTensorEquiv2 (K := K) (A := A) n).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  dsimp [matrixTensorEquiv2]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact tensorReorder_tmul (K := K) _ _ _ _ _ _ _ _

end MatrixTensorProduct

end ZpdPapers

namespace ZpdPapers

section MatrixContract

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The matrix-unit contraction `π : M_n(A) ⊗ M_n(A) → M_n(A ⊗ A)`,
`X ⊗ Y ↦ ( (i,l) ↦ ∑_j X_{ij} ⊗ Y_{jl} )`. -/
noncomputable def matrixContract (n : ℕ) :
    Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A →ₗ[K]
      Matrix (Fin n) (Fin n) (A ⊗[K] A) :=
  TensorProduct.lift <|
    LinearMap.mk₂ K
      (fun X Y => Matrix.of fun i l => ∑ j : Fin n, X i j ⊗ₜ[K] Y j l)
      (by
        intro X X' Y
        ext i l
        change (∑ j : Fin n, (X i j + X' i j) ⊗ₜ[K] Y j l) =
          (∑ j : Fin n, X i j ⊗ₜ[K] Y j l) +
            (∑ j : Fin n, X' i j ⊗ₜ[K] Y j l)
        simp only [TensorProduct.add_tmul, Finset.sum_add_distrib])
      (by
        intro c X Y
        ext i l
        change (∑ j : Fin n, (c • X i j) ⊗ₜ[K] Y j l) =
          c • (∑ j : Fin n, X i j ⊗ₜ[K] Y j l)
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact TensorProduct.smul_tmul' c (X i j) (Y j l))
      (by
        intro X Y Y'
        ext i l
        change (∑ j : Fin n, X i j ⊗ₜ[K] (Y j l + Y' j l)) =
          (∑ j : Fin n, X i j ⊗ₜ[K] Y j l) +
            (∑ j : Fin n, X i j ⊗ₜ[K] Y' j l)
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib])
      (by
        intro c X Y
        ext i l
        change (∑ j : Fin n, X i j ⊗ₜ[K] (c • Y j l)) =
          c • (∑ j : Fin n, X i j ⊗ₜ[K] Y j l)
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact tmul_smul_eq_smul c (X i j) (Y j l))

@[simp] lemma matrixContract_tmul_apply (n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) A) (i l : Fin n) :
    matrixContract (K := K) n (X ⊗ₜ[K] Y) i l =
      ∑ j : Fin n, X i j ⊗ₜ[K] Y j l := rfl

lemma matrixContract_tmul_single_apply (n : ℕ) (i j k l : Fin n) (a b : A)
    (p q : Fin n) :
    matrixContract (K := K) n
        (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b) p q =
      if p = i ∧ q = l ∧ j = k then a ⊗ₜ[K] b else 0 := by
  classical
  rw [matrixContract_tmul_apply]
  simp only [Matrix.single_apply]
  by_cases h : p = i ∧ q = l ∧ j = k
  · rw [if_pos h]
    obtain ⟨hp, hq, hk⟩ := h
    subst p
    subst q
    subst k
    rw [Finset.sum_eq_single j]
    · simp [and_self]
    · intro r _ hr
      have hjr : j ≠ r := fun h => hr h.symm
      simp [hjr]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hc1 : i = p ∧ j = r
    · by_cases hc2 : k = r ∧ l = q
      · rcases hc1 with ⟨hip, hjr⟩
        rcases hc2 with ⟨hkr, hlq⟩
        exact absurd ⟨hip.symm, hlq.symm, by rw [hjr, ← hkr]⟩ h
      · rw [if_neg hc2]
        simp [TensorProduct.tmul_zero]
    · rw [if_neg hc1]
      simp [TensorProduct.zero_tmul]

lemma matrixContract_tmul_single (n : ℕ) (i j k l : Fin n) (a b : A) :
    matrixContract (K := K) n
        (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b) =
      if j = k then Matrix.single i l (a ⊗ₜ[K] b) else 0 := by
  classical
  ext p q
  rw [matrixContract_tmul_single_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, Matrix.single_apply]
    by_cases hpq : p = i ∧ q = l
    · have hcond : p = i ∧ q = l ∧ j = k := ⟨hpq.1, hpq.2, hjk⟩
      have hr : i = p ∧ l = q := ⟨hpq.1.symm, hpq.2.symm⟩
      rw [if_pos hcond, if_pos hr]
    · have hcond : ¬ (p = i ∧ q = l ∧ j = k) := fun h => hpq ⟨h.1, h.2.1⟩
      have hr : ¬ (i = p ∧ l = q) := fun h => hpq ⟨h.1.symm, h.2.symm⟩
      rw [if_neg hcond, if_neg hr]
  · rw [if_neg hjk, Matrix.zero_apply]
    have hcond : ¬ (p = i ∧ q = l ∧ j = k) := fun h => hjk h.2.2
    rw [if_neg hcond]

/-- Entrywise multiplication on `M_n(A ⊗ A)`. -/
noncomputable def matrixEntryMul (n : ℕ) :
    Matrix (Fin n) (Fin n) (A ⊗[K] A) →ₗ[K] Matrix (Fin n) (Fin n) A where
  toFun Z := Matrix.of fun i j => mulMap (K := K) (A := A) (Z i j)
  map_add' := by
    intro Z W
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, map_add]
  map_smul' := by
    intro c Z
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, RingHom.id_apply]

@[simp] lemma matrixEntryMul_apply (n : ℕ)
    (Z : Matrix (Fin n) (Fin n) (A ⊗[K] A)) (i j : Fin n) :
    matrixEntryMul (K := K) (A := A) n Z i j =
      mulMap (K := K) (A := A) (Z i j) := rfl

lemma matrix_single_mul_single_field (n : ℕ) (i j k l : Fin n) :
    Matrix.single i j (1 : K) * Matrix.single k l (1 : K) =
      if j = k then Matrix.single i l (1 : K) else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    rw [if_pos rfl]
    simpa using (Matrix.single_mul_single_same (1 : K) i j l (1 : K))
  · rw [if_neg hjk]
    exact Matrix.single_mul_single_of_ne (1 : K) i j k hjk (1 : K)

end MatrixContract

end ZpdPapers

namespace ZpdPapers

section RankCriterionSetup

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma matrix_tensor_ext {V : Type*} [AddCommGroup V] [Module K V] (n : ℕ)
    {f g : Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A →ₗ[K] V}
    (h : ∀ (i j k l : Fin n) (a b : A),
      f (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b) =
        g (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b)) : f = g := by
  classical
  apply TensorProduct.ext'
  intro X Y
  have hX : X = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (X i j) :=
    Matrix.matrix_eq_sum_single X
  have hY : Y = ∑ k : Fin n, ∑ l : Fin n, Matrix.single k l (Y k l) :=
    Matrix.matrix_eq_sum_single Y
  have hexp : X ⊗ₜ[K] Y =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Matrix.single i j (X i j) ⊗ₜ[K] Matrix.single k l (Y k l) := by
    conv_lhs => rw [hX, hY]
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
  rw [hexp]
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  exact h i j k l (X i j) (Y k l)

/-- The contraction `matrixContract` agrees with `μ_n ⊗ id_{A⊗A}` under the
matrix-entry identifications. -/
lemma matTensorEquiv_comp_matrixContract_eq (n : ℕ) (hn : 2 ≤ n) :
    (matTensorEquiv (K := K) (A := A ⊗[K] A) n).toLinearMap.comp
        (matrixContract (K := K) (A := A) n) =
      (LinearMap.rTensor (A ⊗[K] A)
          (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).comp
        (matrixTensorEquiv2 (K := K) (A := A) n).toLinearMap := by
  classical
  apply matrix_tensor_ext n
  intro i j k l a b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, matrixContract_tmul_single]
  by_cases hjk : j = k
  · rw [if_pos hjk]
    change matTensorEquiv (K := K) (A := A ⊗[K] A) n
        (Matrix.single i l (a ⊗ₜ[K] b)) =
      (LinearMap.rTensor (A ⊗[K] A)
        (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K)))
        (matrixTensorEquiv2 (K := K) (A := A) n
          (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b))
    rw [matTensorEquiv_single, matrixTensorEquiv2_tmul_single]
    rw [LinearMap.rTensor_tmul, mulMap_tmul, matrix_single_mul_single_field, if_pos hjk]
  · rw [if_neg hjk]
    rw [map_zero]
    change (0 : Matrix (Fin n) (Fin n) K ⊗[K] (A ⊗[K] A)) =
      (LinearMap.rTensor (A ⊗[K] A)
        (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K)))
        (matrixTensorEquiv2 (K := K) (A := A) n
          (Matrix.single i j a ⊗ₜ[K] Matrix.single k l b))
    rw [matrixTensorEquiv2_tmul_single, LinearMap.rTensor_tmul, mulMap_tmul,
      matrix_single_mul_single_field, if_neg hjk]
    rw [TensorProduct.zero_tmul]

end RankCriterionSetup

end ZpdPapers

namespace ZpdPapers

section RankCriterionKer

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma smul_mul_smul_field (r s : K) (a b : A) :
    (r • a) * (s • b) = (r * s) • (a * b) :=
  smul_mul_smul_comm r a s b

lemma scaledMatrix_mul (n : ℕ) (P Q : Matrix (Fin n) (Fin n) K) (a b : A) :
    (Matrix.of fun i j => P i j • a) * (Matrix.of fun i j => Q i j • b) =
      Matrix.of fun i j => ((P * Q) i j) • (a * b) := by
  classical
  ext i j
  change (∑ k : Fin n, (P i k • a) * (Q k j • b)) =
    (∑ k : Fin n, P i k * Q k j) • (a * b)
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mul_smul_field]

lemma eSymm_mul_zero (n : ℕ) (P Q : Matrix (Fin n) (Fin n) K) (a b : A)
    (hPQ : P * Q = 0) :
    (matTensorEquiv (K := K) (A := A) n).symm (P ⊗ₜ[K] a) *
      (matTensorEquiv (K := K) (A := A) n).symm (Q ⊗ₜ[K] b) = 0 := by
  rw [matTensorEquiv_symm_tmul, matTensorEquiv_symm_tmul, scaledMatrix_mul, hPQ]
  ext i j
  simp only [Matrix.of_apply, Matrix.zero_apply, zero_smul]

lemma matrixTensorEquiv2_symm_tmul_Z2 (n : ℕ)
    (t : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K)
    (ht : t ∈ Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) K))
    (q : A ⊗[K] A) :
    (matrixTensorEquiv2 (K := K) (A := A) n).symm (t ⊗ₜ[K] q) ∈
      Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A) := by
  classical
  induction q using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.tmul_zero, map_zero]
      exact Submodule.zero_mem _
  | add q₁ q₂ iq₁ iq₂ =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ iq₁ iq₂
  | tmul a b =>
      rw [Z2Algebra_eq_span] at ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
          rcases ht with ⟨P, Q, hPQ, rfl⟩
          rw [matrixTensorEquiv2_symm_tensor_tmul]
          apply tmul_mem_Z2 (μ := mulBilin (K := K)
            (A := Matrix (Fin n) (Fin n) A))
          simpa [mulBilin] using eSymm_mul_zero (K := K) (A := A) n P Q a b hPQ
      | zero =>
          simp only [TensorProduct.zero_tmul, map_zero]
          exact Submodule.zero_mem _
      | add x y hx hy ihx ihy =>
          rw [TensorProduct.add_tmul, map_add]
          exact Submodule.add_mem _ ihx ihy
      | smul c x hx ih =>
          have hsm : (c • x) ⊗ₜ[K] (a ⊗ₜ[K] b) =
              c • (x ⊗ₜ[K] (a ⊗ₜ[K] b)) :=
            TensorProduct.smul_tmul' c x (a ⊗ₜ[K] b)
          rw [hsm, map_smul]
          exact Submodule.smul_mem _ c ih

lemma ker_mu_matrix_zpd (n : ℕ) (hn : 2 ≤ n) :
    LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K)) =
      Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) K) := by
  have hzpd : IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) K) :=
    cor_217_a (K := K) (B := K) n hn
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact (isZPD_iff_ker_eq (mulBilin (K := K)
    (A := Matrix (Fin n) (Fin n) K))).mp hzpd

lemma rTensor_mu_surjective (n : ℕ) :
    Function.Surjective (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K)) := by
  intro M
  refine ⟨M ⊗ₜ[K] (1 : Matrix (Fin n) (Fin n) K), ?_⟩
  simp [mulMap_tmul]

lemma preimage_rTensor_ker_mem_Z2 (n : ℕ) (hn : 2 ≤ n)
    (y : (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))) ⊗[K]
      (A ⊗[K] A)) :
    (matrixTensorEquiv2 (K := K) (A := A) n).symm
      ((LinearMap.rTensor (A ⊗[K] A)
        (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype) y) ∈
      Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A) := by
  classical
  induction y using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
      exact Submodule.zero_mem _
  | add y₁ y₂ iy₁ iy₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ iy₁ iy₂
  | tmul p q =>
      have hpZ : p.1 ∈ Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) K) := by
        rw [← ker_mu_matrix_zpd (K := K) n hn]
        exact p.2
      have hr : (LinearMap.rTensor (A ⊗[K] A)
          (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype)
          (p ⊗ₜ[K] q) = p.1 ⊗ₜ[K] q := by
        exact LinearMap.rTensor_tmul (A ⊗[K] A)
          (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype q p
      rw [hr]
      exact matrixTensorEquiv2_symm_tmul_Z2 n p.1 hpZ q

lemma rTensor_ker_eq_range_subtype {K : Type*} [Field K]
    {V W Q : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Q] [Module K Q]
    (g : V →ₗ[K] W) (hg : Function.Surjective g) :
    (LinearMap.rTensor Q g).ker =
      (LinearMap.rTensor Q (LinearMap.ker g).subtype).range := by
  have hexact : Function.Exact (LinearMap.ker g).subtype g := by
    intro z
    constructor
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨k, hk⟩
      change k.1 = z at hk
      rw [← hk]
      exact k.2
  exact (rTensor_exact (R := K) (f := (LinearMap.ker g).subtype) (g := g)
    Q hexact hg).linearMap_ker_eq

lemma ker_matrixContract_le_Z2 (n : ℕ) (hn : 2 ≤ n) :
    (matrixContract (K := K) (A := A) n).ker ≤
      Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A) := by
  classical
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let X : Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A := x
  let eW := matrixTensorEquiv2 (K := K) (A := A) n
  have hcomp := congrArg (fun f : Matrix (Fin n) (Fin n) A ⊗[K]
      Matrix (Fin n) (Fin n) A →ₗ[K] Matrix (Fin n) (Fin n) K ⊗[K] (A ⊗[K] A) =>
        f X) (matTensorEquiv_comp_matrixContract_eq (K := K) (A := A) n hn)
  simp only [LinearMap.comp_apply] at hcomp
  have hx0 : matrixContract (K := K) (A := A) n X = 0 := hx
  rw [hx0, map_zero] at hcomp
  have hkerR : (LinearMap.rTensor (A ⊗[K] A)
      (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))) (eW X) = 0 := hcomp.symm
  have hrange : (LinearMap.rTensor (A ⊗[K] A)
      (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).ker =
      (LinearMap.rTensor (A ⊗[K] A)
        (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype).range :=
    rTensor_ker_eq_range_subtype (K := K) (Q := A ⊗[K] A)
      (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))
      (rTensor_mu_surjective (K := K) n)
  have hmemrange : eW X ∈ (LinearMap.rTensor (A ⊗[K] A)
      (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype).range := by
    rw [← hrange]
    exact hkerR
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmemrange
  have hXeq : X = eW.symm ((LinearMap.rTensor (A ⊗[K] A)
      (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) K))).subtype) y) := by
    rw [hy]
    exact (eW.symm_apply_apply X).symm
  change X ∈ Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A)
  rw [hXeq]
  exact preimage_rTensor_ker_mem_Z2 (K := K) (A := A) n hn y

end RankCriterionKer

end ZpdPapers

namespace ZpdPapers

section MatrixRankCriterion

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma pad_fin_binop {α M : Type*} [Zero α] [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n)
    (op : α → α → M) (hzero : ∀ x : α, op x 0 = 0 ∧ op 0 x = 0)
    (a b : Fin m → α) :
    let a' : Fin n → α := fun j => if h : (j : ℕ) < m then a ⟨j, h⟩ else 0
    let b' : Fin n → α := fun j => if h : (j : ℕ) < m then b ⟨j, h⟩ else 0
    (∑ j : Fin n, op (a' j) (b' j)) = ∑ j : Fin m, op (a j) (b j) := by
  classical
  dsimp only
  rw [Finset.sum_fin_eq_sum_range (fun j : Fin n =>
      op (if h : (j : ℕ) < m then a ⟨j, h⟩ else 0)
         (if h : (j : ℕ) < m then b ⟨j, h⟩ else 0))]
  rw [Finset.sum_fin_eq_sum_range (fun j : Fin m => op (a j) (b j))]
  have hleft : ∀ k ∈ Finset.range n,
      (if h : k < n then
        op (if h2 : (⟨k, h⟩ : Fin n) < m then a ⟨k, h2⟩ else 0)
           (if h2 : (⟨k, h⟩ : Fin n) < m then b ⟨k, h2⟩ else 0) else 0) =
      if h : k < m then op (a ⟨k, h⟩) (b ⟨k, h⟩) else 0 := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [dif_pos hkn]
    by_cases hkm : k < m
    · simp only [Fin.lt_def, hkm, dif_pos]
    · simp only [Fin.lt_def, hkm, dif_neg]
      exact (hzero 0).1
  rw [Finset.sum_congr rfl hleft]
  have hzero' : ∀ k ∈ Finset.range n, k ∉ Finset.range m →
      (if h : k < m then op (a ⟨k, h⟩) (b ⟨k, h⟩) else 0) = 0 := by
    intro k _ hk
    have hkm : ¬ k < m := by simpa using hk
    rw [dif_neg hkm]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hm) hzero']

noncomputable def matrixEntrySubmodule (n : ℕ) (S : Submodule K (A ⊗[K] A)) :
    Submodule K (Matrix (Fin n) (Fin n) (A ⊗[K] A)) where
  carrier := {M | ∀ i j : Fin n, M i j ∈ S}
  zero_mem' := by
    intro i j
    exact S.zero_mem
  add_mem' := by
    intro M N hM hN i j
    rw [Matrix.add_apply]
    exact S.add_mem (hM i j) (hN i j)
  smul_mem' := by
    intro c M hM i j
    rw [Matrix.smul_apply]
    exact S.smul_mem c (hM i j)

noncomputable def matrixEntrySubmoduleEquiv (n : ℕ) (S : Submodule K (A ⊗[K] A)) :
    Matrix (Fin n) (Fin n) S ≃ₗ[K] matrixEntrySubmodule (K := K) (A := A) n S where
  toFun M := ⟨Matrix.of fun i j => (M i j : A ⊗[K] A), fun i j => (M i j).2⟩
  invFun Z := Matrix.of fun i j => ⟨Z.1 i j, Z.2 i j⟩
  map_add' := by
    intro M N
    apply Subtype.ext
    ext i j
    rfl
  map_smul' := by
    intro c M
    apply Subtype.ext
    ext i j
    rfl
  left_inv := by
    intro M
    ext i j
    rfl
  right_inv := by
    intro Z
    apply Subtype.ext
    ext i j
    rfl

lemma finrank_matrixEntrySubmodule (n : ℕ) (S : Submodule K (A ⊗[K] A))
    [Module.Finite K S] :
    Module.finrank K (matrixEntrySubmodule (K := K) (A := A) n S) =
      n * n * Module.finrank K S := by
  have h := (matrixEntrySubmoduleEquiv (K := K) (A := A) n S).finrank_eq
  rw [← h, Module.finrank_matrix]
  simp [Fintype.card_fin]

lemma single_entry_mem_map_matrixContract_Rn (n : ℕ) (i l : Fin n)
    {t : A ⊗[K] A} (ht : t ∈ Rn (K := K) (A := A) n) :
    Matrix.single i l t ∈ Submodule.map (matrixContract (K := K) (A := A) n)
      (Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A)) := by
  classical
  rw [Rn] at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨m, hm, a, b, hprod, rfl⟩
      let a' : Fin n → A := fun j => if h : (j : ℕ) < m then a ⟨j, h⟩ else 0
      let b' : Fin n → A := fun j => if h : (j : ℕ) < m then b ⟨j, h⟩ else 0
      have htsum : (∑ j : Fin n, a' j ⊗ₜ[K] b' j) =
          ∑ j : Fin m, a j ⊗ₜ[K] b j := by
        exact pad_fin_binop hm (fun x y : A => x ⊗ₜ[K] y)
          (fun x => ⟨by simp, by simp⟩) a b
      have hprodsum : (∑ j : Fin n, a' j * b' j) =
          ∑ j : Fin m, a j * b j := by
        exact pad_fin_binop hm (fun x y : A => x * y)
          (fun x => ⟨mul_zero x, zero_mul x⟩) a b
      let X : Matrix (Fin n) (Fin n) A :=
        Matrix.of fun p q => if p = i then a' q else 0
      let Y : Matrix (Fin n) (Fin n) A :=
        Matrix.of fun p q => if q = l then b' p else 0
      have hXY : X * Y = 0 := by
        ext p q
        rw [Matrix.mul_apply, Matrix.zero_apply]
        by_cases hpi : p = i
        · by_cases hql : q = l
          · subst p; subst q
            calc (∑ r : Fin n, X i r * Y r l)
                = ∑ r : Fin n, a' r * b' r := by
                  apply Finset.sum_congr rfl
                  intro r _
                  simp [X, Y]
              _ = ∑ r : Fin m, a r * b r := hprodsum
              _ = 0 := hprod
          · apply Finset.sum_eq_zero
            intro r _
            have hy : Y r q = 0 := by simp [Y, hql]
            rw [hy, mul_zero]
        · apply Finset.sum_eq_zero
          intro r _
          have hx : X p r = 0 := by simp [X, hpi]
          rw [hx, zero_mul]
      have hmemZ2 : X ⊗ₜ[K] Y ∈ Z2Algebra (K := K)
          (A := Matrix (Fin n) (Fin n) A) :=
        tmul_mem_Z2 (μ := mulBilin (K := K) (A := Matrix (Fin n) (Fin n) A))
          (by simpa [mulBilin] using hXY)
      have hmap : matrixContract (K := K) (A := A) n (X ⊗ₜ[K] Y) =
          Matrix.single i l (∑ j : Fin m, a j ⊗ₜ[K] b j) := by
        ext p q
        rw [matrixContract_tmul_apply, Matrix.single_apply]
        by_cases hpi : p = i
        · by_cases hql : q = l
          · subst p; subst q
            rw [if_pos ⟨rfl, rfl⟩]
            calc (∑ r : Fin n, X i r ⊗ₜ[K] Y r l)
                = ∑ r : Fin n, a' r ⊗ₜ[K] b' r := by
                  apply Finset.sum_congr rfl
                  intro r _
                  simp [X, Y]
              _ = ∑ r : Fin m, a r ⊗ₜ[K] b r := htsum
          · rw [if_neg (fun h => hql h.2.symm)]
            apply Finset.sum_eq_zero
            intro r _
            have hy : Y r q = 0 := by simp [Y, hql]
            rw [hy]
            simp [TensorProduct.tmul_zero]
        · rw [if_neg (fun h => hpi h.1.symm)]
          apply Finset.sum_eq_zero
          intro r _
          have hx : X p r = 0 := by simp [X, hpi]
          rw [hx]
          simp [TensorProduct.zero_tmul]
      apply Submodule.mem_map.mpr
      refine ⟨X ⊗ₜ[K] Y, hmemZ2, ?_⟩
      rw [hmap]
  | zero =>
      rw [Matrix.single_zero]
      exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
      rw [Matrix.single_add]
      exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
      rw [← Matrix.smul_single]
      exact Submodule.smul_mem _ c ih

lemma matrixContract_Z2_eq_Rn (n : ℕ) :
    Submodule.map (matrixContract (K := K) (A := A) n)
      (Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A)) =
      matrixEntrySubmodule (K := K) (A := A) n (Rn (K := K) (A := A) n) := by
  classical
  apply le_antisymm
  · rw [Z2Algebra_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rcases ht with ⟨X, Y, hXY, rfl⟩
    intro i l
    rw [matrixContract_tmul_apply]
    apply Submodule.subset_span
    refine ⟨n, le_rfl, fun j => X i j, fun j => Y j l, ?_, rfl⟩
    have h := congrFun (congrFun hXY i) l
    simpa [Matrix.mul_apply] using h
  · intro M hM
    rw [Matrix.matrix_eq_sum_single M]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact single_entry_mem_map_matrixContract_Rn n i j (hM i j)

end MatrixRankCriterion

end ZpdPapers

namespace ZpdPapers

section StringRankCriterion

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma matrix_single_mul_single_general (n : ℕ) (i j k l : Fin n) (a b : A) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    rw [if_pos rfl]
    exact Matrix.single_mul_single_same a i j l b
  · rw [if_neg hjk]
    exact Matrix.single_mul_single_of_ne a i j k hjk b

lemma mulMap_matrix_eq_entryMul_contract (n : ℕ) :
    mulMap (K := K) (A := Matrix (Fin n) (Fin n) A) =
      (matrixEntryMul (K := K) (A := A) n).comp
        (matrixContract (K := K) (A := A) n) := by
  classical
  apply matrix_tensor_ext n
  intro i j k l a b
  rw [LinearMap.comp_apply, mulMap_tmul, matrix_single_mul_single_general,
    matrixContract_tmul_single]
  by_cases hjk : j = k
  · have hL : (if j = k then Matrix.single i l (a * b) else 0) =
        Matrix.single i l (a * b) := if_pos hjk
    have hR : (if j = k then Matrix.single i l (a ⊗ₜ[K] b) else 0) =
        Matrix.single i l (a ⊗ₜ[K] b) := if_pos hjk
    rw [hL, hR]
    ext p q
    rw [matrixEntryMul_apply]
    simp only [Matrix.single_apply]
    by_cases hpq : i = p ∧ l = q
    · rw [if_pos hpq, if_pos hpq]
      exact mulMap_tmul (K := K) (A := A) (x := a) (y := b)
    · rw [if_neg hpq, if_neg hpq]
      exact (map_zero (mulMap (K := K) (A := A))).symm
  · have hL : (if j = k then Matrix.single i l (a * b) else 0) = 0 := if_neg hjk
    have hR : (if j = k then Matrix.single i l (a ⊗ₜ[K] b) else 0) = 0 := if_neg hjk
    rw [hL, hR, map_zero]

lemma ker_matrixEntryMul_eq (n : ℕ) :
    (matrixEntryMul (K := K) (A := A) n).ker =
      matrixEntrySubmodule (K := K) (A := A) n
        (LinearMap.ker (mulMap (K := K) (A := A))) := by
  ext Z
  constructor
  · intro hZ i j
    have h := congrFun (congrFun hZ i) j
    rw [LinearMap.mem_ker] at hZ
    have h' : mulMap (K := K) (A := A) (Z i j) = 0 := by
      simpa [matrixEntryMul, hZ] using h
    exact h'
  · intro hZ
    rw [LinearMap.mem_ker]
    ext i j
    have h := hZ i j
    change mulMap (K := K) (A := A) (Z i j) = 0
    exact h

lemma ker_mulMap_matrix_eq_comap_contract (n : ℕ) :
    LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) A)) =
      Submodule.comap (matrixContract (K := K) (A := A) n)
        (matrixEntrySubmodule (K := K) (A := A) n
          (LinearMap.ker (mulMap (K := K) (A := A)))) := by
  rw [mulMap_matrix_eq_entryMul_contract, LinearMap.ker_comp, ker_matrixEntryMul_eq]

lemma matrixContract_surjective (n : ℕ) :
    Function.Surjective (matrixContract (K := K) (A := A) n) := by
  classical
  have hsingle : ∀ (i l : Fin n) (z : A ⊗[K] A),
      Matrix.single i l z ∈ (matrixContract (K := K) (A := A) n).range := by
    intro i l z
    induction z using TensorProduct.induction_on with
    | zero =>
        rw [Matrix.single_zero]
        exact Submodule.zero_mem _
    | tmul a b =>
        refine ⟨Matrix.single i l a ⊗ₜ[K] Matrix.single l l b, ?_⟩
        rw [matrixContract_tmul_single, if_pos rfl]
    | add z₁ z₂ ih₁ ih₂ =>
        rw [Matrix.single_add]
        exact Submodule.add_mem _ ih₁ ih₂
  intro Z
  have hZ : Z = ∑ i : Fin n, ∑ l : Fin n, Matrix.single i l (Z i l) :=
    Matrix.matrix_eq_sum_single Z
  have hmem : (∑ i : Fin n, ∑ l : Fin n, Matrix.single i l (Z i l)) ∈
      (matrixContract (K := K) (A := A) n).range := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact hsingle i l (Z i l)
  rw [← hZ] at hmem
  exact LinearMap.mem_range.mp hmem

lemma map_matrixContract_ker_eq (n : ℕ) :
    Submodule.map (matrixContract (K := K) (A := A) n)
      (LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) A))) =
      matrixEntrySubmodule (K := K) (A := A) n
        (LinearMap.ker (mulMap (K := K) (A := A))) := by
  classical
  apply le_antisymm
  · intro Y hY
    rcases Submodule.mem_map.mp hY with ⟨X, hX, rfl⟩
    rw [ker_mulMap_matrix_eq_comap_contract] at hX
    exact hX
  · intro Y hY
    obtain ⟨X, rfl⟩ := matrixContract_surjective (K := K) (A := A) n Y
    apply Submodule.mem_map.mpr
    refine ⟨X, ?_, rfl⟩
    rw [ker_mulMap_matrix_eq_comap_contract]
    exact hY

lemma Z2_le_ker_mulMap_general :
    Z2Algebra (K := K) (A := A) ≤
      LinearMap.ker (mulMap (K := K) (A := A)) := by
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact Z2_le_ker_tensorMul (mulBilin (K := K) (A := A))

lemma finrank_comap_subtype_eq {V : Type*} [AddCommGroup V] [Module K V]
    (S T : Submodule K V) (hT : T ≤ S) :
    Module.finrank K (Submodule.comap S.subtype T) = Module.finrank K T := by
  classical
  let e : T ≃ₗ[K] Submodule.comap S.subtype T :=
    { toFun := fun x => ⟨⟨x.1, hT x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intro x z; rfl
      map_smul' := by intro c x; rfl }
  exact e.finrank_eq.symm

lemma finrank_sub_eq_map_diff {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (Z Ksub : Submodule K V)
    (hkerZ : LinearMap.ker f ≤ Z) (hZK : Z ≤ Ksub) :
    Module.finrank K Ksub - Module.finrank K Z =
      Module.finrank K (Submodule.map f Ksub) - Module.finrank K (Submodule.map f Z) := by
  have hrangeK : (f.domRestrict Ksub).range = Submodule.map f Ksub := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrangeZ : (f.domRestrict Z).range = Submodule.map f Z := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hkerK : Module.finrank K (f.domRestrict Ksub).ker =
      Module.finrank K (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict]
    exact finrank_comap_subtype_eq Ksub (LinearMap.ker f) (le_trans hkerZ hZK)
  have hkerZ' : Module.finrank K (f.domRestrict Z).ker =
      Module.finrank K (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict]
    exact finrank_comap_subtype_eq Z (LinearMap.ker f) hkerZ
  have hK := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Ksub)
  have hZ := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Z)
  rw [hrangeK, hkerK] at hK
  rw [hrangeZ, hkerZ'] at hZ
  have hK' : Module.finrank K Ksub =
      Module.finrank K (Submodule.map f Ksub) + Module.finrank K (LinearMap.ker f) := by
    rw [← hK, add_comm]
  have hZ' : Module.finrank K Z =
      Module.finrank K (Submodule.map f Z) + Module.finrank K (LinearMap.ker f) := by
    rw [← hZ, add_comm]
  rw [hK', hZ', Nat.add_sub_add_right]

end StringRankCriterion

end ZpdPapers

namespace ZpdPapers

section RankCriterionTheorem

variable {K : Type*} [Field K] {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Theorem `thm:rank-criterion`: matrix-unit rank criterion for `M_n(A)`. -/
theorem rank_criterion [FiniteDimensional K A] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K
        (kerQuotZ2 (K := K)
          (mulMap (K := K) (A := Matrix (Fin n) (Fin n) A))
          (Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A))) =
      n ^ 2 *
        (Module.finrank K (LinearMap.ker (mulMap (K := K) (A := A))) -
          Module.finrank K (Rn (K := K) (A := A) n)) := by
  classical
  let U := Matrix (Fin n) (Fin n) A
  let f : U ⊗[K] U →ₗ[K] Matrix (Fin n) (Fin n) (A ⊗[K] A) :=
    matrixContract (K := K) (A := A) n
  let Z : Submodule K (U ⊗[K] U) := Z2Algebra (K := K) (A := U)
  let Ksub : Submodule K (U ⊗[K] U) :=
    LinearMap.ker (mulMap (K := K) (A := U))
  have hZle : Z ≤ Ksub := by
    dsimp [Z, Ksub, U]
    exact Z2_le_ker_mulMap_general (K := K) (A := Matrix (Fin n) (Fin n) A)
  have hkerZ : LinearMap.ker f ≤ Z := by
    dsimp [f, Z, U]
    exact ker_matrixContract_le_Z2 (K := K) (A := A) n hn
  change Module.finrank K
      (kerQuotZ2 (K := K) (mulMap (K := K) (A := U)) Z) =
      n ^ 2 * (Module.finrank K (LinearMap.ker (mulMap (K := K) (A := A))) -
        Module.finrank K (Rn (K := K) (A := A) n))
  have hquot : Module.finrank K
      (kerQuotZ2 (K := K) (mulMap (K := K) (A := U)) Z) =
      Module.finrank K (LinearMap.ker (mulMap (K := K) (A := U))) -
        Module.finrank K Z := by
    have h1 : Module.finrank K
        (kerQuotZ2 (K := K) (mulMap (K := K) (A := U)) Z) =
        Module.finrank K (LinearMap.ker (mulMap (K := K) (A := U))) -
          Module.finrank K (submoduleInKer (K := K)
            (mulMap (K := K) (A := U)) Z) := by
      dsimp [kerQuotZ2]
      exact Submodule.finrank_quotient _
    rw [h1, finrank_submoduleInKer (K := K)
      (mulMap (K := K) (A := U)) Z hZle]
  rw [hquot]
  have hdiff := finrank_sub_eq_map_diff (K := K) (f := f) (Z := Z) (Ksub := Ksub) hkerZ hZle
  rw [hdiff]
  have hmapK : Submodule.map f Ksub =
      matrixEntrySubmodule (K := K) (A := A) n
        (LinearMap.ker (mulMap (K := K) (A := A))) := by
    dsimp [f, Ksub, U]
    exact map_matrixContract_ker_eq (K := K) (A := A) n
  have hmapZ : Submodule.map f Z =
      matrixEntrySubmodule (K := K) (A := A) n
        (Rn (K := K) (A := A) n) := by
    dsimp [f, Z, U]
    exact matrixContract_Z2_eq_Rn (K := K) (A := A) n
  rw [hmapK, hmapZ]
  rw [finrank_matrixEntrySubmodule (K := K) (A := A) n
      (LinearMap.ker (mulMap (K := K) (A := A))),
    finrank_matrixEntrySubmodule (K := K) (A := A) n (Rn (K := K) (A := A) n)]
  rw [pow_two, ← Nat.mul_sub_left_distrib]

end RankCriterionTheorem

end ZpdPapers

namespace ZpdPapers

section IdealClosure

variable (K : Type*) [Field K] (n : ℕ)

/-- The unitization `A^#` of `CounterAlgebra K d`. -/
noncomputable abbrev CounterUnit (K : Type*) [Field K] (d : ℕ) : Type _ :=
  Unitization K (CounterAlgebra K d)

local notation "A" => CounterAlgebra K (n + 1)
local notation "U" => CounterUnit K (n + 1)
local notation "B" => Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))
local notation "M" => Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1))

/-- The unitization of a counterexample algebra satisfies the scalar tower law. -/
noncomputable instance counterUnit_isScalarTower :
    IsScalarTower K (CounterUnit K (n + 1)) (CounterUnit K (n + 1)) where
  smul_assoc := by
    intro r x y
    simp only [smul_eq_mul]
    rw [Algebra.smul_def r x, Algebra.smul_def r (x * y), mul_assoc]

/-- The scalar action on the unitization commutes with multiplication on both sides. -/
noncomputable instance counterUnit_smulCommClass :
    SMulCommClass K (CounterUnit K (n + 1)) (CounterUnit K (n + 1)) where
  smul_comm := by
    intro r x y
    simp only [smul_eq_mul]
    rw [Algebra.smul_def r (x * y), Algebra.smul_def r y]
    rw [← mul_assoc, Algebra.commutes r x, mul_assoc]

/-- The matrix scalar tower law for the unitized counterexample algebra. -/
noncomputable instance counterMatrixIsScalarTower :
    IsScalarTower K (Matrix (Fin n) (Fin n) (CounterUnit K (n + 1)))
      (Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) :=
  @Matrix.Semiring.isScalarTower (Fin n) K (CounterUnit K (n + 1))
    inferInstance inferInstance inferInstance inferInstance inferInstance

/-- Scalar multiplication commutes with matrix multiplication on both sides. -/
noncomputable instance counterMatrixSmulCommClass :
    SMulCommClass K (Matrix (Fin n) (Fin n) (CounterUnit K (n + 1)))
      (Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) :=
  @Matrix.Semiring.smulCommClass (Fin n) K (CounterUnit K (n + 1))
    inferInstance inferInstance inferInstance inferInstance inferInstance

lemma counterUnit_fst_sum {ι : Type*} (s : Finset ι) (f : ι → U) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Unitization.fst_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Unitization.fst_add, ih]

/-- The entrywise image of `M_n(A)` inside `M_n(A^#)` is a two-sided ideal. -/
noncomputable def counterMatrixIdeal : TwoSidedIdeal B :=
  TwoSidedIdeal.mk'
    {X : B | ∀ i j : Fin n, (X i j).fst = 0}
    (by
      intro i j
      change (0 : U).fst = 0
      exact Unitization.fst_zero)
    (by
      intro x y hx hy i j
      rw [Matrix.add_apply, Unitization.fst_add, hx i j, hy i j, add_zero])
    (by
      intro x hx i j
      rw [Matrix.neg_apply, Unitization.fst_neg, hx i j, neg_zero])
    (by
      intro x y hy i j
      rw [Matrix.mul_apply]
      rw [counterUnit_fst_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [Unitization.fst_mul, hy k j, mul_zero])
    (by
      intro x y hx i j
      rw [Matrix.mul_apply]
      rw [counterUnit_fst_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [Unitization.fst_mul, hx i k, zero_mul])

lemma mem_counterMatrixIdeal {X : B} :
    X ∈ counterMatrixIdeal K n ↔ ∀ i j : Fin n, (X i j).fst = 0 := by
  unfold counterMatrixIdeal
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ X

/-- The same carrier as a `K`-submodule, used to equip the ideal with its
`K`-module structure. -/
noncomputable def counterMatrixSubmodule : Submodule K B where
  carrier := (counterMatrixIdeal K n : Set B)
  zero_mem' := by
    rw [SetLike.mem_coe, mem_counterMatrixIdeal]
    intro i j
    change (0 : U).fst = 0
    exact Unitization.fst_zero
  add_mem' := by
    intro x y hx hy
    rw [SetLike.mem_coe, mem_counterMatrixIdeal] at hx hy
    rw [SetLike.mem_coe, mem_counterMatrixIdeal]
    intro i j
    rw [Matrix.add_apply, Unitization.fst_add, hx i j, hy i j, add_zero]
  smul_mem' := by
    intro c x hx
    rw [SetLike.mem_coe, mem_counterMatrixIdeal] at hx
    rw [SetLike.mem_coe, mem_counterMatrixIdeal]
    intro i j
    rw [Matrix.smul_apply, Unitization.fst_smul, hx i j, smul_zero]

noncomputable instance counterMatrixIdealModule :
    Module K ↥(counterMatrixIdeal K n) :=
  inferInstanceAs (Module K ↥(counterMatrixSubmodule K n))

noncomputable instance counterMatrixIdealIsScalarTower :
    IsScalarTower K ↥(counterMatrixIdeal K n) ↥(counterMatrixIdeal K n) where
  smul_assoc := by
    intro r x y
    apply Subtype.ext
    exact smul_assoc r (x : B) (y : B)

noncomputable instance counterMatrixIdealSmulCommClass :
    SMulCommClass K ↥(counterMatrixIdeal K n) ↥(counterMatrixIdeal K n) where
  smul_comm := by
    intro r x y
    apply Subtype.ext
    exact smul_comm r (x : B) (y : B)

/-- Entrywise inclusion `M_n(A) → M_n(A^#)`. -/
noncomputable def matrixInr : M →ₗ[K] B where
  toFun X := Matrix.of fun i j => (X i j : U)
  map_add' := by
    intro X Y
    apply Matrix.ext
    intro i j
    change ((↑((X + Y) i j) : U)) = (↑(X i j) : U) + (↑(Y i j) : U)
    rw [Matrix.add_apply]
    exact Unitization.inr_add K (X i j) (Y i j)
  map_smul' := by
    intro c X
    apply Matrix.ext
    intro i j
    change ((↑((c • X) i j) : U)) = c • (↑(X i j) : U)
    rw [Matrix.smul_apply]
    exact Unitization.inr_smul (R := K) c (X i j)

@[simp] lemma matrixInr_apply (X : M) (i j : Fin n) :
    matrixInr K n X i j = (X i j : U) := rfl

lemma matrixInr_mem_counterMatrixIdeal (X : M) :
    matrixInr K n X ∈ counterMatrixIdeal K n := by
  rw [mem_counterMatrixIdeal]
  intro i j
  change ((↑(X i j) : U).fst) = 0
  rfl

lemma mem_counterMatrixIdeal_iff_exists (Y : B) :
    Y ∈ counterMatrixIdeal K n ↔ ∃ X : M, matrixInr K n X = Y := by
  constructor
  · intro hY
    let X : M := Matrix.of fun i j => (Y i j).snd
    refine ⟨X, ?_⟩
    apply Matrix.ext
    intro i j
    change (↑((Y i j).snd) : U) = Y i j
    have hfst : (Y i j).fst = 0 := (mem_counterMatrixIdeal K n).mp hY i j
    have h := Unitization.inl_fst_add_inr_snd_eq (Y i j)
    simp only [hfst, Unitization.inl_zero, zero_add] at h
    exact h
  · rintro ⟨X, rfl⟩
    exact matrixInr_mem_counterMatrixIdeal K n X

/-- Linear equivalence between `M_n(A)` and the entrywise ideal in `M_n(A^#)`. -/
noncomputable def counterIdealEquiv : M ≃ₗ[K] ↥(counterMatrixIdeal K n) where
  toFun X := ⟨matrixInr K n X, matrixInr_mem_counterMatrixIdeal K n X⟩
  invFun x := Matrix.of fun i j => (x.val i j).snd
  map_add' := by
    intro X Y
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ((↑((X + Y) i j) : U)) = (↑(X i j) : U) + (↑(Y i j) : U)
    rw [Matrix.add_apply]
    exact Unitization.inr_add K (X i j) (Y i j)
  map_smul' := by
    intro c X
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ((↑((c • X) i j) : U)) = c • (↑(X i j) : U)
    rw [Matrix.smul_apply]
    exact Unitization.inr_smul (R := K) c (X i j)
  left_inv := by
    intro X
    apply Matrix.ext
    intro i j
    change ((↑(X i j) : U).snd) = X i j
    rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (↑((x.val i j).snd) : U) = x.val i j
    have hfst : (x.val i j).fst = 0 := (mem_counterMatrixIdeal K n).mp x.property i j
    have h := Unitization.inl_fst_add_inr_snd_eq (x.val i j)
    simp only [hfst, Unitization.inl_zero, zero_add] at h
    exact h

lemma counterIdealEquiv_mul (X Y : M) :
    counterIdealEquiv K n (X * Y) =
      counterIdealEquiv K n X * counterIdealEquiv K n Y := by
  apply Subtype.ext
  change matrixInr K n (X * Y) = matrixInr K n X * matrixInr K n Y
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change ((↑((X * Y) i j) : U)) =
    ∑ k : Fin n, ((X i k : A) : U) * ((Y k j : A) : U)
  rw [Matrix.mul_apply]
  have hsum : ((∑ k : Fin n, X i k * Y k j : A) : U) =
      ∑ k : Fin n, ((X i k * Y k j : A) : U) := by
    exact map_sum (Unitization.inrHom K K A)
      (fun k : Fin n => X i k * Y k j) Finset.univ
  rw [hsum]
  apply Finset.sum_congr rfl
  intro k _
  exact Unitization.inr_mul K (X i k) (Y k j)

end IdealClosure

section IdealClosureTheorems

variable (K : Type*) [Field K] (n : ℕ)

/-- `M_n(A^#)` is a (unital) zpd algebra over `K`, by Corollary 2.17(a). -/
theorem cor_ideal_closure_zpd (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K)
      (A := Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) :=
  cor_217_a (K := K) (B := CounterUnit K (n + 1)) n hn

/-- Explicit unitality of `M_n(A^#)` together with its zpd property. -/
theorem cor_ideal_closure_unital_zpd (hn : 2 ≤ n) :
    (∀ X : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1)),
      (1 : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) * X = X ∧
        X * (1 : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) = X) ∧
      IsZPDAlgebra (K := K)
        (A := Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) :=
  ⟨fun X => ⟨one_mul X, mul_one X⟩, cor_ideal_closure_zpd K n hn⟩

/-- The entrywise ideal `M_n(A)` inside `M_n(A^#)` is not zpd. -/
theorem cor_ideal_closure_not_zpd (hn : 2 ≤ n) :
    ¬ IsZPDAlgebra (K := K) (A := ↥(counterMatrixIdeal K n)) := by
  intro hz
  let e := counterIdealEquiv K n
  let ψ : ↥(counterMatrixIdeal K n) →ₗ[K] ↥(counterMatrixIdeal K n) →ₗ[K] K :=
    (counterPhi K n hn).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hψzero : ∀ x y : ↥(counterMatrixIdeal K n), x * y = 0 → ψ x y = 0 := by
    intro x y hxy
    have hsym : e.symm x * e.symm y = 0 := by
      apply e.injective
      have hm := counterIdealEquiv_mul K n (e.symm x) (e.symm y)
      rw [hm, e.apply_symm_apply, e.apply_symm_apply]
      rw [map_zero, hxy]
    change counterPhi K n hn (e.symm x) (e.symm y) = 0
    exact counterPhi_eq_zero_of_mul_eq_zero K n hn hsym
  obtain ⟨τ, hτ⟩ := hz ψ hψzero
  let tau' : Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)) →ₗ[K] K :=
    τ.comp e.toLinearMap
  have hfac : ∀ X Y : Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)),
      counterPhi K n hn X Y = tau' (X * Y) := by
    intro X Y
    have h := hτ (e X) (e Y)
    have hleft : ψ (e X) (e Y) =
        counterPhi K n hn X Y := by
      change counterPhi K n hn (e.symm (e X)) (e.symm (e Y)) =
        counterPhi K n hn X Y
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [hleft] at h
    rw [h]
    change τ (e X * e Y) = τ (e (X * Y))
    rw [counterIdealEquiv_mul K n X Y]
  have h1 := hfac (testX K n hn) (testY K n hn)
  have h2 := hfac (testX' K n hn) (testY' K n hn)
  rw [counterPhi_testXY K n hn] at h1
  rw [counterPhi_testX'Y' K n hn] at h2
  rw [testX_mul_testY_eq K n hn] at h1
  rw [← h1] at h2
  exact zero_ne_one h2

/-- Corollary `cor:ideal-closure`: `M_n(A^#)` is unital zpd over `K`, and
its entrywise ideal `M_n(A)` is a two-sided ideal that is not zpd. -/
theorem cor_ideal_closure (hn : 2 ≤ n) :
    (∀ X : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1)),
      (1 : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) * X = X ∧
        X * (1 : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) = X) ∧
      IsZPDAlgebra (K := K)
        (A := Matrix (Fin n) (Fin n) (CounterUnit K (n + 1))) ∧
      (∀ Y : Matrix (Fin n) (Fin n) (CounterUnit K (n + 1)),
        Y ∈ counterMatrixIdeal K n ↔
          ∃ X : Matrix (Fin n) (Fin n) (CounterAlgebra K (n + 1)),
            matrixInr K n X = Y) ∧
      ¬ IsZPDAlgebra (K := K) (A := ↥(counterMatrixIdeal K n)) :=
  ⟨fun X => ⟨one_mul X, mul_one X⟩,
    cor_ideal_closure_zpd K n hn,
    mem_counterMatrixIdeal_iff_exists K n,
    cor_ideal_closure_not_zpd K n hn⟩

end IdealClosureTheorems

end ZpdPapers

namespace ZpdPapers

section FailureCertificate

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

variable {n : ℕ}

/-- The `K`-linear embedding `a ↦ E_{ij}(a)` into `M_n(A)`. -/
noncomputable def matUnitLin (n : ℕ) (i j : Fin n) :
    A →ₗ[K] Matrix (Fin n) (Fin n) A where
  toFun a := Matrix.single i j a
  map_add' a b := by
    rw [Matrix.single_add]
  map_smul' c a := by
    exact (Matrix.smul_single c i j a).symm

/-- The bilinear functional `φ(E_{ij}(a), E_{kl}(b)) = δ_{jk} λ(a ⊗ b)`.
On general matrices it is the entrywise convolution
`φ(X, Y) = ∑_{i,l,j} λ(X_{ij} ⊗ Y_{jl})`. -/
noncomputable def failurePhi (n : ℕ) (lam : A ⊗[K] A →ₗ[K] K) :
    Matrix (Fin n) (Fin n) A →ₗ[K] Matrix (Fin n) (Fin n) A →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun X Y => ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
      lam (X i j ⊗ₜ[K] Y j l))
    (by
      intro X X' Y
      simp [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (by
      intro c X Y
      simp only [Matrix.smul_apply, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul,
        Finset.mul_sum])
    (by
      intro X Y Y'
      simp [Matrix.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by
      intro c X Y
      simp only [Matrix.smul_apply, TensorProduct.tmul_smul, map_smul, smul_eq_mul,
        Finset.mul_sum])

@[simp] lemma failurePhi_apply (n : ℕ) (lam : A ⊗[K] A →ₗ[K] K)
    (X Y : Matrix (Fin n) (Fin n) A) :
    failurePhi n lam X Y =
      ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
        lam (X i j ⊗ₜ[K] Y j l) := rfl

/-- On matrix units the functional is `δ_{jk} λ(a ⊗ b)`. -/
lemma failurePhi_single_single (n : ℕ) (lam : A ⊗[K] A →ₗ[K] K)
    (i j k l : Fin n) (a b : A) :
    failurePhi n lam (Matrix.single i j a) (Matrix.single k l b) =
      if j = k then lam (a ⊗ₜ[K] b) else 0 := by
  rw [failurePhi_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · by_cases hjk : j = k
      · subst k
        rw [Finset.sum_eq_single j]
        · simp only [Matrix.single_apply_same, ite_true]
        · intro j' _ hj'
          simp [Ne.symm hj']
        · intro h
          exact absurd (Finset.mem_univ j) h
      · rw [ite_eq_right (fun h => absurd h hjk)]
        apply Finset.sum_eq_zero
        intro j' _
        by_cases hj' : j' = j
        · subst hj'
          simp [Ne.symm hjk]
        · simp [Ne.symm hj']
    · intro l' _ hl'
      apply Finset.sum_eq_zero
      intro j' _
      simp [Ne.symm hl']
    · intro h
      exact absurd (Finset.mem_univ l) h
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro l' _
    apply Finset.sum_eq_zero
    intro j' _
    simp [Ne.symm hi']
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- For `XY = 0`, each row-column contraction `∑_j X_{ij} ⊗ Y_{jl}` lies
in `R_n(A)`. -/
lemma sum_tmul_mem_Rn (n : ℕ) {X Y : Matrix (Fin n) (Fin n) A}
    (hXY : X * Y = 0) (i l : Fin n) :
    (∑ j : Fin n, X i j ⊗ₜ[K] Y j l) ∈ Rn (K := K) (A := A) n := by
  refine Submodule.subset_span ⟨n, le_rfl, fun j => X i j, fun j => Y j l, ?_, rfl⟩
  have h : (X * Y) i l = 0 := by
    rw [hXY]
    rfl
  rwa [Matrix.mul_apply] at h

/-- `φ` vanishes on all zero products whenever `λ` vanishes on `R_n(A)`. -/
lemma failurePhi_eq_zero_of_mul_eq_zero (n : ℕ) (lam : A ⊗[K] A →ₗ[K] K)
    (hlam : ∀ t ∈ Rn (K := K) (A := A) n, lam t = 0)
    {X Y : Matrix (Fin n) (Fin n) A} (hXY : X * Y = 0) :
    failurePhi n lam X Y = 0 := by
  rw [failurePhi_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro l _
  rw [← map_sum]
  exact hlam _ (sum_tmul_mem_Rn n hXY i l)

/-- If `z ∈ ker m_A` with `λ(z) ≠ 0` and `λ` kills `R_n`, then `φ` does not
factor through matrix multiplication. -/
lemma failurePhi_not_factors (n : ℕ) (hn : 2 ≤ n)
    (lam : A ⊗[K] A →ₗ[K] K) {z : A ⊗[K] A}
    (hzker : z ∈ LinearMap.ker (LinearMap.mul' K A))
    (_hlam : ∀ t ∈ Rn (K := K) (A := A) n, lam t = 0)
    (hlamz : lam z ≠ 0) :
    ¬ ∃ tau : Matrix (Fin n) (Fin n) A →ₗ[K] K,
      ∀ X Y : Matrix (Fin n) (Fin n) A,
        failurePhi n lam X Y = tau (X * Y) := by
  intro ⟨tau, htau⟩
  let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn⟩
  let e : A →ₗ[K] Matrix (Fin n) (Fin n) A := matUnitLin n i0 i0
  let T : Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A :=
    TensorProduct.map e e z
  have hcomp : (LinearMap.mul' K (Matrix (Fin n) (Fin n) A)).comp
        (TensorProduct.map e e) = e.comp (LinearMap.mul' K A) := by
    apply TensorProduct.ext'
    intro a b
    simp [e, matUnitLin, Matrix.single_mul_single_same]
  have hTker : tensorMul (mulBilin (K := K)
      (A := Matrix (Fin n) (Fin n) A)) T = 0 := by
    have hz : LinearMap.mul' K A z = 0 := LinearMap.mem_ker.mp hzker
    calc tensorMul (mulBilin (K := K) (A := Matrix (Fin n) (Fin n) A)) T
        = (LinearMap.mul' K (Matrix (Fin n) (Fin n) A)) T := rfl
      _ = ((LinearMap.mul' K (Matrix (Fin n) (Fin n) A)).comp
            (TensorProduct.map e e)) z := rfl
      _ = (e.comp (LinearMap.mul' K A)) z := by rw [hcomp]
      _ = e (LinearMap.mul' K A z) := rfl
      _ = 0 := by rw [hz, map_zero]
  let Phi : Matrix (Fin n) (Fin n) A ⊗[K] Matrix (Fin n) (Fin n) A →ₗ[K] K :=
    TensorProduct.lift (failurePhi n lam)
  have hPhi_e : Phi.comp (TensorProduct.map e e) = lam := by
    apply TensorProduct.ext'
    intro a b
    change Phi ((TensorProduct.map e e) (a ⊗ₜ[K] b)) = lam (a ⊗ₜ[K] b)
    rw [TensorProduct.map_tmul]
    change TensorProduct.lift (failurePhi n lam) (e a ⊗ₜ[K] e b) =
      lam (a ⊗ₜ[K] b)
    rw [TensorProduct.lift.tmul]
    change failurePhi n lam (Matrix.single i0 i0 a) (Matrix.single i0 i0 b) =
      lam (a ⊗ₜ[K] b)
    rw [failurePhi_single_single]
    simp only [ite_true]
  have hPhi_eq_tau : Phi = tau.comp (tensorMul (mulBilin (K := K)
      (A := Matrix (Fin n) (Fin n) A))) := by
    apply TensorProduct.ext'
    intro X Y
    rw [show Phi (X ⊗ₜ[K] Y) = failurePhi n lam X Y by simp [Phi]]
    rw [htau X Y]
    simp [tensorMul_tmul, mulBilin]
  have hPhiT : Phi T = lam z := by
    have h := congrArg (fun f => f z) hPhi_e
    simpa [T, LinearMap.comp_apply] using h
  have hPhiT0 : Phi T = 0 := by
    rw [hPhi_eq_tau, LinearMap.comp_apply, hTker, map_zero]
  exact hlamz (hPhiT.symm.trans hPhiT0)

/-- Corollary `cor:failure-certificate`: if `R_n(A) ⊊ ker m_A`, there are
`z ∈ ker m_A \ R_n(A)` and `λ : A ⊗ A → K` with `λ(R_n(A)) = 0` and
`λ(z) ≠ 0`, and the resulting bilinear `φ` on `M_n(A)` vanishes on zero
products but does not factor through multiplication. -/
theorem cor_failure_certificate (n : ℕ) (hn : 2 ≤ n)
    (hstrict : Rn (K := K) (A := A) n < LinearMap.ker (LinearMap.mul' K A)) :
    ∃ (z : A ⊗[K] A) (lam : A ⊗[K] A →ₗ[K] K),
      z ∈ LinearMap.ker (LinearMap.mul' K A) ∧
      z ∉ Rn (K := K) (A := A) n ∧
      (∀ t ∈ Rn (K := K) (A := A) n, lam t = 0) ∧
      lam z ≠ 0 ∧
      (∀ X Y : Matrix (Fin n) (Fin n) A, X * Y = 0 →
        failurePhi n lam X Y = 0) ∧
      ¬ ∃ tau : Matrix (Fin n) (Fin n) A →ₗ[K] K,
          ∀ X Y : Matrix (Fin n) (Fin n) A,
            failurePhi n lam X Y = tau (X * Y) := by
  obtain ⟨z, hzker, hznot⟩ := exists_mem_notMem_of_lt hstrict
  obtain ⟨lam, hlamz, hlamker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem
      (p := Rn (K := K) (A := A) n) hznot
      (inferInstance : Module.Projective K
        ((A ⊗[K] A) ⧸ Rn (K := K) (A := A) n))
  have hlam_zero : ∀ t ∈ Rn (K := K) (A := A) n, lam t = 0 := by
    intro t ht
    have hmem : lam t ∈ (Rn (K := K) (A := A) n).map lam :=
      Submodule.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hlamker] at hmem
    simpa using hmem
  refine ⟨z, lam, hzker, hznot, hlam_zero, hlamz, ?_, ?_⟩
  · intro X Y hXY
    exact failurePhi_eq_zero_of_mul_eq_zero n lam hlam_zero hXY
  · exact failurePhi_not_factors n hn lam hzker hlam_zero hlamz

/-- Contrapositive form: under `R_n(A) ⊊ ker m_A`, `M_n(A)` is not zpd. -/
theorem cor_failure_certificate_not_zpd (n : ℕ) (hn : 2 ≤ n)
    (hstrict : Rn (K := K) (A := A) n < LinearMap.ker (LinearMap.mul' K A)) :
    ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) := by
  obtain ⟨z, lam, -, -, -, -, hzero, hnot⟩ :=
    cor_failure_certificate n hn hstrict
  intro hz
  obtain ⟨tau, htau⟩ := hz (failurePhi n lam) hzero
  refine hnot ⟨tau, fun X Y => ?_⟩
  simpa [mulBilin] using htau X Y

end FailureCertificate

end ZpdPapers
