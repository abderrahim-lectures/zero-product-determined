import Research.Zpd.AffineRankMonomialNoBorder1

/-!
# Draft: no-border-hit hitting lemma over F2 (part 2: coordinate functionals)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- Projection of a functional on `Ucoord` to its `A`-block component. -/
def Apart (q : Ucoord →ₗ[F2nb] F2nb) : Mat52 F2nb →ₗ[F2nb] F2nb where
  toFun A := q (A, 0, 0)
  map_add' A B := by
    have h : (A + B, (0 : Mat25 F2nb), (0 : Mat2 F2nb)) =
        (A, 0, 0) + (B, 0, 0) := by
      simp only [Prod.mk_add_mk, add_zero]
    rw [h, map_add]
  map_smul' c A := by
    have h : (c • A, (0 : Mat25 F2nb), (0 : Mat2 F2nb)) =
        c • (A, 0, 0) := by
      simp only [Prod.smul_mk, smul_zero]
    rw [h, map_smul]
    rfl

/-- Projection of a functional on `Ucoord` to its `B`-block component. -/
def Bpart (q : Ucoord →ₗ[F2nb] F2nb) : Mat25 F2nb →ₗ[F2nb] F2nb where
  toFun B := q (0, B, 0)
  map_add' A B := by
    have h : ((0 : Mat52 F2nb), A + B, (0 : Mat2 F2nb)) =
        (0, A, 0) + (0, B, 0) := by
      simp only [Prod.mk_add_mk, add_zero]
    rw [h, map_add]
  map_smul' c A := by
    have h : ((0 : Mat52 F2nb), c • A, (0 : Mat2 F2nb)) =
        c • (0, A, 0) := by
      simp only [Prod.smul_mk, smul_zero]
    rw [h, map_smul]
    rfl

/-- Projection of a functional on `Ucoord` to its `D`-block component. -/
def Dpart (q : Ucoord →ₗ[F2nb] F2nb) : Mat2 F2nb →ₗ[F2nb] F2nb where
  toFun D := q (0, 0, D)
  map_add' A B := by
    have h : ((0 : Mat52 F2nb), (0 : Mat25 F2nb), A + B) =
        (0, 0, A) + (0, 0, B) := by
      simp only [Prod.mk_add_mk, add_zero]
    rw [h, map_add]
  map_smul' c A := by
    have h : ((0 : Mat52 F2nb), (0 : Mat25 F2nb), c • A) =
        c • (0, 0, A) := by
      simp only [Prod.smul_mk, smul_zero]
    rw [h, map_smul]
    rfl

lemma q_apply_triple (q : Ucoord →ₗ[F2nb] F2nb) (A : Mat52 F2nb)
    (B : Mat25 F2nb) (D : Mat2 F2nb) :
    q (A, B, D) = q (A, 0, 0) + q (0, B, 0) + q (0, 0, D) := by
  have h : (A, B, D) = (A, 0, 0) + ((0, B, 0) + (0, 0, D)) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [h, map_add, map_add]
  abel

lemma q_eq_zero_of_parts_zero (q : Ucoord →ₗ[F2nb] F2nb)
    (hA : Apart q = 0) (hB : Bpart q = 0) (hD : Dpart q = 0) : q = 0 := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨A, B, D⟩
  rw [q_apply_triple, LinearMap.zero_apply]
  have hA' : q (A, 0, 0) = 0 := by
    change (Apart q) A = 0
    rw [hA]
    rfl
  have hB' : q (0, B, 0) = 0 := by
    change (Bpart q) B = 0
    rw [hB]
    rfl
  have hD' : q (0, 0, D) = 0 := by
    change (Dpart q) D = 0
    rw [hD]
    rfl
  rw [hA', hB', hD', add_zero, add_zero]

lemma outer_zero_right {m n : ℕ} (u : Fin m → F2nb) :
    outer u (0 : Fin n → F2nb) = 0 := by
  ext i j
  simp only [outer, Pi.zero_apply, mul_zero, Matrix.zero_apply]

lemma outer_zero_left {m n : ℕ} (a : Fin n → F2nb) :
    outer (0 : Fin m → F2nb) a = 0 := by
  ext i j
  simp only [outer, Pi.zero_apply, zero_mul, Matrix.zero_apply]

/-- Left root subspace in `A`-coordinates. -/
def kerA (q : Ucoord →ₗ[F2nb] F2nb) : Submodule F2nb V5nb :=
  leftKer (Apart q)

/-- Left root subspace in `B`-coordinates. -/
def LBan (q : Ucoord →ₗ[F2nb] F2nb) : Submodule F2nb V2nb :=
  leftKer (Bpart q)

/-- Left root subspace in `D`-coordinates. -/
def LDsp (q : Ucoord →ₗ[F2nb] F2nb) : Submodule F2nb V2nb :=
  leftKer (Dpart q)

lemma mem_kerA (q : Ucoord →ₗ[F2nb] F2nb) (u : V5nb) :
    u ∈ kerA q ↔ ∀ α : V2nb, q (outer u α, 0, 0) = 0 := Iff.rfl

lemma mem_LBan (q : Ucoord →ₗ[F2nb] F2nb) (l : V2nb) :
    l ∈ LBan q ↔ ∀ c : V5nb, q (0, outer l c, 0) = 0 := Iff.rfl

lemma mem_LDsp (q : Ucoord →ₗ[F2nb] F2nb) (l : V2nb) :
    l ∈ LDsp q ↔ ∀ β : V2nb, q (0, 0, outer l β) = 0 := Iff.rfl

lemma kerA_eq_top_iff (q : Ucoord →ₗ[F2nb] F2nb) :
    kerA q = ⊤ ↔ Apart q = 0 :=
  leftKer_eq_top_iff (Apart q)

lemma LBan_eq_top_iff (q : Ucoord →ₗ[F2nb] F2nb) :
    LBan q = ⊤ ↔ Bpart q = 0 :=
  leftKer_eq_top_iff (Bpart q)

lemma LDsp_eq_top_iff (q : Ucoord →ₗ[F2nb] F2nb) :
    LDsp q = ⊤ ↔ Dpart q = 0 :=
  leftKer_eq_top_iff (Dpart q)

/-- The linear map parametrizing a nine-dimensional subspace `S_{l,u}`. -/
def sluMap (l : V2nb) (u : V5nb) :
    (V2nb × V5nb × V2nb) →ₗ[F2nb] Ucoord where
  toFun p := (outer u p.1, outer l p.2.1, outer l p.2.2)
  map_add' p q := by
    change (outer u (p.1 + q.1), outer l (p.2.1 + q.2.1),
        outer l (p.2.2 + q.2.2)) =
      (outer u p.1 + outer u q.1, outer l p.2.1 + outer l q.2.1,
        outer l p.2.2 + outer l q.2.2)
    rw [outer_add_right, outer_add_right, outer_add_right]
  map_smul' c p := by
    change (outer u (c • p.1), outer l (c • p.2.1), outer l (c • p.2.2)) =
      c • (outer u p.1, outer l p.2.1, outer l p.2.2)
    simp only [Prod.smul_mk, outer_smul_right]

/-- The nine-dimensional subspace `S_{l,u}` of the border space. -/
def SLU (l : V2nb) (u : V5nb) : Submodule F2nb Ucoord :=
  (sluMap l u).range

lemma mem_SLU (l : V2nb) (u : V5nb) (x : Ucoord) :
    x ∈ SLU l u ↔
      ∃ α : V2nb, ∃ c : V5nb, ∃ β : V2nb,
        x = (outer u α, outer l c, outer l β) := by
  constructor
  · intro hx
    rcases hx with ⟨p, rfl⟩
    exact ⟨p.1, p.2.1, p.2.2, rfl⟩
  · rintro ⟨α, c, β, rfl⟩
    exact ⟨(α, c, β), rfl⟩

lemma vanishes_SLU_iff (q : Ucoord →ₗ[F2nb] F2nb) (l : V2nb) (u : V5nb) :
    (∀ x ∈ SLU l u, q x = 0) ↔
      (u ∈ kerA q ∧ l ∈ LBan q ∧ l ∈ LDsp q) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_kerA]
      intro α
      have hx : (outer u α, (0 : Mat25 F2nb), (0 : Mat2 F2nb)) ∈ SLU l u := by
        apply (mem_SLU l u _).mpr
        refine ⟨α, 0, 0, ?_⟩
        simp only [outer_zero_right]
      exact h _ hx
    · rw [mem_LBan]
      intro c
      have hx : ((0 : Mat52 F2nb), outer l c, (0 : Mat2 F2nb)) ∈ SLU l u := by
        apply (mem_SLU l u _).mpr
        refine ⟨0, c, 0, ?_⟩
        simp only [outer_zero_left, outer_zero_right]
      exact h _ hx
    · rw [mem_LDsp]
      intro β
      have hx : ((0 : Mat52 F2nb), (0 : Mat25 F2nb), outer l β) ∈ SLU l u := by
        apply (mem_SLU l u _).mpr
        refine ⟨0, 0, β, ?_⟩
        simp only [outer_zero_left, outer_zero_right]
      exact h _ hx
  · rintro ⟨hu, hB, hD⟩ x hx
    rcases (mem_SLU l u x).mp hx with ⟨α, c, β, rfl⟩
    rw [q_apply_triple]
    have hu' : q (outer u α, (0 : Mat25 F2nb), (0 : Mat2 F2nb)) = 0 :=
      (mem_kerA q u).mp hu α
    have hB' : q ((0 : Mat52 F2nb), outer l c, (0 : Mat2 F2nb)) = 0 :=
      (mem_LBan q l).mp hB c
    have hD' : q ((0 : Mat52 F2nb), (0 : Mat25 F2nb), outer l β) = 0 :=
      (mem_LDsp q l).mp hD β
    rw [hu', hB', hD', add_zero, add_zero]

/-- The component `U_B` in coordinates: `A = 0`. -/
def UBc : Submodule F2nb Ucoord where
  carrier := {x | x.1 = 0}
  add_mem' := by
    intro x y hx hy
    change (x + y).1 = 0
    rw [Prod.fst_add, show x.1 = 0 from hx, show y.1 = 0 from hy, add_zero]
  zero_mem' := by
    change (0 : Ucoord).1 = 0
    rw [Prod.fst_zero]
  smul_mem' := by
    intro c x hx
    change (c • x).1 = 0
    rw [Prod.smul_fst, show x.1 = 0 from hx, smul_zero]

/-- The component `C_B` in coordinates: `B = 0`. -/
def CBc : Submodule F2nb Ucoord where
  carrier := {x | x.2.1 = 0}
  add_mem' := by
    intro x y hx hy
    change (x + y).2.1 = 0
    rw [Prod.snd_add, Prod.fst_add, show x.2.1 = 0 from hx,
      show y.2.1 = 0 from hy, add_zero]
  zero_mem' := by
    change (0 : Ucoord).2.1 = 0
    rw [Prod.snd_zero, Prod.fst_zero]
  smul_mem' := by
    intro c x hx
    change (c • x).2.1 = 0
    rw [Prod.smul_snd, Prod.smul_fst, show x.2.1 = 0 from hx, smul_zero]

lemma mem_UBc (x : Ucoord) : x ∈ UBc ↔ x.1 = 0 := Iff.rfl
lemma mem_CBc (x : Ucoord) : x ∈ CBc ↔ x.2.1 = 0 := Iff.rfl

end Monomial
end ZpdAffineRank
