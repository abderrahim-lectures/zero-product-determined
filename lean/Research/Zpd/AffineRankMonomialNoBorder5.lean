import Research.Zpd.AffineRankMonomialNoBorder4

/-!
# Draft: no-border-hit hitting lemma over F2 (part 5: fibre hitting theorem)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- Every codimension-three affine fibre of a surjection `Ucoord → F₂³` meets one
of the components `U_B`, `C_B`, or `S_{l,u}` with `l, u ≠ 0`. -/
theorem fibre_hits_coord
    (π : Ucoord →ₗ[F2nb] (Fin 3 → F2nb))
    (hπ : Function.Surjective π)
    (b : Fin 3 → F2nb) (hb : b ≠ 0) :
    ∃ x : Ucoord, π x = b ∧
      (x.1 = 0 ∨ x.2.1 = 0 ∨
        ∃ (l : V2nb) (u : V5nb), l ≠ 0 ∧ u ≠ 0 ∧ x ∈ SLU l u) := by
  by_contra hno
  push_neg at hno
  -- `hno`: every x in the fibre avoids all three components.
  have sep : ∀ (S : Submodule F2nb Ucoord), b ∉ S.map π →
      ∃ μ : D3nb, μ b = 1 ∧ ∀ x ∈ S, μ (π x) = 0 := by
    intro S hbS
    obtain ⟨μ, hμne, hker⟩ := Submodule.exists_le_ker_of_notMem hbS
    have hμ1 : μ b = 1 := F2nb_eq_one_of_ne_zero (μ b) hμne
    refine ⟨μ, hμ1, ?_⟩
    intro x hx
    have hmem : π x ∈ S.map π := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    have hk : π x ∈ μ.ker := hker hmem
    exact (LinearMap.mem_ker).mp hk
  -- Separating the `U_B` component.
  have hbUB : b ∉ UBc.map π := by
    intro hmem
    rcases Submodule.mem_map.mp hmem with ⟨x, hxUB, hπx⟩
    have hx0 : x.1 = 0 := (mem_UBc x).mp hxUB
    exact (hno x hπx).1 hx0
  obtain ⟨μA, hA1, hAKill⟩ := sep UBc hbUB
  -- Separating the `C_B` component.
  have hbCB : b ∉ CBc.map π := by
    intro hmem
    rcases Submodule.mem_map.mp hmem with ⟨x, hxCB, hπx⟩
    have hx0 : x.2.1 = 0 := (mem_CBc x).mp hxCB
    exact (hno x hπx).2.1 hx0
  obtain ⟨μB, hB1, hBKill⟩ := sep CBc hbCB
  -- `μA ≠ μB`, since otherwise it would vanish on all of `Ucoord`.
  have hAB : μA ≠ μB := by
    intro heq
    have hBKillA : ∀ x ∈ CBc, μA (π x) = 0 := by
      intro x hx
      rw [heq]
      exact hBKill x hx
    have hzero : μA = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, hx⟩ := hπ y
      rw [← hx, LinearMap.zero_apply]
      rcases x with ⟨A, B, D⟩
      have hx1 : (A, (0 : Mat25 F2nb), D) ∈ CBc := by
        change (0 : Mat25 F2nb) = 0
        rfl
      have hx2 : ((0 : Mat52 F2nb), B, (0 : Mat2 F2nb)) ∈ UBc := by
        change (0 : Mat52 F2nb) = 0
        rfl
      have hsplit : (A, B, D) = (A, 0, D) + (0, B, 0) := by
        ext <;> simp only [Prod.mk_add_mk, add_zero, zero_add]
      rw [hsplit, map_add, map_add]
      have hk1 : μA (π (A, 0, D)) = 0 := hBKillA _ hx1
      have hk2 : μA (π (0, B, 0)) = 0 := hAKill _ hx2
      rw [hk1, hk2, add_zero]
    rw [hzero, LinearMap.zero_apply] at hA1
    exact one_ne_zero hA1.symm
  -- Construct the four points of the dual affine plane.
  obtain ⟨μC, μD, hCb, hDb, hμsum, hclass⟩ :=
    dual_affine_plane_eq b hb μA μB hA1 hB1 hAB
  let qA : Ucoord →ₗ[F2nb] F2nb := μA.comp π
  let qB : Ucoord →ₗ[F2nb] F2nb := μB.comp π
  let qC : Ucoord →ₗ[F2nb] F2nb := μC.comp π
  let qD : Ucoord →ₗ[F2nb] F2nb := μD.comp π
  -- All four functionals are nonzero (because `π` is onto and `μ_i(b)=1`).
  obtain ⟨x0, hx0⟩ := hπ b
  have hqA0 : qA ≠ 0 := by
    intro h0
    have h := congrArg (fun f : Ucoord →ₗ[F2nb] F2nb => f x0) h0
    simp only [LinearMap.zero_apply] at h
    change μA (π x0) = 0 at h
    rw [hx0, hA1] at h
    exact one_ne_zero h
  have hqB0 : qB ≠ 0 := by
    intro h0
    have h := congrArg (fun f : Ucoord →ₗ[F2nb] F2nb => f x0) h0
    simp only [LinearMap.zero_apply] at h
    change μB (π x0) = 0 at h
    rw [hx0, hB1] at h
    exact one_ne_zero h
  have hqC0 : qC ≠ 0 := by
    intro h0
    have h := congrArg (fun f : Ucoord →ₗ[F2nb] F2nb => f x0) h0
    simp only [LinearMap.zero_apply] at h
    change μC (π x0) = 0 at h
    rw [hx0, hCb] at h
    exact one_ne_zero h
  have hqD0 : qD ≠ 0 := by
    intro h0
    have h := congrArg (fun f : Ucoord →ₗ[F2nb] F2nb => f x0) h0
    simp only [LinearMap.zero_apply] at h
    change μD (π x0) = 0 at h
    rw [hx0, hDb] at h
    exact one_ne_zero h
  -- Vanishing identities for the block components of `qA` and `qB`.
  have hABpart : Bpart qA = 0 := by
    apply LinearMap.ext
    intro B
    change qA (0, B, 0) = 0
    change μA (π (0, B, 0)) = 0
    have hx2 : ((0 : Mat52 F2nb), B, (0 : Mat2 F2nb)) ∈ UBc := by
      change (0 : Mat52 F2nb) = 0
      rfl
    exact hAKill _ hx2
  have hADpart : Dpart qA = 0 := by
    apply LinearMap.ext
    intro D
    change qA (0, 0, D) = 0
    change μA (π (0, 0, D)) = 0
    have hx2 : ((0 : Mat52 F2nb), (0 : Mat25 F2nb), D) ∈ UBc := by
      change (0 : Mat52 F2nb) = 0
      rfl
    exact hAKill _ hx2
  have hBApart : Apart qB = 0 := by
    apply LinearMap.ext
    intro A
    change qB (A, 0, 0) = 0
    change μB (π (A, 0, 0)) = 0
    have hx1 : (A, (0 : Mat25 F2nb), (0 : Mat2 F2nb)) ∈ CBc := by
      change (0 : Mat25 F2nb) = 0
      rfl
    exact hBKill _ hx1
  have hBDpart : Dpart qB = 0 := by
    apply LinearMap.ext
    intro D
    change qB (0, 0, D) = 0
    change μB (π (0, 0, D)) = 0
    have hx1 : ((0 : Mat52 F2nb), (0 : Mat25 F2nb), D) ∈ CBc := by
      change (0 : Mat25 F2nb) = 0
      rfl
    exact hBKill _ hx1
  -- The sum relation.
  have hsumq : qA + qB + qC + qD = 0 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    simp only [LinearMap.add_apply]
    change μA (π x) + μB (π x) + μC (π x) + μD (π x) = 0
    have h := congrArg (fun f : D3nb => f (π x)) hμsum
    simpa only [LinearMap.add_apply, LinearMap.zero_apply] using h
  -- Covering of all `S_{l,u}` by the four annihilators.
  have hcover : ∀ (l : V2nb) (u : V5nb), l ≠ 0 → u ≠ 0 →
      (u ∈ kerA qA ∧ l ∈ LBan qA ∧ l ∈ LDsp qA) ∨
      (u ∈ kerA qB ∧ l ∈ LBan qB ∧ l ∈ LDsp qB) ∨
      (u ∈ kerA qC ∧ l ∈ LBan qC ∧ l ∈ LDsp qC) ∨
      (u ∈ kerA qD ∧ l ∈ LBan qD ∧ l ∈ LDsp qD) := by
    intro l u hl hu
    have hbS : b ∉ (SLU l u).map π := by
      intro hmem
      rcases Submodule.mem_map.mp hmem with ⟨x, hxS, hπx⟩
      exact (hno x hπx).2.2 l u hl hu hxS
    obtain ⟨μ, hμb, hμkill⟩ := sep (SLU l u) hbS
    rcases hclass μ hμb with hμA | hμB | hμC | hμD
    · left
      have hvanish : ∀ x ∈ SLU l u, qA x = 0 := by
        intro x hx
        change μA (π x) = 0
        rw [← hμA]
        exact hμkill x hx
      exact (vanishes_SLU_iff qA l u).mp hvanish
    · right; left
      have hvanish : ∀ x ∈ SLU l u, qB x = 0 := by
        intro x hx
        change μB (π x) = 0
        rw [← hμB]
        exact hμkill x hx
      exact (vanishes_SLU_iff qB l u).mp hvanish
    · right; right; left
      have hvanish : ∀ x ∈ SLU l u, qC x = 0 := by
        intro x hx
        change μC (π x) = 0
        rw [← hμC]
        exact hμkill x hx
      exact (vanishes_SLU_iff qC l u).mp hvanish
    · right; right; right
      have hvanish : ∀ x ∈ SLU l u, qD x = 0 := by
        intro x hx
        change μD (π x) = 0
        rw [← hμD]
        exact hμkill x hx
      exact (vanishes_SLU_iff qD l u).mp hvanish
  exact no_four_functionals_cover qA qB qC qD hqA0 hqB0 hqC0 hqD0
    hABpart hADpart hBApart hBDpart hsumq hcover

end Monomial
end ZpdAffineRank
