import Research.Zpd.AffineRankMonomialNoBorder3

/-!
# Draft: no-border-hit hitting lemma over F2 (part 4: combinatorial core)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

lemma Apart_add (q1 q2 : Ucoord →ₗ[F2nb] F2nb) :
    Apart (q1 + q2) = Apart q1 + Apart q2 := by
  apply LinearMap.ext
  intro A
  change q1 (A, 0, 0) + q2 (A, 0, 0) =
    q1 (A, 0, 0) + q2 (A, 0, 0)
  rfl

lemma Bpart_add (q1 q2 : Ucoord →ₗ[F2nb] F2nb) :
    Bpart (q1 + q2) = Bpart q1 + Bpart q2 := by
  apply LinearMap.ext
  intro B
  change q1 (0, B, 0) + q2 (0, B, 0) = q1 (0, B, 0) + q2 (0, B, 0)
  rfl

lemma Dpart_add (q1 q2 : Ucoord →ₗ[F2nb] F2nb) :
    Dpart (q1 + q2) = Dpart q1 + Dpart q2 := by
  apply LinearMap.ext
  intro D
  change q1 (0, 0, D) + q2 (0, 0, D) = q1 (0, 0, D) + q2 (0, 0, D)
  rfl

lemma Apart_congr {q1 q2 : Ucoord →ₗ[F2nb] F2nb}
    (h : Apart q1 = Apart q2) : kerA q1 = kerA q2 := by
  unfold kerA
  rw [h]

lemma Bpart_congr {q1 q2 : Ucoord →ₗ[F2nb] F2nb}
    (h : Bpart q1 = Bpart q2) : LBan q1 = LBan q2 := by
  unfold LBan
  rw [h]

lemma Dpart_congr {q1 q2 : Ucoord →ₗ[F2nb] F2nb}
    (h : Dpart q1 = Dpart q2) : LDsp q1 = LDsp q2 := by
  unfold LDsp
  rw [h]

lemma fourth_eq_of_sum_zero (qA qB qC qD : Ucoord →ₗ[F2nb] F2nb)
    (hsum : qA + qB + qC + qD = 0) : qD = qA + qB + qC := by
  apply LinearMap.ext
  intro x
  have hs := congrArg (fun f : Ucoord →ₗ[F2nb] F2nb => f x) hsum
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at hs
  exact (f2_add_eq_of_add_eq_zero hs).symm

/-- If all nonzero `u` lie in `kerA qA` or `kerA qX`, and `kerA qA` is proper,
then `kerA qX` is the whole space, hence `Apart qX = 0`. -/
lemma force_Apart_zero (qA qX : Ucoord →ₗ[F2nb] F2nb)
    (hAker : kerA qA ≠ ⊤)
    (hcover : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qX) :
    Apart qX = 0 := by
  by_contra hX
  have hXker : kerA qX ≠ ⊤ := by
    intro htop
    exact hX ((kerA_eq_top_iff qX).mp htop)
  obtain ⟨u, huA, huX⟩ := exists_notMem_two_of_ne_top (kerA qA) (kerA qX) hAker hXker
  have hu0 : u ≠ 0 := by
    intro h0
    apply huA
    rw [h0]
    exact (kerA qA).zero_mem
  rcases hcover u hu0 with hu | hu
  · exact huA hu
  · exact huX hu

lemma no_four_functionals_cover
    (qA qB qC qD : Ucoord →ₗ[F2nb] F2nb)
    (hA0 : qA ≠ 0) (hB0 : qB ≠ 0) (hC0 : qC ≠ 0) (hD0 : qD ≠ 0)
    (hAB : Bpart qA = 0) (hAD : Dpart qA = 0)
    (hBA : Apart qB = 0) (hBD : Dpart qB = 0)
    (hsum : qA + qB + qC + qD = 0)
    (hcover : ∀ (l : V2nb) (u : V5nb), l ≠ 0 → u ≠ 0 →
      (u ∈ kerA qA ∧ l ∈ LBan qA ∧ l ∈ LDsp qA) ∨
      (u ∈ kerA qB ∧ l ∈ LBan qB ∧ l ∈ LDsp qB) ∨
      (u ∈ kerA qC ∧ l ∈ LBan qC ∧ l ∈ LDsp qC) ∨
      (u ∈ kerA qD ∧ l ∈ LBan qD ∧ l ∈ LDsp qD)) :
    False := by
  have hAker : kerA qA ≠ ⊤ := by
    intro htop
    have hApart : Apart qA = 0 := (kerA_eq_top_iff qA).mp htop
    exact hA0 (q_eq_zero_of_parts_zero qA hApart hAB hAD)
  have hApartA_ne : Apart qA ≠ 0 := by
    intro h0
    exact hA0 (q_eq_zero_of_parts_zero qA h0 hAB hAD)
  have hBpartB_ne : Bpart qB ≠ 0 := by
    intro h0
    exact hB0 (q_eq_zero_of_parts_zero qB hBA h0 hBD)
  have hLBanB_ne : LBan qB ≠ ⊤ := by
    intro htop
    exact hBpartB_ne ((LBan_eq_top_iff qB).mp htop)
  have hLBanA_top : LBan qA = ⊤ := (LBan_eq_top_iff qA).mpr hAB
  -- sum relation for `qD`
  have hD_eq : qD = qA + qB + qC := fourth_eq_of_sum_zero qA qB qC qD hsum
  have hBpartD_formula : Bpart qD = Bpart qB + Bpart qC := by
    rw [hD_eq, Bpart_add, Bpart_add, hAB]
    simp only [zero_add]
  have hDpartD_formula : Dpart qD = Dpart qA + Dpart qB + Dpart qC := by
    rw [hD_eq, Dpart_add, Dpart_add]
  -- Step 1: all `D` components vanish.
  have hDpartC : Dpart qC = 0 := by
    by_contra hCne
    have hLD_ne : LDsp qC ≠ ⊤ := by
      intro htop
      exact hCne ((LDsp_eq_top_iff qC).mp htop)
    have hDpartD_eq : Dpart qD = Dpart qC := by
      rw [hDpartD_formula, hAD, hBD]
      simp only [zero_add, add_zero]
    obtain ⟨l, hlB, hlD⟩ :=
      exists_notMem_two_of_ne_top (LBan qB) (LDsp qC) hLBanB_ne hLD_ne
    have hl0 : l ≠ 0 := by
      intro h0
      apply hlB
      rw [h0]
      exact (LBan qB).zero_mem
    obtain ⟨u, huA⟩ := exists_notMem_of_ne_top (kerA qA) hAker
    have hu0 : u ≠ 0 := by
      intro h0
      apply huA
      rw [h0]
      exact (kerA qA).zero_mem
    rcases hcover l u hl0 hu0 with hA | hB | hC | hD
    · exact huA hA.1
    · exact hlB hB.2.1
    · exact hlD hC.2.2
    · have hLD_eq : LDsp qD = LDsp qC := Dpart_congr hDpartD_eq
      have hDmem : l ∈ LDsp qD := hD.2.2
      rw [hLD_eq] at hDmem
      exact hlD hDmem
  have hDpartD : Dpart qD = 0 := by
    rw [hDpartD_formula, hAD, hBD, hDpartC]
    simp only [zero_add, add_zero]
  have hLDC_top : LDsp qC = ⊤ := (LDsp_eq_top_iff qC).mpr hDpartC
  have hLDD_top : LDsp qD = ⊤ := (LDsp_eq_top_iff qD).mpr hDpartD
  -- Simplified coverage after `D` components vanish.
  have hcover2 : ∀ (l : V2nb) (u : V5nb), l ≠ 0 → u ≠ 0 →
      (u ∈ kerA qA ∧ l ∈ LBan qA) ∨
      (u ∈ kerA qB ∧ l ∈ LBan qB) ∨
      (u ∈ kerA qC ∧ l ∈ LBan qC) ∨
      (u ∈ kerA qD ∧ l ∈ LBan qD) := by
    intro l u hl hu
    rcases hcover l u hl hu with hA | hB | hC | hD
    · exact Or.inl ⟨hA.1, hA.2.1⟩
    · exact Or.inr (Or.inl ⟨hB.1, hB.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hC.1, hC.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hD.1, hD.2.1⟩))
  -- Two distinct nonzero `l` avoiding `LBan qB`.
  obtain ⟨l1, l2, hl1, hl2, hne, hl1B, hl2B⟩ :=
    exists_two_nonzero_notMem_of_ne_top hLBanB_ne
  -- Branch: `LBan qC = top`.
  by_cases hCtop : LBan qC = ⊤
  · have hBC0 : Bpart qC = 0 := (LBan_eq_top_iff qC).mp hCtop
    have hBpartD_eqB : Bpart qD = Bpart qB := by
      rw [hBpartD_formula, hBC0, add_zero]
    have hLBD_eqB : LBan qD = LBan qB := Bpart_congr hBpartD_eqB
    have hcov_l1 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qC := by
      intro u hu
      rcases hcover2 l1 u hl1 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl1B
      · exact Or.inr hC.1
      · have : l1 ∈ LBan qB := by
          rw [← hLBD_eqB]
          exact hD.2
        exact absurd this hl1B
    have hApartC : Apart qC = 0 := force_Apart_zero qA qC hAker hcov_l1
    exact hC0 (q_eq_zero_of_parts_zero qC hApartC hBC0 hDpartC)
  -- Branch: `LBan qD = top`.
  by_cases hDtop : LBan qD = ⊤
  · have hBD0 : Bpart qD = 0 := (LBan_eq_top_iff qD).mp hDtop
    have hBpartC_eqB : Bpart qC = Bpart qB := by
      have hz : Bpart qB + Bpart qC = 0 := by
        rw [← hBpartD_formula]
        exact hBD0
      exact (f2_add_eq_of_add_eq_zero hz).symm
    have hLBC_eqB : LBan qC = LBan qB := Bpart_congr hBpartC_eqB
    have hcov_l1 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qD := by
      intro u hu
      rcases hcover2 l1 u hl1 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl1B
      · have : l1 ∈ LBan qB := by
          rw [← hLBC_eqB]
          exact hC.2
        exact absurd this hl1B
      · exact Or.inr hD.1
    have hApartD : Apart qD = 0 := force_Apart_zero qA qD hAker hcov_l1
    exact hD0 (q_eq_zero_of_parts_zero qD hApartD hBD0 hDpartD)
  -- Now both `LBan qC` and `LBan qD` are proper.
  have hRcover : ∀ (l : V2nb), l ≠ 0 → l ∉ LBan qB →
      l ∈ LBan qC ∨ l ∈ LBan qD := by
    intro l hl0 hlBnot
    by_contra hnot
    have hnotC : l ∉ LBan qC := fun h => hnot (Or.inl h)
    have hnotD : l ∉ LBan qD := fun h => hnot (Or.inr h)
    obtain ⟨u, huA⟩ := exists_notMem_of_ne_top (kerA qA) hAker
    have hu0 : u ≠ 0 := by
      intro h0
      apply huA
      rw [h0]
      exact (kerA qA).zero_mem
    rcases hcover2 l u hl0 hu0 with hA | hB | hC | hD
    · exact huA hA.1
    · exact hlBnot hB.2
    · exact hnotC hC.2
    · exact hnotD hD.2
  have h1mem := hRcover l1 hl1 hl1B
  have h2mem := hRcover l2 hl2 hl2B
  have hApartC_or_D_contra : Apart qC = 0 → Apart qD = 0 → False := by
    intro hAC hAD'
    have hformula : Apart qD = Apart qA + Apart qB + Apart qC := by
      rw [hD_eq, Apart_add, Apart_add]
    rw [hBA, hAC, add_zero, add_zero] at hformula
    have : Apart qA = 0 := by
      rw [← hformula]
      exact hAD'
    exact hApartA_ne this
  -- Wait orientation in the previous line: `hformula : Apart qD = Apart qA`.
  -- We prove the contradiction directly.
  by_cases h1C : l1 ∈ LBan qC
  · have h2C : l2 ∉ LBan qC := by
      intro h2C
      exact hne (v2_proper_mem_eq hCtop h1C h2C hl1 hl2)
    have h2D : l2 ∈ LBan qD := by
      rcases h2mem with h | h
      · exact absurd h h2C
      · exact h
    have h1D : l1 ∉ LBan qD := by
      intro h1D
      exact hne (v2_proper_mem_eq hDtop h1D h2D hl1 hl2)
    have hcov_l1 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qC := by
      intro u hu
      rcases hcover2 l1 u hl1 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl1B
      · exact Or.inr hC.1
      · exact absurd hD.2 h1D
    have hcov_l2 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qD := by
      intro u hu
      rcases hcover2 l2 u hl2 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl2B
      · exact absurd hC.2 h2C
      · exact Or.inr hD.1
    have hAC : Apart qC = 0 := force_Apart_zero qA qC hAker hcov_l1
    have hAD' : Apart qD = 0 := force_Apart_zero qA qD hAker hcov_l2
    exact hApartC_or_D_contra hAC hAD'
  · have h1D : l1 ∈ LBan qD := by
      rcases h1mem with h | h
      · exact absurd h h1C
      · exact h
    have h2D : l2 ∉ LBan qD := by
      intro h2D
      exact hne (v2_proper_mem_eq hDtop h1D h2D hl1 hl2)
    have h2C : l2 ∈ LBan qC := by
      rcases h2mem with h | h
      · exact h
      · exact absurd h h2D
    have hcov_l1 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qD := by
      intro u hu
      rcases hcover2 l1 u hl1 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl1B
      · exact absurd hC.2 h1C
      · exact Or.inr hD.1
    have hcov_l2 : ∀ u : V5nb, u ≠ 0 → u ∈ kerA qA ∨ u ∈ kerA qC := by
      intro u hu
      rcases hcover2 l2 u hl2 hu with hA | hB | hC | hD
      · exact Or.inl hA.1
      · exact absurd hB.2 hl2B
      · exact Or.inr hC.1
      · exact absurd hD.2 h2D
    have hAD' : Apart qD = 0 := force_Apart_zero qA qD hAker hcov_l1
    have hAC : Apart qC = 0 := force_Apart_zero qA qC hAker hcov_l2
    exact hApartC_or_D_contra hAC hAD'

end Monomial
end ZpdAffineRank
