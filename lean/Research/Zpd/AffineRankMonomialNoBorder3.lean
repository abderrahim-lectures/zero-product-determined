import Research.Zpd.AffineRankMonomialNoBorder2

/-!
# Draft: no-border-hit hitting lemma over F2 (part 3: the dual affine plane)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- The dual of `F₂^3`. -/
abbrev D3nb : Type := Module.Dual F2nb (Fin 3 → F2nb)

lemma f2_add_self_vec {V : Type*} [AddCommGroup V] [Module F2nb V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : F2nb) • x + (1 : F2nb) • x := by rw [one_smul]
    _ = ((1 : F2nb) + (1 : F2nb)) • x := by rw [add_smul]
    _ = (0 : F2nb) • x := by rw [CharTwo.add_self_eq_zero (1 : F2nb)]
    _ = 0 := zero_smul F2nb x

lemma f2_add_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module F2nb V]
    {x y : V} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [f2_add_self_vec y, add_zero]
    _ = (x + y) + y := by abel
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

lemma f2_eq_add_of_add_eq {V : Type*} [AddCommGroup V] [Module F2nb V]
    {x y z : V} (h : x + y = z) : x = z + y := by
  calc x = x + (y + y) := by rw [f2_add_self_vec y, add_zero]
    _ = (x + y) + y := by abel
    _ = z + y := by rw [h]

lemma finrank_D3nb : Module.finrank F2nb D3nb = 3 := by
  let b := Pi.basisFun F2nb (Fin 3)
  let bd := b.dualBasis
  rw [Module.finrank_eq_card_basis bd]
  simp only [Fintype.card_fin]

lemma applyₗ_apply_eq (b : Fin 3 → F2nb) (μ : D3nb) :
    (LinearMap.applyₗ b : D3nb →ₗ[F2nb] F2nb) μ = μ b := rfl

lemma eval_applyₗ_surjective (b : Fin 3 → F2nb) (hb : b ≠ 0) :
    Function.Surjective (LinearMap.applyₗ b : D3nb →ₗ[F2nb] F2nb) := by
  intro y
  rcases F2nb_eq_zero_or_one y with rfl | rfl
  · refine ⟨0, ?_⟩
    rw [applyₗ_apply_eq]
    rfl
  · have hbnot : b ∉ (⊥ : Submodule F2nb (Fin 3 → F2nb)) := by
      rw [Submodule.mem_bot]
      exact hb
    obtain ⟨μ, hμ, _⟩ := Submodule.exists_le_ker_of_notMem hbnot
    have hμ1 : μ b = 1 := F2nb_eq_one_of_ne_zero (μ b) hμ
    refine ⟨μ, ?_⟩
    rw [applyₗ_apply_eq]
    exact hμ1

lemma finrank_top_f2 : Module.finrank F2nb (⊤ : Submodule F2nb F2nb) = 1 := by
  rw [LinearEquiv.finrank_eq (Submodule.topEquiv (R := F2nb) (M := F2nb))]
  exact Module.finrank_self F2nb

lemma finrank_eval_ker (b : Fin 3 → F2nb) (hb : b ≠ 0) :
    Module.finrank F2nb
      (LinearMap.ker (LinearMap.applyₗ b : D3nb →ₗ[F2nb] F2nb)) = 2 := by
  have hsurj := eval_applyₗ_surjective b hb
  have hrange : (LinearMap.applyₗ b : D3nb →ₗ[F2nb] F2nb).range = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.applyₗ b : D3nb →ₗ[F2nb] F2nb)
  rw [hrange, finrank_top_f2, finrank_D3nb] at hrn
  have h2 : (1 : ℕ) + 2 = 3 := by norm_num
  exact Nat.add_left_cancel (hrn.trans h2.symm)

lemma finrank_span_singleton_f2 (w : D3nb) (hw : w ≠ 0) :
    Module.finrank F2nb (Submodule.span F2nb {w}) = 1 := by
  exact finrank_span_singleton hw

/-- The four functionals vanishing on the direction and taking value one at `b`
are exactly `μA`, `μB`, `μA+h`, `μB+h` for a suitable `h`. -/
lemma dual_affine_plane_eq
    (b : Fin 3 → F2nb) (hb : b ≠ 0)
    (μA μB : D3nb) (hA : μA b = 1) (hB : μB b = 1) (hAB : μA ≠ μB) :
    ∃ μC μD : D3nb,
      μC b = 1 ∧ μD b = 1 ∧
      μA + μB + μC + μD = 0 ∧
      (∀ ν : D3nb, ν b = 1 → ν = μA ∨ ν = μB ∨ ν = μC ∨ ν = μD) := by
  let e : D3nb →ₗ[F2nb] F2nb := LinearMap.applyₗ b
  let W : Submodule F2nb D3nb := LinearMap.ker e
  have hWdim : Module.finrank F2nb W = 2 := finrank_eval_ker b hb
  let w : D3nb := μA + μB
  have hwW : w ∈ W := by
    rw [LinearMap.mem_ker]
    change (μA + μB) b = 0
    rw [LinearMap.add_apply, hA, hB, F2nb_add_self]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hAB
    exact f2_add_eq_of_add_eq_zero h0
  have hspan_dim : Module.finrank F2nb (Submodule.span F2nb {w}) = 1 :=
    finrank_span_singleton_f2 w hw0
  have hspan_le : Submodule.span F2nb {w} ≤ W := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hwW
  have hnot_le : ¬ W ≤ Submodule.span F2nb {w} := by
    intro hle
    have hmono := Submodule.finrank_mono hle
    rw [hWdim, hspan_dim] at hmono
    have hnot : ¬ (2 : ℕ) ≤ 1 := by norm_num
    exact hnot hmono
  obtain ⟨h, hhW, hhnot⟩ : ∃ h : D3nb, h ∈ W ∧ h ∉ Submodule.span F2nb {w} := by
    by_contra hno
    apply hnot_le
    intro x hxW
    by_contra hxn
    exact hno ⟨x, hxW, hxn⟩
  have hh_b : h b = 0 := by
    have hmem := (LinearMap.mem_ker).mp hhW
    rwa [applyₗ_apply_eq] at hmem
  have hli : LinearIndependent F2nb ![w, h] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases F2nb_eq_zero_or_one s with rfl | rfl
    · rcases F2nb_eq_zero_or_one t with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [zero_smul, one_smul] at hst
        exfalso
        have hh0 : h = 0 := by simpa only [zero_add] using hst
        apply hhnot
        rw [hh0]
        exact Submodule.zero_mem _
    · rcases F2nb_eq_zero_or_one t with rfl | rfl
      · simp only [zero_smul, one_smul] at hst
        exfalso
        exact hw0 (by simpa only [add_zero] using hst)
      · simp only [one_smul] at hst
        have hwh : w = h := f2_add_eq_of_add_eq_zero hst
        exfalso
        apply hhnot
        rw [← hwh]
        exact Submodule.subset_span (Set.mem_singleton w)
  have hfin_span : Module.finrank F2nb
      (Submodule.span F2nb (Set.range ![w, h])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrange_eq : Set.range (![w, h] : Fin 2 → D3nb) = {w, h} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hspan_leW : Submodule.span F2nb (Set.range ![w, h]) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hwW
    · exact hhW
  have hspan_eqW : Submodule.span F2nb (Set.range ![w, h]) = W := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_leW
    rw [hfin_span, hWdim]
  have hclass : ∀ ν : D3nb, ν ∈ W → ν = 0 ∨ ν = w ∨ ν = h ∨ ν = w + h := by
    intro ν hν
    have hνspan : ν ∈ Submodule.span F2nb (Set.range ![w, h]) := by
      rw [hspan_eqW]
      exact hν
    rw [hrange_eq] at hνspan
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hνspan
    rcases F2nb_eq_zero_or_one a with rfl | rfl
    · rcases F2nb_eq_zero_or_one b with rfl | rfl
      · left
        simpa only [zero_smul, add_zero] using hab.symm
      · right; right; left
        simpa only [zero_smul, one_smul, zero_add] using hab.symm
    · rcases F2nb_eq_zero_or_one b with rfl | rfl
      · right; left
        simpa only [zero_smul, one_smul, add_zero] using hab.symm
      · right; right; right
        simpa only [one_smul] using hab.symm
  have hCb : (μA + h) b = 1 := by
    rw [LinearMap.add_apply, hA, hh_b, add_zero]
  have hDb : (μB + h) b = 1 := by
    rw [LinearMap.add_apply, hB, hh_b, add_zero]
  refine ⟨μA + h, μB + h, hCb, hDb, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    simp only [LinearMap.add_apply]
    calc μA x + μB x + (μA x + h x) + (μB x + h x)
        = (μA x + μA x) + (μB x + μB x) + (h x + h x) := by abel
      _ = 0 + 0 + 0 := by
        rw [F2nb_add_self (μA x), F2nb_add_self (μB x), F2nb_add_self (h x)]
      _ = 0 := by simp only [add_zero]
  · intro ν hνb
    have hνW : ν + μA ∈ W := by
      rw [LinearMap.mem_ker]
      change (ν + μA) b = 0
      rw [LinearMap.add_apply, hνb, hA, F2nb_add_self]
    rcases hclass (ν + μA) hνW with h0 | hw | hh | hwh
    · left
      simpa only [zero_add] using f2_eq_add_of_add_eq h0
    · right; left
      have hν : ν = w + μA := f2_eq_add_of_add_eq hw
      rw [hν]
      calc w + μA = (μA + μB) + μA := rfl
        _ = μB := by
          calc (μA + μB) + μA = μB + (μA + μA) := by abel
            _ = μB := by rw [f2_add_self_vec μA, add_zero]
    · right; right; left
      have hν : ν = h + μA := f2_eq_add_of_add_eq hh
      rw [hν]
      abel
    · right; right; right
      have hν : ν = (w + h) + μA := f2_eq_add_of_add_eq hwh
      rw [hν]
      have hμ : w + μA = μB := by
        calc w + μA = (μA + μB) + μA := rfl
          _ = μB + (μA + μA) := by abel
          _ = μB := by rw [f2_add_self_vec μA, add_zero]
      calc (w + h) + μA = h + (w + μA) := by abel
        _ = h + μB := by rw [hμ]
        _ = μB + h := by abel

end Monomial
end ZpdAffineRank
