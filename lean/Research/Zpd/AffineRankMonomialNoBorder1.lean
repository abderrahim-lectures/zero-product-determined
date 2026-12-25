import Research.Zpd.AffineRankMonomialBase

/-!
# Draft: no-border-hit hitting lemma over F2 (part 1: basics)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- The prime field of two elements, under a distinct local name. -/
abbrev F2nb : Type := ZMod 2

/-- `F₂^2`. -/
abbrev V2nb : Type := Fin 2 → F2nb

/-- `F₂^5`. -/
abbrev V5nb : Type := Fin 5 → F2nb

/-- Ambient coordinate space for the border space `U`: the `A`, `B`, `D` blocks. -/
abbrev Ucoord : Type := Mat52 F2nb × Mat25 F2nb × Mat2 F2nb

lemma F2nb_eq_zero_or_one (x : F2nb) : x = 0 ∨ x = 1 := by
  have hv : ZMod.val x < 2 := ZMod.val_lt x
  interval_cases h : ZMod.val x
  · left
    exact (ZMod.val_eq_zero x).mp h
  · right
    rw [← ZMod.natCast_zmod_val x, h]
    norm_num

lemma F2nb_eq_one_of_ne_zero (x : F2nb) (h : x ≠ 0) : x = 1 := by
  rcases F2nb_eq_zero_or_one x with h0 | h1
  · exact absurd h0 h
  · exact h1

lemma F2nb_add_self (x : F2nb) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- Rank-one outer product of vectors. -/
def outer {m n : ℕ} (u : Fin m → F2nb) (a : Fin n → F2nb) :
    Matrix (Fin m) (Fin n) F2nb :=
  fun i j => u i * a j

lemma outer_add_left {m n : ℕ} (u v : Fin m → F2nb) (a : Fin n → F2nb) :
    outer (u + v) a = outer u a + outer v a := by
  ext i j
  simp only [outer, Pi.add_apply, Matrix.add_apply, add_mul]

lemma outer_add_right {m n : ℕ} (u : Fin m → F2nb) (a b : Fin n → F2nb) :
    outer u (a + b) = outer u a + outer u b := by
  ext i j
  simp only [outer, Pi.add_apply, Matrix.add_apply, mul_add]

lemma outer_smul_left {m n : ℕ} (c : F2nb) (u : Fin m → F2nb) (a : Fin n → F2nb) :
    outer (c • u) a = c • outer u a := by
  ext i j
  simp only [outer, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma outer_smul_right {m n : ℕ} (c : F2nb) (u : Fin m → F2nb) (a : Fin n → F2nb) :
    outer u (c • a) = c • outer u a := by
  ext i j
  simp only [outer, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every matrix over `F₂` is the sum of its matrix units. -/
lemma mat_eq_sum_outer_unit {m n : ℕ} (A : Matrix (Fin m) (Fin n) F2nb) :
    A = ∑ i : Fin m, ∑ j : Fin n,
      A i j • outer (Pi.single i (1 : F2nb)) (Pi.single j (1 : F2nb)) := by
  ext i0 j0
  simp only [Matrix.sum_apply, Matrix.smul_apply, outer, Pi.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j0]
    · simp only [ite_true, mul_one]
    · intro j _ hjne
      have hne : ¬ (j0 = j) := Ne.symm hjne
      simp only [hne, ite_false, zero_mul, mul_zero, ite_true, mul_one]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · intro i _ hine
    have hne : ¬ (i0 = i) := Ne.symm hine
    apply Finset.sum_eq_zero
    intro j _
    simp only [hne, ite_false, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- The left root subspace of a functional on `m × n` matrices over `F₂`. -/
def leftKer {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) F2nb →ₗ[F2nb] F2nb) :
    Submodule F2nb (Fin m → F2nb) where
  carrier := {u | ∀ a : Fin n → F2nb, f (outer u a) = 0}
  add_mem' := by
    intro u v hu hv a
    rw [outer_add_left, map_add, hu a, hv a, add_zero]
  zero_mem' := by
    intro a
    have h : outer (0 : Fin m → F2nb) a = 0 := by
      ext i j
      simp only [outer, Pi.zero_apply, Matrix.zero_apply, zero_mul]
    rw [h, map_zero]
  smul_mem' := by
    intro c u hu a
    rw [outer_smul_left, map_smul, hu a, smul_zero]

lemma leftKer_eq_top_iff {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) F2nb →ₗ[F2nb] F2nb) :
    leftKer f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro A
    rw [LinearMap.zero_apply]
    have hAll : ∀ u : Fin m → F2nb, u ∈ leftKer f := by
      intro u; rw [h]; trivial
    rw [mat_eq_sum_outer_unit A]
    simp only [map_sum, map_smul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hz : f (outer (Pi.single i (1 : F2nb)) (Pi.single j (1 : F2nb))) = 0 :=
      hAll (Pi.single i (1 : F2nb)) (Pi.single j (1 : F2nb))
    rw [hz, smul_zero]
  · intro hf
    rw [Submodule.eq_top_iff']
    intro u a
    have : f (outer u a) = 0 := by rw [hf, LinearMap.zero_apply]
    exact this

lemma leftKer_ne_top_of_ne_zero {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) F2nb →ₗ[F2nb] F2nb) (hf : f ≠ 0) :
    leftKer f ≠ ⊤ := by
  intro h
  exact hf ((leftKer_eq_top_iff f).mp h)

/-- A vector outside a proper subspace of a vector space over `F₂`. -/
lemma exists_notMem_of_ne_top {V : Type*} [AddCommGroup V] [Module F2nb V]
    (U : Submodule F2nb V) (hU : U ≠ ⊤) : ∃ v, v ∉ U := by
  by_contra h
  apply hU
  rw [Submodule.eq_top_iff']
  intro v
  by_contra hv
  exact h ⟨v, hv⟩

/-- Two proper subspaces of a vector space over `F₂` do not cover the space. -/
lemma exists_notMem_two_of_ne_top {V : Type*} [AddCommGroup V] [Module F2nb V]
    (U1 U2 : Submodule F2nb V) (h1 : U1 ≠ ⊤) (h2 : U2 ≠ ⊤) :
    ∃ v, v ∉ U1 ∧ v ∉ U2 := by
  obtain ⟨a, ha⟩ := exists_notMem_of_ne_top U1 h1
  obtain ⟨b, hb⟩ := exists_notMem_of_ne_top U2 h2
  by_cases ha2 : a ∈ U2
  · by_cases hb1 : b ∈ U1
    · refine ⟨a + b, ?_, ?_⟩
      · intro hsum
        have : a = (a + b) - b := by abel
        exact ha (this ▸ U1.sub_mem hsum hb1)
      · intro hsum
        have : b = (a + b) - a := by abel
        exact hb (this ▸ U2.sub_mem hsum ha2)
    · exact ⟨b, hb1, hb⟩
  · exact ⟨a, ha, ha2⟩

/-- A proper subspace of `F₂²` contains at most one nonzero vector. -/
lemma v2_proper_mem_eq {W : Submodule F2nb V2nb} (hW : W ≠ ⊤)
    {l1 l2 : V2nb} (h1 : l1 ∈ W) (h2 : l2 ∈ W)
    (hn1 : l1 ≠ 0) (hn2 : l2 ≠ 0) : l1 = l2 := by
  by_contra hne
  have hli : LinearIndependent F2nb ![l1, l2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases F2nb_eq_zero_or_one s with rfl | rfl
    · rcases F2nb_eq_zero_or_one t with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [zero_smul, one_smul] at hst
        exfalso
        exact hn2 (by simpa only [zero_add] using hst)
    · rcases F2nb_eq_zero_or_one t with rfl | rfl
      · simp only [zero_smul, one_smul] at hst
        exfalso
        exact hn1 (by simpa only [add_zero] using hst)
      · simp only [one_smul] at hst
        have hl2eq : l2 = l1 := by
          have hchar : ∀ x : V2nb, x + x = 0 := by
            intro x; funext i; exact F2nb_add_self (x i)
          calc l2 = l2 + (l1 + l1) := by rw [hchar l1, add_zero]
            _ = (l1 + l2) + l1 := by abel
            _ = 0 + l1 := by rw [hst]
            _ = l1 := zero_add l1
        exfalso
        exact hne hl2eq.symm
  have hcard : Fintype.card (Fin 2) = Module.finrank F2nb V2nb := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have htop : Submodule.span F2nb (Set.range ![l1, l2]) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli hcard
  have hle : Submodule.span F2nb (Set.range ![l1, l2]) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
  have htop_le : (⊤ : Submodule F2nb V2nb) ≤ W := by rw [← htop]; exact hle
  apply hW
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact htop_le (Submodule.mem_top)

/-- A proper subspace of `F₂²` misses two distinct nonzero vectors. -/
lemma exists_two_nonzero_notMem_of_ne_top {W : Submodule F2nb V2nb} (hW : W ≠ ⊤) :
    ∃ l1 l2 : V2nb, l1 ≠ 0 ∧ l2 ≠ 0 ∧ l1 ≠ l2 ∧ l1 ∉ W ∧ l2 ∉ W := by
  obtain ⟨v, hv⟩ := exists_notMem_of_ne_top W hW
  have hv0 : v ≠ 0 := by
    intro h0; apply hv; rw [h0]; exact W.zero_mem
  by_cases hbot : W = ⊥
  · let e0 : V2nb := Pi.single 0 (1 : F2nb)
    let e1 : V2nb := Pi.single 1 (1 : F2nb)
    have he0_ne : e0 ≠ 0 := by
      intro h; have := congrFun h 0
      simp only [e0, Pi.single_eq_same, Pi.zero_apply] at this
      exact one_ne_zero this
    have he1_ne : e1 ≠ 0 := by
      intro h; have := congrFun h 1
      simp only [e1, Pi.single_eq_same, Pi.zero_apply] at this
      exact one_ne_zero this
    have hne01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have he0e1 : e0 ≠ e1 := by
      intro h; have := congrFun h 0
      simp only [e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne hne01] at this
      exact one_ne_zero this
    have hmem_bot : ∀ x : V2nb, x ≠ 0 → x ∉ W := by
      intro x hx hxW
      have : x = 0 := (Submodule.mem_bot F2nb).mp (hbot ▸ hxW)
      exact hx this
    exact ⟨e0, e1, he0_ne, he1_ne, he0e1, hmem_bot e0 he0_ne, hmem_bot e1 he1_ne⟩
  · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine ⟨v, v + w, hv0, ?_, ?_, hv, ?_⟩
    · intro hzero
      have hchar : ∀ x : V2nb, x + x = 0 := by
        intro x; funext i; exact F2nb_add_self (x i)
      have hvw : v = w := by
        calc v = v + (w + w) := by rw [hchar w, add_zero]
          _ = (v + w) + w := by abel
          _ = 0 + w := by rw [hzero]
          _ = w := zero_add w
      exact hv (hvw ▸ hwW)
    · intro heq
      have hwzero : w = 0 := by
        have h1 : v + w = v := heq.symm
        have h2 : (v + w) - v = v - v := by rw [h1]
        simpa only [add_sub_cancel_left, sub_self] using h2
      exact hw0 hwzero
    · intro hmem
      have hsub : (v + w) - w ∈ W := W.sub_mem hmem hwW
      have hvW : v = (v + w) - w := by abel
      exact hv (by rw [hvW]; exact hsub)

end Monomial
end ZpdAffineRank
