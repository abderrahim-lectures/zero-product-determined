import Research.Zpd.Dim7Nilpotent
import Research.Zpd.Dim7Gen

set_option maxHeartbeats 4000000


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Zpd.Dim7
open ZpdDim7Nil

namespace ZpdNilClassGen

variable {K : Type*} [Field K]

/-! ## Abstract finite-dimensional bilinear algebra helpers -/

/-- Products of two subspaces in an abstract bilinear algebra. -/
def absMulSub {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (U W : Submodule K Q) : Submodule K Q :=
  Submodule.map₂ m U W

lemma absMul_mem {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) {U W : Submodule K Q} {u w : Q}
    (hu : u ∈ U) (hw : w ∈ W) : m u w ∈ absMulSub m U W :=
  Submodule.apply_mem_map₂ m hu hw

lemma absMulSub_eq_span {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (U W : Submodule K Q) :
    absMulSub m U W = Submodule.span K
      (Set.image2 (fun x y => m x y) (U : Set Q) (W : Set Q)) :=
  Submodule.map₂_eq_span_image2 m U W

lemma absMulSub_assoc {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q)
    (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    (U W Z : Submodule K Q) :
    absMulSub m (absMulSub m U W) Z = absMulSub m U (absMulSub m W Z) := by
  apply le_antisymm
  · rw [absMulSub_eq_span, Submodule.span_le]
    rintro q ⟨q1, hq1, z, hz, rfl⟩
    rw [absMulSub_eq_span] at hq1
    refine Submodule.span_induction
      (p := fun q1 _ => m q1 z ∈ absMulSub m U (absMulSub m W Z))
      ?_ ?_ ?_ ?_ hq1
    · rintro _ ⟨u, hu, w, hw, rfl⟩
      rw [hm u w z]
      exact absMul_mem m hu (absMul_mem m hw hz)
    · rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c ha
  · rw [absMulSub_eq_span, Submodule.span_le]
    rintro q ⟨u, hu, q2, hq2, rfl⟩
    rw [absMulSub_eq_span] at hq2
    refine Submodule.span_induction
      (p := fun q2 _ => m u q2 ∈ absMulSub m (absMulSub m U W) Z)
      ?_ ?_ ?_ ?_ hq2
    · rintro _ ⟨w, hw, z, hz, rfl⟩
      rw [← hm u w z]
      exact absMul_mem m (absMul_mem m hu hw) hz
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha

lemma absMulSub_sup_left {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (U U' W : Submodule K Q) :
    absMulSub m (U ⊔ U') W = absMulSub m U W ⊔ absMulSub m U' W :=
  Submodule.map₂_sup_left m U U' W

lemma absMulSub_sup_right {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (U W W' : Submodule K Q) :
    absMulSub m U (W ⊔ W') = absMulSub m U W ⊔ absMulSub m U W' :=
  Submodule.map₂_sup_right m U W W'

lemma absMulSub_mono {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) {U U' W W' : Submodule K Q}
    (hU : U ≤ U') (hW : W ≤ W') : absMulSub m U W ≤ absMulSub m U' W' :=
  Submodule.map₂_le_map₂ hU hW

lemma absMulSub_le_iff {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) {U W Z : Submodule K Q} :
    absMulSub m U W ≤ Z ↔ ∀ u ∈ U, ∀ w ∈ W, m u w ∈ Z := by
  constructor
  · intro h u hu w hw
    exact h (absMul_mem m hu hw)
  · intro h z hz
    rw [absMulSub_eq_span] at hz
    refine Submodule.span_induction
      (p := fun z _ => z ∈ Z) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, w, hw, rfl⟩
      exact h u hu w hw
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha

/-- Powers of an abstract bilinear algebra (`absPow m 0 = Q`, `absPow m 1 = Q²`). -/
def absPow {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) : ℕ → Submodule K Q
  | 0 => ⊤
  | n + 1 => absMulSub m (absPow m n) ⊤

lemma absPow_two_le_one {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (hm : ∀ x y z : Q, m (m x y) z = m x (m y z)) :
    absPow m 2 ≤ absPow m 1 := by
  change absMulSub m (absMulSub m ⊤ ⊤) ⊤ ≤ absMulSub m ⊤ ⊤
  rw [absMulSub_assoc m hm ⊤ ⊤ ⊤]
  exact absMulSub_mono m le_rfl (le_top)

/-- If a bilinear multiplication on a space of dimension at most `2` is
associative and nilpotent, then its cube vanishes. -/
theorem absPow_two_eq_bot_of_finrank_le_two
    {Q : Type*} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q)
    (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    (hnil : ∃ N : ℕ, absPow m N = ⊥)
    (hdim : Module.finrank K Q ≤ 2) :
    absPow m 2 = ⊥ := by
  classical
  by_contra hne
  set S : Submodule K Q := absPow m 1 with hSdef
  set T : Submodule K Q := absPow m 2 with hTdef
  have hTS : T ≤ S := absPow_two_le_one m hm
  have hTne : T ≠ ⊥ := hne
  have hSne : S ≠ ⊥ := by
    intro h
    apply hTne
    exact le_antisymm (h ▸ hTS) bot_le
  have hSe : S = T := by
    by_cases hdimS : Module.finrank K S = 2
    · have hQge : 2 ≤ Module.finrank K Q := by
        have hle : Module.finrank K S ≤ Module.finrank K Q := by
          have h := Submodule.finrank_mono (le_top : S ≤ (⊤ : Submodule K Q))
          rwa [finrank_top] at h
        linarith
      have hQeq2 : Module.finrank K Q = 2 := Nat.le_antisymm hdim hQge
      have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (hdimS.trans hQeq2.symm)
      rw [hTdef]
      change S = absMulSub m (absPow m 1) ⊤
      rw [← hSdef, hStop]
      exact hStop.symm.trans hSdef
    · have hdimTpos : 0 < Module.finrank K T := by
        by_contra h0
        have hz : Module.finrank K T = 0 := Nat.le_zero.mp (Nat.le_of_not_lt h0)
        exact hTne (Submodule.finrank_eq_zero.mp hz)
      have hdimSle1 : Module.finrank K S ≤ 1 := by
        have hleS : Module.finrank K S ≤ Module.finrank K Q := by
          have h := Submodule.finrank_mono (le_top : S ≤ (⊤ : Submodule K Q))
          rwa [finrank_top] at h
        have hlt : Module.finrank K S < 2 := lt_of_le_of_ne (le_trans hleS hdim) hdimS
        exact Nat.lt_succ_iff.mp (by simpa using hlt)
      have hdimTleS : Module.finrank K T ≤ Module.finrank K S := Submodule.finrank_mono hTS
      have hdimTle1 : Module.finrank K T ≤ 1 := le_trans hdimTleS hdimSle1
      have hdimT1 : Module.finrank K T = 1 := Nat.le_antisymm hdimTle1 hdimTpos
      have hdimS1 : Module.finrank K S = 1 :=
        Nat.le_antisymm hdimSle1 (le_trans (le_of_eq hdimT1.symm) hdimTleS)
      have heqTS : T = S :=
        Submodule.eq_of_le_of_finrank_eq hTS (by rw [hdimT1, hdimS1])
      exact heqTS.symm
  have hstable : ∀ n : ℕ, 1 ≤ n → absPow m n = S := by
    intro n hn
    induction n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ n ih =>
        cases n with
        | zero => rfl
        | succ n =>
            have ih1 : absPow m (n + 1) = S := ih (Nat.succ_le_succ (Nat.zero_le n))
            change absMulSub m (absPow m (n + 1)) ⊤ = S
            rw [ih1]
            exact hSe.symm
  obtain ⟨N, hN⟩ := hnil
  have hN0 : N ≠ 0 := by
    intro h0
    subst h0
    have htopbot : (⊤ : Submodule K Q) = ⊥ := hN
    apply hSne
    exact le_antisymm (htopbot ▸ le_top) bot_le
  have hSbot : S = ⊥ := by
    rw [← hstable N (Nat.one_le_iff_ne_zero.mpr hN0)]
    exact hN
  exact hSne hSbot

lemma absMulSub_absPow {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q)
    (hm : ∀ x y z : Q, m (m x y) z = m x (m y z)) :
    ∀ a b : ℕ, absMulSub m (absPow m a) (absPow m b) = absPow m (a + b + 1)
  | a, 0 => by
      change absMulSub m (absPow m a) ⊤ = absPow m (a + 1)
      rfl
  | a, b + 1 => by
      change absMulSub m (absPow m a) (absMulSub m (absPow m b) ⊤) =
        absPow m (a + (b + 1) + 1)
      rw [← absMulSub_assoc m hm (absPow m a) (absPow m b) ⊤,
        absMulSub_absPow m hm a b]
      rfl

lemma absPow_desc {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (hm : ∀ x y z : Q, m (m x y) z = m x (m y z)) :
    ∀ k : ℕ, absPow m (k + 2) ≤ absPow m (k + 1)
  | 0 => absPow_two_le_one m hm
  | k + 1 => absMulSub_mono m (absPow_desc m hm k) (le_refl ⊤)

lemma absPow_stable_from {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) {k : ℕ}
    (heq : absPow m k = absPow m (k + 1)) :
    ∀ j : ℕ, absPow m (k + j) = absPow m k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      change absMulSub m (absPow m (k + j)) ⊤ = absPow m k
      rw [ih]
      exact heq.symm

lemma absPow_le_of_le {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    absPow m j ≤ absPow m i := by
  have hstep : ∀ n : ℕ, 1 ≤ n → absPow m (n + 1) ≤ absPow m n := by
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ k => exact absPow_desc m hm k
  induction hij with
  | refl => exact le_rfl
  | step hle ih =>
      exact le_trans (hstep _ (le_trans hi hle)) ih

lemma absPow_eq_bot_of_stable {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    (hnil : ∃ N : ℕ, absPow m N = ⊥)
    {k : ℕ} (hk : 1 ≤ k) (hne : absPow m k ≠ ⊥)
    (heq : absPow m k = absPow m (k + 1)) : False := by
  obtain ⟨N, hN⟩ := hnil
  rcases Nat.lt_or_ge N k with hNk | hkN
  · have hle : absPow m k ≤ absPow m N := by
      by_cases hN0 : N = 0
      · subst hN0
        exact le_top
      · have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)
        exact absPow_le_of_le m hm hN1 (le_of_lt hNk)
    rw [hN] at hle
    exact hne (le_antisymm hle bot_le)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkN
    subst hj
    have hstab := absPow_stable_from m heq j
    rw [hstab] at hN
    exact hne hN

lemma span_three_eq_sup {Q : Type*} [AddCommGroup Q] [Module K Q]
    (a b c : Q) :
    Submodule.span K ({a, b, c} : Set Q) =
      Submodule.span K ({a} : Set Q) ⊔ Submodule.span K ({b} : Set Q) ⊔
        Submodule.span K ({c} : Set Q) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span (by simp only [Set.mem_singleton_iff])))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (by simp only [Set.mem_singleton_iff])))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span (by simp only [Set.mem_singleton_iff]))
  · refine sup_le ?_ ?_
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact Submodule.subset_span (by
          rw [Set.mem_insert_iff]
          exact Or.inl rfl)
      · rw [Submodule.span_le]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact Submodule.subset_span (by
          rw [Set.mem_insert_iff]
          exact Or.inr (by rw [Set.mem_insert_iff]; exact Or.inl rfl))
    · rw [Submodule.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact Submodule.subset_span (by
        rw [Set.mem_insert_iff]
        exact Or.inr (by rw [Set.mem_insert_iff]; exact Or.inr rfl))

/-- A nilpotent associative algebra of dimension `3` whose square has dimension
`2` is generated by one element `x` as `span{x, x², x³}`. -/
theorem exists_generator_of_finrank_three_square_two
    {Q : Type*} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q)
    (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    (hnil : ∃ N : ℕ, absPow m N = ⊥)
    (hdim : Module.finrank K Q = 3)
    (hsq : Module.finrank K (absPow m 1) = 2) :
    ∃ x : Q, Submodule.span K ({x, m x x, m x (m x x)} : Set Q) = ⊤ := by
  classical
  set P1 : Submodule K Q := absPow m 1 with hP1def
  set P2 : Submodule K Q := absPow m 2 with hP2def
  set P3 : Submodule K Q := absPow m 3 with hP3def
  have hP1ne : P1 ≠ ⊥ := by
    intro h
    have hzero : Module.finrank K P1 = 0 := by rw [h, finrank_bot]
    linarith
  have hP1proper : P1 ≠ ⊤ := by
    intro h
    have h3 : Module.finrank K P1 = 3 := by rw [h, finrank_top, hdim]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : Q, x ∉ P1 := by
    by_contra h
    apply hP1proper
    rw [Submodule.eq_top_iff']
    intro y
    by_contra hy
    exact h ⟨y, hy⟩
  have hQtop : (⊤ : Submodule K Q) = Submodule.span K ({x} : Set Q) ⊔ P1 := by
    have hdis : P1 ⊓ Submodule.span K ({x} : Set Q) = ⊥ := by
      apply le_antisymm _ bot_le
      intro y hy
      rw [Submodule.mem_inf] at hy
      obtain ⟨hyP, hyx⟩ := hy
      rw [Submodule.mem_span_singleton] at hyx
      obtain ⟨a, rfl⟩ := hyx
      by_cases ha : a = 0
      · rw [ha, zero_smul]
        exact Submodule.zero_mem _
      · exfalso
        apply hx
        have hx' : x = a⁻¹ • (a • x) := by
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [hx']
        exact Submodule.smul_mem _ _ hyP
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq P1
      (Submodule.span K ({x} : Set Q))
    have hxnonzero : x ≠ 0 := by
      intro hx0
      apply hx
      rw [hx0]
      exact Submodule.zero_mem _
    have hx1 : Module.finrank K (Submodule.span K ({x} : Set Q)) = 1 :=
      finrank_span_singleton hxnonzero
    rw [hdis, finrank_bot, add_zero, hsq, hx1] at hsup
    have htopdim : Module.finrank K ↥(P1 ⊔ Submodule.span K ({x} : Set Q)) =
        Module.finrank K Q := by
      rw [hdim]
      rw [show (2 : ℕ) + 1 = 3 from rfl] at hsup
      exact hsup
    have htop : P1 ⊔ Submodule.span K ({x} : Set Q) = ⊤ :=
      Submodule.eq_top_of_finrank_eq htopdim
    rw [sup_comm] at htop
    exact htop.symm
  have hterm1 : absMulSub m (Submodule.span K ({x} : Set Q))
      (Submodule.span K ({x} : Set Q)) ≤ Submodule.span K ({m x x} : Set Q) := by
    rw [absMulSub_le_iff]
    intro u hu v hv
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    rw [Submodule.mem_span_singleton]
    refine ⟨a * b, ?_⟩
    have hcalc : m (a • x) (b • x) = (a * b) • m x x := by
      calc m (a • x) (b • x)
          = (a • m x) (b • x) := by rw [map_smul m a x]
        _ = a • (m x (b • x)) := by rw [LinearMap.smul_apply]
        _ = a • (b • m x x) := by rw [map_smul (m x) b x]
        _ = (a * b) • m x x := by rw [smul_smul]
    exact hcalc.symm
  have hterm2 : absMulSub m (Submodule.span K ({x} : Set Q)) P1 ≤ P2 := by
    have h := absMulSub_mono m (le_top : Submodule.span K ({x} : Set Q) ≤ ⊤) (le_refl P1)
    refine le_trans h ?_
    change absMulSub m (absPow m 0) (absPow m 1) ≤ absPow m 2
    have hpow := absMulSub_absPow m hm 0 1
    exact le_of_eq (by simpa only [Nat.zero_add] using hpow)
  have hterm3 : absMulSub m P1 (Submodule.span K ({x} : Set Q)) ≤ P2 := by
    have h := absMulSub_mono m (le_refl P1) (le_top : Submodule.span K ({x} : Set Q) ≤ ⊤)
    refine le_trans h ?_
    change absMulSub m (absPow m 1) (absPow m 0) ≤ absPow m 2
    have hpow := absMulSub_absPow m hm 1 0
    exact le_of_eq (by simpa only [Nat.add_zero] using hpow)
  have hterm4 : absMulSub m P1 P1 ≤ P2 := by
    change absMulSub m (absPow m 1) (absPow m 1) ≤ absPow m 2
    have hpow := absMulSub_absPow m hm 1 1
    rw [show (1 : ℕ) + 1 + 1 = 3 from rfl] at hpow
    rw [hpow]
    exact absPow_desc m hm 1
  have hP1_le_span_P2 : P1 ≤ Submodule.span K ({m x x} : Set Q) ⊔ P2 := by
    calc P1 = absPow m 1 := hP1def.symm
      _ = absMulSub m (absPow m 0) (absPow m 0) := by
              have hpow := absMulSub_absPow m hm 0 0
              simpa only [Nat.zero_add] using hpow.symm
      _ = absMulSub m (⊤ : Submodule K Q) (⊤ : Submodule K Q) := rfl
      _ = absMulSub m (Submodule.span K ({x} : Set Q) ⊔ P1)
            (Submodule.span K ({x} : Set Q) ⊔ P1) := by rw [hQtop]
      _ = (absMulSub m (Submodule.span K ({x} : Set Q))
              (Submodule.span K ({x} : Set Q)) ⊔
            absMulSub m (Submodule.span K ({x} : Set Q)) P1) ⊔
          (absMulSub m P1 (Submodule.span K ({x} : Set Q)) ⊔
            absMulSub m P1 P1) := by
              rw [absMulSub_sup_left, absMulSub_sup_right, absMulSub_sup_right]
      _ ≤ Submodule.span K ({m x x} : Set Q) ⊔ P2 := by
              refine sup_le ?_ ?_
              · refine sup_le ?_ ?_
                · exact le_trans hterm1 (le_sup_left)
                · exact le_trans hterm2 (le_sup_right)
              · refine sup_le ?_ ?_
                · exact le_trans hterm3 (le_sup_right)
                · exact le_trans hterm4 (le_sup_right)
  have hx2mem : m x x ∈ P1 := by
    change m x x ∈ absMulSub m (⊤ : Submodule K Q) (⊤ : Submodule K Q)
    exact absMul_mem m (Submodule.mem_top) (Submodule.mem_top)
  have hspanx2_le_P1 : Submodule.span K ({m x x} : Set Q) ≤ P1 := by
    rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hx2mem
  have hP1eq : P1 = Submodule.span K ({m x x} : Set Q) ⊔ P2 :=
    le_antisymm hP1_le_span_P2 (sup_le hspanx2_le_P1 (absPow_two_le_one m hm))
  have hP2ne : P2 ≠ ⊥ := by
    intro hP2bot
    have hle : P1 ≤ Submodule.span K ({m x x} : Set Q) := by
      refine le_trans hP1_le_span_P2 ?_
      rw [hP2bot, sup_bot_eq]
    have hfin : Module.finrank K P1 ≤
        Module.finrank K (Submodule.span K ({m x x} : Set Q)) :=
      Submodule.finrank_mono hle
    have hspanx2dim : Module.finrank K (Submodule.span K ({m x x} : Set Q)) ≤ 1 := by
      by_cases hx2zero : m x x = 0
      · have hsp : Submodule.span K ({m x x} : Set Q) = ⊥ :=
          Submodule.span_singleton_eq_bot.mpr hx2zero
        rw [hsp, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hx2zero]
    linarith
  have hP2dim_pos : 0 < Module.finrank K P2 := by
    by_contra h0
    have hzero : Module.finrank K P2 = 0 := Nat.le_zero.mp (Nat.le_of_not_lt h0)
    exact hP2ne (Submodule.finrank_eq_zero.mp hzero)
  have hP2le : P2 ≤ P1 := absPow_two_le_one m hm
  have hP2dim_le : Module.finrank K P2 ≤ 1 := by
    by_contra hnot
    have hge : 2 ≤ Module.finrank K P2 :=
      Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
    have hlefin : Module.finrank K P2 ≤ Module.finrank K P1 := Submodule.finrank_mono hP2le
    have hP2dim2 : Module.finrank K P2 = 2 :=
      Nat.le_antisymm (by simpa only [hsq] using hlefin) hge
    have heq21 : P2 = P1 :=
      Submodule.eq_of_le_of_finrank_eq hP2le (by rw [hP2dim2, hsq])
    have heq12 : absPow m 1 = absPow m 2 := by
      rw [← hP1def, ← hP2def]
      exact heq21.symm
    have hP1ne' : absPow m 1 ≠ ⊥ := by rwa [← hP1def]
    exact absPow_eq_bot_of_stable m hm hnil (k := 1) (Nat.le_refl 1) hP1ne' heq12
  have hP2dim1 : Module.finrank K P2 = 1 := Nat.le_antisymm hP2dim_le hP2dim_pos
  have hP3leP2 : P3 ≤ P2 := by
    change absPow m 3 ≤ absPow m 2
    exact absPow_desc m hm 1
  have hP3bot : P3 = ⊥ := by
    by_contra hP3ne
    have hP3pos : 0 < Module.finrank K P3 := by
      by_contra h0
      have hzero : Module.finrank K P3 = 0 := Nat.le_zero.mp (Nat.le_of_not_lt h0)
      exact hP3ne (Submodule.finrank_eq_zero.mp hzero)
    have hP3dimle : Module.finrank K P3 ≤ 1 :=
      le_trans (Submodule.finrank_mono hP3leP2) (le_of_eq hP2dim1)
    have hP3dim1 : Module.finrank K P3 = 1 := Nat.le_antisymm hP3dimle hP3pos
    have hP3eqP2 : P3 = P2 :=
      Submodule.eq_of_le_of_finrank_eq hP3leP2 (by rw [hP3dim1, hP2dim1])
    have heq23 : absPow m 2 = absPow m 3 := by
      rw [← hP2def, ← hP3def]
      exact hP3eqP2.symm
    have hP2ne' : absPow m 2 ≠ ⊥ := by rwa [← hP2def]
    exact absPow_eq_bot_of_stable m hm hnil (k := 2) (Nat.le_succ 1) hP2ne' heq23
  have hx3mem : m x (m x x) ∈ P2 := by
    have hmem : m x (m x x) ∈ absMulSub m (absPow m 0) (absPow m 1) :=
      absMul_mem m (Submodule.mem_top) hx2mem
    have hpow := absMulSub_absPow m hm 0 1
    have hEq : absPow m 2 = absMulSub m (absPow m 0) (absPow m 1) := by
      simpa only [Nat.zero_add] using hpow.symm
    have hmem2 : m x (m x x) ∈ absPow m 2 := by
      rwa [hEq]
    rw [hP2def]
    exact hmem2
  have hP2eqQspan : P2 = absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q)) := by
    calc P2 = absPow m 2 := hP2def.symm
      _ = absMulSub m (absPow m 0) (absPow m 1) :=
            (by simpa only [Nat.zero_add] using (absMulSub_absPow m hm 0 1).symm)
      _ = absMulSub m ⊤ P1 := by rw [hP1def]; rfl
      _ = absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q) ⊔ P2) := by rw [← hP1eq]
      _ = absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q)) ⊔ absMulSub m ⊤ P2 :=
            absMulSub_sup_right m ⊤ _ _
      _ = absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q)) ⊔ P3 := by
            have hP3eq : absMulSub m ⊤ P2 = P3 := by
              rw [hP2def, hP3def]
              have hpow0 : absMulSub m (absPow m 0) (absPow m 2) = absPow m 3 := by
                have hpow := absMulSub_absPow m hm 0 2
                simpa only [Nat.zero_add, show (2 : ℕ) + 1 = 3 from rfl] using hpow
              exact hpow0
            rw [hP3eq]
      _ = absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q)) := by
            rw [hP3bot, sup_bot_eq]
  have hP3abs : absMulSub m P1 P1 = P3 := by
    rw [hP1def, hP3def]
    have hpow := absMulSub_absPow m hm 1 1
    simpa only [show (1 : ℕ) + 1 + 1 = 3 from rfl] using hpow
  have hQmul_spanx2_le :
      absMulSub m ⊤ (Submodule.span K ({m x x} : Set Q)) ≤
        Submodule.span K ({m x (m x x)} : Set Q) := by
    rw [absMulSub_le_iff]
    intro u hu v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨b, rfl⟩ := hv
    have hu_top : u ∈ Submodule.span K ({x} : Set Q) ⊔ P1 := by
      rw [← hQtop]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at hu_top
    obtain ⟨a, ha, p, hp, hap⟩ := hu_top
    rw [Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [← hap]
    have hzero : m p (m x x) = 0 := by
      have hmem : m p (m x x) ∈ absMulSub m P1 P1 := absMul_mem m hp hx2mem
      rw [hP3abs, hP3bot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    have hc1 : m (c • x) (b • m x x) = (c * b) • m x (m x x) := by
      calc m (c • x) (b • m x x)
          = (c • m x) (b • m x x) := by rw [map_smul m c x]
        _ = c • (m x (b • m x x)) := by rw [LinearMap.smul_apply]
        _ = c • (b • m x (m x x)) := by rw [map_smul (m x) b (m x x)]
        _ = (c * b) • m x (m x x) := by rw [smul_smul]
    have hc2 : m p (b • m x x) = 0 := by
      have hmul : m p (b • m x x) = b • m p (m x x) := map_smul (m p) b (m x x)
      rw [hmul, hzero, smul_zero]
    have hcalc : m (c • x + p) (b • m x x) = (c * b) • m x (m x x) := by
      rw [map_add m (c • x) p, LinearMap.add_apply, hc1, hc2, add_zero]
    rw [hcalc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [Set.mem_singleton_iff]))
  have hP2_eq_spanx3 : P2 = Submodule.span K ({m x (m x x)} : Set Q) := by
    apply le_antisymm
    · rw [hP2eqQspan]
      exact hQmul_spanx2_le
    · rw [Submodule.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hx3mem
  refine ⟨x, ?_⟩
  calc Submodule.span K ({x, m x x, m x (m x x)} : Set Q)
      = (Submodule.span K ({x} : Set Q) ⊔ Submodule.span K ({m x x} : Set Q)) ⊔
          Submodule.span K ({m x (m x x)} : Set Q) := by
            rw [span_three_eq_sup]
    _ = Submodule.span K ({x} : Set Q) ⊔
          (Submodule.span K ({m x x} : Set Q) ⊔
            Submodule.span K ({m x (m x x)} : Set Q)) := by rw [sup_assoc]
    _ = Submodule.span K ({x} : Set Q) ⊔
          (Submodule.span K ({m x x} : Set Q) ⊔ P2) := by rw [← hP2_eq_spanx3]
    _ = Submodule.span K ({x} : Set Q) ⊔ P1 := by rw [← hP1eq]
    _ = (⊤ : Submodule K Q) := hQtop.symm

/-! ## Concrete `Alg7` operations -/

/-- Product of two subspaces of an `Alg7`. -/
def mulSub (A : Alg7Gen K) (U W : Submodule K (V7 K)) : Submodule K (V7 K) :=
  absMulSub A.mulBilin U W

lemma mul_mem_mulSub (A : Alg7Gen K) {U W : Submodule K (V7 K)} {u w : V7 K}
    (hu : u ∈ U) (hw : w ∈ W) : A.mul u w ∈ mulSub A U W :=
  absMul_mem A.mulBilin hu hw

lemma mulSub_eq_span (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    mulSub A U W = Submodule.span K
      (Set.image2 (fun u w => A.mul u w) (U : Set (V7 K)) (W : Set (V7 K))) :=
  absMulSub_eq_span A.mulBilin U W

lemma mulSub_sup_left (A : Alg7Gen K) (U U' W : Submodule K (V7 K)) :
    mulSub A (U ⊔ U') W = mulSub A U W ⊔ mulSub A U' W :=
  absMulSub_sup_left A.mulBilin U U' W

lemma mulSub_sup_right (A : Alg7Gen K) (U W W' : Submodule K (V7 K)) :
    mulSub A U (W ⊔ W') = mulSub A U W ⊔ mulSub A U W' :=
  absMulSub_sup_right A.mulBilin U W W'

lemma mulSub_mono (A : Alg7Gen K) {U U' W W' : Submodule K (V7 K)}
    (hU : U ≤ U') (hW : W ≤ W') : mulSub A U W ≤ mulSub A U' W' :=
  absMulSub_mono A.mulBilin hU hW

lemma mulSub_le_iff (A : Alg7Gen K) {U W Z : Submodule K (V7 K)} :
    mulSub A U W ≤ Z ↔ ∀ u ∈ U, ∀ w ∈ W, A.mul u w ∈ Z :=
  absMulSub_le_iff A.mulBilin

lemma mulSub_assoc (A : Alg7Gen K) (U W Z : Submodule K (V7 K)) :
    mulSub A (mulSub A U W) Z = mulSub A U (mulSub A W Z) :=
  absMulSub_assoc A.mulBilin (fun x y z => A.mul_assoc x y z) U W Z

lemma mulSub_top_eq_powStep (A : Alg7Gen K) (S : Submodule K (V7 K)) :
    mulSub A S ⊤ = Zpd.Dim7Gen.powStep A S := by
  unfold mulSub absMulSub Zpd.Dim7Gen.powStep
  rw [Submodule.map₂_eq_span_image2]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, y, _hy, rfl⟩
    exact ⟨x, hx, y, rfl⟩
  · rintro ⟨x, hx, y, rfl⟩
    exact ⟨x, hx, y, trivial, rfl⟩

lemma apow_succ_mulSub (A : Alg7Gen K) (n : ℕ) :
    Zpd.Dim7Gen.apow A (n + 1) = mulSub A (Zpd.Dim7Gen.apow A n) ⊤ := by
  rw [mulSub_top_eq_powStep]
  rfl

lemma mulSub_eq_bot_of_le_AnnL (A : Alg7Gen K) {U W : Submodule K (V7 K)}
    (h : U ≤ Zpd.Dim7Gen.AnnL A) : mulSub A U W = ⊥ := by
  apply le_antisymm _ bot_le
  rw [mulSub_le_iff]
  intro u hu w _hw
  rw [Submodule.mem_bot]
  exact (Zpd.Dim7Gen.mem_AnnL.mp (h hu)) w

lemma mulSub_top_right_eq_apow (A : Alg7Gen K) : ∀ n : ℕ,
    mulSub A ⊤ (Zpd.Dim7Gen.apow A n) = Zpd.Dim7Gen.apow A (n + 1)
  | 0 => by
      rw [Zpd.Dim7Gen.apow_zero, apow_succ_mulSub]
      rfl
  | n + 1 => by
      rw [apow_succ_mulSub A n, ← mulSub_assoc, mulSub_top_right_eq_apow A n]
      rw [← apow_succ_mulSub A (n + 1)]

/-! ## Quotient by the left annihilator -/

/-- Quotient of `A` by its left annihilator. -/
abbrev Q (A : Alg7Gen K) : Type _ := V7 K ⧸ Zpd.Dim7Gen.AnnL A

lemma mul_mem_AnnL_of_left (A : Alg7Gen K) {a l : V7 K} (hl : l ∈ Zpd.Dim7Gen.AnnL A) :
    A.mul a l ∈ Zpd.Dim7Gen.AnnL A := by
  rw [Zpd.Dim7Gen.mem_AnnL]
  intro b
  rw [A.mul_assoc, Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnL hl b, A.mul_zero_right]

/-- The bilinear map `A × A → A / Ann_l(A)` induced by multiplication. -/
noncomputable def qMulBilin (A : Alg7Gen K) :
    V7 K →ₗ[K] V7 K →ₗ[K] Q A :=
  LinearMap.mk₂ K
    (fun x y => (Zpd.Dim7Gen.AnnL A).mkQ (A.mul x y))
    (by intro x x' y; rw [A.mul_add_left, map_add])
    (by intro c x y; rw [A.mul_smul_left, map_smul])
    (by intro x y y'; rw [A.mul_add_right, map_add])
    (by intro c x y; rw [A.mul_smul_right, map_smul])

@[simp] lemma qMulBilin_apply (A : Alg7Gen K) (x y : V7 K) :
    qMulBilin A x y = Submodule.Quotient.mk (A.mul x y) := rfl

lemma qMulBilin_ker_left (A : Alg7Gen K) :
    Zpd.Dim7Gen.AnnL A ≤ (qMulBilin A).ker := by
  intro l hl
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  rw [qMulBilin_apply, Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnL hl y]
  rfl

lemma qMulBilin_ker_flip (A : Alg7Gen K) :
    Zpd.Dim7Gen.AnnL A ≤ (qMulBilin A).flip.ker := by
  intro l hl
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  rw [LinearMap.flip_apply, qMulBilin_apply]
  have hmem : A.mul x l ∈ Zpd.Dim7Gen.AnnL A := mul_mem_AnnL_of_left A hl
  exact (Submodule.Quotient.mk_eq_zero (Zpd.Dim7Gen.AnnL A)).mpr hmem

/-- Multiplication on the quotient `A / Ann_l(A)`. -/
noncomputable def qMul (A : Alg7Gen K) :
    Q A →ₗ[K] Q A →ₗ[K] Q A :=
  (qMulBilin A).liftQ₂ (Zpd.Dim7Gen.AnnL A) (Zpd.Dim7Gen.AnnL A) (qMulBilin_ker_left A) (qMulBilin_ker_flip A)

@[simp] lemma qMul_mk (A : Alg7Gen K) (x y : V7 K) :
    qMul A (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (A.mul x y) := by
  change (qMulBilin A).liftQ₂ (Zpd.Dim7Gen.AnnL A) (Zpd.Dim7Gen.AnnL A) _ _ (Submodule.Quotient.mk x)
    (Submodule.Quotient.mk y) = _
  exact LinearMap.liftQ₂_mk _ _ x y

lemma qMul_assoc (A : Alg7Gen K) (x y z : Q A) :
    qMul A (qMul A x y) z = qMul A x (qMul A y z) := by
  refine Submodule.Quotient.induction_on (Zpd.Dim7Gen.AnnL A) x ?_
  intro a
  refine Submodule.Quotient.induction_on (Zpd.Dim7Gen.AnnL A) y ?_
  intro b
  refine Submodule.Quotient.induction_on (Zpd.Dim7Gen.AnnL A) z ?_
  intro c
  rw [qMul_mk, qMul_mk, qMul_mk, qMul_mk, A.mul_assoc]

lemma finrank_quotient_AnnL (A : Alg7Gen K) :
    Module.finrank K (Q A) + Module.finrank K (Zpd.Dim7Gen.AnnL A) = 7 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Zpd.Dim7Gen.AnnL A).mkQ
  have hsurj : Function.Surjective (Zpd.Dim7Gen.AnnL A).mkQ :=
    Submodule.Quotient.mk_surjective (Zpd.Dim7Gen.AnnL A)
  have hrange : LinearMap.range (Zpd.Dim7Gen.AnnL A).mkQ = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker (Zpd.Dim7Gen.AnnL A).mkQ = Zpd.Dim7Gen.AnnL A := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [hrange, finrank_top, Zpd.Dim7Gen.finrank_V7, hker] at hrn
  exact hrn

lemma quotient_top_map (A : Alg7Gen K) :
    ((⊤ : Submodule K (V7 K)) : Submodule K (V7 K)).map (Zpd.Dim7Gen.AnnL A).mkQ = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective (Zpd.Dim7Gen.AnnL A))]

lemma qMulSub_map_le (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    absMulSub (qMul A) (U.map (Zpd.Dim7Gen.AnnL A).mkQ) (W.map (Zpd.Dim7Gen.AnnL A).mkQ) ≤
      (mulSub A U W).map (Zpd.Dim7Gen.AnnL A).mkQ := by
  rw [absMulSub_eq_span, Submodule.span_le]
  rintro q ⟨x, hx, y, hy, rfl⟩
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
  change qMul A (Submodule.Quotient.mk u) (Submodule.Quotient.mk w) ∈
    ((mulSub A U W).map (Zpd.Dim7Gen.AnnL A).mkQ : Submodule K (Q A))
  rw [qMul_mk]
  exact Submodule.mem_map.mpr ⟨A.mul u w, mul_mem_mulSub A hu hw, rfl⟩

lemma qPow_le_map_apow (A : Alg7Gen K) : ∀ n : ℕ,
    absPow (qMul A) n ≤ (Zpd.Dim7Gen.apow A n).map (Zpd.Dim7Gen.AnnL A).mkQ
  | 0 => by
      change (⊤ : Submodule K (Q A)) ≤ _
      rw [Zpd.Dim7Gen.apow_zero, quotient_top_map]
  | n + 1 => by
      change absMulSub (qMul A) (absPow (qMul A) n) ⊤ ≤ (Zpd.Dim7Gen.apow A (n + 1)).map (Zpd.Dim7Gen.AnnL A).mkQ
      have h1 : absMulSub (qMul A) (absPow (qMul A) n) ⊤ ≤
          absMulSub (qMul A) ((Zpd.Dim7Gen.apow A n).map (Zpd.Dim7Gen.AnnL A).mkQ)
            (((⊤ : Submodule K (V7 K))).map (Zpd.Dim7Gen.AnnL A).mkQ) := by
        refine absMulSub_mono (qMul A) (qPow_le_map_apow A n) ?_
        rw [quotient_top_map]
      refine le_trans h1 ?_
      refine le_trans (qMulSub_map_le A (Zpd.Dim7Gen.apow A n) ⊤) ?_
      rw [apow_succ_mulSub]

lemma qPow_eq_bot_of_nilpotent (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A) :
    ∃ N : ℕ, absPow (qMul A) N = ⊥ := by
  rcases hnil with ⟨N, hN⟩
  refine ⟨N, le_antisymm ?_ bot_le⟩
  refine le_trans (qPow_le_map_apow A N) ?_
  rw [hN, Submodule.map_bot]

lemma triple_mul_mem_AnnL (A : Alg7Gen K)
    (hcube : absPow (qMul A) 2 = ⊥) (x y z : V7 K) :
    A.mul (A.mul x y) z ∈ Zpd.Dim7Gen.AnnL A := by
  have hmem : qMul A (qMul A (Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) x)
      (Submodule.Quotient.mk y)) (Submodule.Quotient.mk z) ∈ absPow (qMul A) 2 := by
    change _ ∈ absMulSub (qMul A) (absMulSub (qMul A) ⊤ ⊤) ⊤
    exact absMul_mem (qMul A)
      (absMul_mem (qMul A) (Submodule.mem_top) (Submodule.mem_top))
      (Submodule.mem_top)
  rw [hcube] at hmem
  have hzero : qMul A (qMul A (Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) x)
      (Submodule.Quotient.mk y)) (Submodule.Quotient.mk z) = 0 :=
    (Submodule.mem_bot K).mp hmem
  simpa only [qMul_mk, Submodule.Quotient.mk_eq_zero] using hzero

/-- The restricted multiplication map `U ⊗ W → A`, `u ⊗ w ↦ u * w`. -/
noncomputable def mulRestrict (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    TensorProduct K U W →ₗ[K] V7 K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun u w => A.mul (u : V7 K) (w : V7 K))
    (fun u u' w => A.mul_add_left (u : V7 K) (u' : V7 K) (w : V7 K))
    (fun c u w => A.mul_smul_left c (u : V7 K) (w : V7 K))
    (fun u w w' => A.mul_add_right (u : V7 K) (w : V7 K) (w' : V7 K))
    (fun c u w => A.mul_smul_right c (u : V7 K) (w : V7 K)))

lemma range_mulRestrict (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    LinearMap.range (mulRestrict A U W) = mulSub A U W := by
  apply le_antisymm
  · rintro z ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact mul_mem_mulSub A x.2 y.2
    | add t s ht hs => rw [map_add]; exact Submodule.add_mem _ ht hs
  · rw [mulSub_eq_span, Submodule.span_le]
    rintro z ⟨u, hu, w, hw, rfl⟩
    refine ⟨⟨u, hu⟩ ⊗ₜ[K] ⟨w, hw⟩, ?_⟩
    rfl

lemma finrank_mulSub_le (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    Module.finrank K (mulSub A U W) ≤
      Module.finrank K U * Module.finrank K W := by
  rw [← range_mulRestrict A U W]
  have hle : Module.finrank K (LinearMap.range (mulRestrict A U W)) ≤
      Module.finrank K (TensorProduct K U W) := LinearMap.finrank_range_le _
  rw [Module.finrank_tensorProduct] at hle
  exact hle

/-- Lemma `lem:nilpotent-annihilator`: in a nilpotent seven-dimensional
algebra with `dim A² = 5`, the left annihilator has dimension at most `4`. -/
theorem finrank_AnnL_le_four (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5) :
    Module.finrank K (Zpd.Dim7Gen.AnnL A) ≤ 4 := by
  by_contra hnot
  have hL : 5 ≤ Module.finrank K (Zpd.Dim7Gen.AnnL A) := by
    have hlt : 4 < Module.finrank K (Zpd.Dim7Gen.AnnL A) := Nat.lt_of_not_le hnot
    exact Nat.succ_le_of_lt hlt
  have hQdim : Module.finrank K (Q A) ≤ 2 := by
    have hsum := finrank_quotient_AnnL A
    linarith
  have hcube : absPow (qMul A) 2 = ⊥ :=
    absPow_two_eq_bot_of_finrank_le_two (qMul A) (qMul_assoc A)
      (qPow_eq_bot_of_nilpotent A hnil) hQdim
  have htriple : ∀ x y z : V7 K, A.mul (A.mul x y) z ∈ Zpd.Dim7Gen.AnnL A :=
    triple_mul_mem_AnnL A hcube
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl (Zpd.Dim7Gen.AnnL A)
  obtain ⟨V, hAV⟩ := Submodule.exists_isCompl (Zpd.Dim7Gen.A2 A)
  have hLWsup : Zpd.Dim7Gen.AnnL A ⊔ W = ⊤ := hLW.sup_eq_top
  have hAVsup : Zpd.Dim7Gen.A2 A ⊔ V = ⊤ := hAV.sup_eq_top
  have hWdim : Module.finrank K W ≤ 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLW
    rw [Zpd.Dim7Gen.finrank_V7] at hsum
    linarith
  have hVdim : Module.finrank K V = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hAV
    rw [hA2dim, Zpd.Dim7Gen.finrank_V7] at hsum
    linarith
  have hA2eq : Zpd.Dim7Gen.A2 A = mulSub A W ⊤ := by
    calc Zpd.Dim7Gen.A2 A = Zpd.Dim7Gen.powStep A ⊤ := Zpd.Dim7Gen.A2_eq A
      _ = mulSub A ⊤ ⊤ := (mulSub_top_eq_powStep A ⊤).symm
      _ = mulSub A (Zpd.Dim7Gen.AnnL A ⊔ W) ⊤ := by rw [hLWsup]
      _ = mulSub A (Zpd.Dim7Gen.AnnL A) ⊤ ⊔ mulSub A W ⊤ := mulSub_sup_left A _ _ _
      _ = ⊥ ⊔ mulSub A W ⊤ := by rw [mulSub_eq_bot_of_le_AnnL A le_rfl]
      _ = mulSub A W ⊤ := bot_sup_eq _
  -- `W * A² ≤ W * V`, using the cube identity in the quotient.
  have hWA2 : mulSub A W (Zpd.Dim7Gen.A2 A) ≤ mulSub A W V := by
    rw [hA2eq, mulSub_le_iff]
    intro w hw s hs
    rw [mulSub_eq_span] at hs
    refine Submodule.span_induction
      (p := fun s _ => A.mul w s ∈ mulSub A W V) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨w2, hw2, a, _ha, rfl⟩
      rw [← A.mul_assoc]
      have hamem : a ∈ Zpd.Dim7Gen.A2 A ⊔ V := by
        rw [hAVsup]
        exact Submodule.mem_top
      rw [Submodule.mem_sup] at hamem
      obtain ⟨b, hb, v, hv, hbv⟩ := hamem
      rw [← hbv, A.mul_add_right]
      apply Submodule.add_mem
      · -- `(w * w2) * b` vanishes modulo `Ann_l`
        have hbmem : b ∈ mulSub A W ⊤ := by
          rw [hA2eq] at hb
          exact hb
        rw [mulSub_eq_span] at hbmem
        refine Submodule.span_induction
          (p := fun b _ => A.mul (A.mul w w2) b ∈ mulSub A W V) ?_ ?_ ?_ ?_ hbmem
        · rintro _ ⟨w3, hw3, a3, _ha3, rfl⟩
          rw [← A.mul_assoc]
          have h3 : A.mul (A.mul w w2) w3 ∈ Zpd.Dim7Gen.AnnL A := htriple w w2 w3
          rw [Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnL h3 a3]
          exact Submodule.zero_mem _
        · rw [A.mul_zero_right]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          rw [A.mul_add_right]
          exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          rw [A.mul_smul_right]
          exact Submodule.smul_mem _ c hx
      · -- `(w * w2) * v ∈ W * V`
        have hmem : A.mul w w2 ∈ Zpd.Dim7Gen.AnnL A ⊔ W := by
          rw [hLWsup]
          exact Submodule.mem_top
        rw [Submodule.mem_sup] at hmem
        obtain ⟨l, hl, w0, hw0, hlw0⟩ := hmem
        rw [← hlw0, A.mul_add_left, Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnL hl v, zero_add]
        exact mul_mem_mulSub A hw0 hv
    · rw [A.mul_zero_right]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [A.mul_add_right]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [A.mul_smul_right]
      exact Submodule.smul_mem _ c hx
  -- `A² = W * (V + A²) = W*V + W*A² = W*V`.
  have hA2_le_WV : Zpd.Dim7Gen.A2 A ≤ mulSub A W V := by
    rw [hA2eq]
    have htop : (⊤ : Submodule K (V7 K)) = V ⊔ Zpd.Dim7Gen.A2 A := by
      rw [sup_comm, hAVsup]
    conv_lhs => rw [htop]
    rw [mulSub_sup_right]
    exact sup_le le_rfl hWA2
  have hdimle : Module.finrank K (Zpd.Dim7Gen.A2 A) ≤ 4 := by
    have h1 : Module.finrank K (Zpd.Dim7Gen.A2 A) ≤ Module.finrank K (mulSub A W V) :=
      Submodule.finrank_mono hA2_le_WV
    have h2 : Module.finrank K (mulSub A W V) ≤
        Module.finrank K W * Module.finrank K V := finrank_mulSub_le A W V
    rw [hVdim] at h2
    have h3 : Module.finrank K W * 2 ≤ 2 * 2 := Nat.mul_le_mul_right 2 hWdim
    have h4 : (2 : ℕ) * 2 = 4 := rfl
    linarith
  linarith

/-! ## The opposite algebra and the right-annihilator bound -/

/-- The opposite algebra of an `Alg7` model. -/
def opp (A : Alg7Gen K) : Alg7Gen K where
  n := fun i j l => A.n j i l
  assoc_n := by
    intro i j k l
    exact (A.assoc_n k j i l).symm

lemma opp_mul (A : Alg7Gen K) (x y : V7 K) :
    (opp A).mul x y = A.mul y x := by
  ext l
  simp only [Alg7Gen.mul_apply, Alg7Gen.c, opp]
  rw [Finset.sum_comm (f := fun i j => x i * y j * (A.n j i l : K))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mulSub_opp (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    mulSub (opp A) U W = mulSub A W U := by
  apply le_antisymm
  · rw [mulSub_le_iff]
    intro u hu w hw
    rw [opp_mul]
    exact mul_mem_mulSub A hw hu
  · rw [mulSub_le_iff]
    intro w hw u hu
    rw [← opp_mul]
    exact mul_mem_mulSub (opp A) hu hw

lemma apow_opp (A : Alg7Gen K) : ∀ n : ℕ, Zpd.Dim7Gen.apow (opp A) n = Zpd.Dim7Gen.apow A n
  | 0 => rfl
  | n + 1 => by
      rw [apow_succ_mulSub, apow_opp A n, mulSub_opp]
      rw [← mulSub_top_right_eq_apow A n]

lemma AnnL_opp (A : Alg7Gen K) : Zpd.Dim7Gen.AnnL (opp A) = Zpd.Dim7Gen.AnnR A := by
  ext x
  simp only [Zpd.Dim7Gen.mem_AnnL, Zpd.Dim7Gen.mem_AnnR, opp_mul]

lemma isNilpotentAlg_opp_iff (A : Alg7Gen K) :
    Zpd.Dim7Gen.IsNilpotentAlg (opp A) ↔ Zpd.Dim7Gen.IsNilpotentAlg A := by
  unfold Zpd.Dim7Gen.IsNilpotentAlg
  simp only [apow_opp]

theorem finrank_AnnR_le_four (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5) :
    Module.finrank K (Zpd.Dim7Gen.AnnR A) ≤ 4 := by
  have hnil' : Zpd.Dim7Gen.IsNilpotentAlg (opp A) := (isNilpotentAlg_opp_iff A).mpr hnil
  have hA2' : Module.finrank K (Zpd.Dim7Gen.A2 (opp A)) = 5 := by
    unfold Zpd.Dim7Gen.A2
    rw [apow_opp A 1]
    exact hA2dim
  have h := finrank_AnnL_le_four (opp A) hnil' hA2'
  rw [AnnL_opp] at h
  exact h


/-! ## Quotient powers and the square of the three-dimensional quotient -/

lemma mem_span_three_iff {Q : Type*} [AddCommGroup Q] [Module K Q]
    {p q r z : Q} :
    z ∈ Submodule.span K ({p, q, r} : Set Q) ↔
      ∃ a b c : K, a • p + b • q + c • r = z := by
  rw [span_three_eq_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    rw [Submodule.mem_sup] at hu
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    rw [Submodule.mem_span_singleton] at ha hb hw
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨c', rfl⟩ := hw
    refine ⟨a', b', c', ?_⟩
    abel
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a • p + b • q, ?_, c • r, ?_, ?_⟩
    · have hp : p ∈ Submodule.span K ({p} : Set Q) :=
        Submodule.subset_span (Set.mem_singleton p)
      have hq : q ∈ Submodule.span K ({q} : Set Q) :=
        Submodule.subset_span (Set.mem_singleton q)
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.mem_sup_left hp))
        (Submodule.smul_mem _ b (Submodule.mem_sup_right hq))
    · have hr : r ∈ Submodule.span K ({r} : Set Q) :=
        Submodule.subset_span (Set.mem_singleton r)
      exact Submodule.smul_mem _ c hr
    · abel

/-- Left multiplication by a fixed element of an `Alg7`. -/
noncomputable def leftMul (A : Alg7Gen K) (a : V7 K) : V7 K →ₗ[K] V7 K where
  toFun y := A.mul a y
  map_add' y z := A.mul_add_right a y z
  map_smul' c y := A.mul_smul_right c a y

lemma leftMul_apply (A : Alg7Gen K) (a y : V7 K) :
    leftMul A a y = A.mul a y := rfl

lemma mul_eq_of_sub_mem_AnnL (A : Alg7Gen K) {x x' : V7 K}
    (h : x - x' ∈ Zpd.Dim7Gen.AnnL A) (y : V7 K) :
    A.mul x y = A.mul x' y := by
  have hzero : A.mul (x - x') y = 0 := (Zpd.Dim7Gen.mem_AnnL.mp h) y
  have hx : x = x' + (x - x') := by abel
  rw [hx, A.mul_add_left, hzero, add_zero]

lemma map_mulSub_le_qMulSub (A : Alg7Gen K) (U W : Submodule K (V7 K)) :
    (mulSub A U W).map (Zpd.Dim7Gen.AnnL A).mkQ ≤
      absMulSub (qMul A) (U.map (Zpd.Dim7Gen.AnnL A).mkQ) (W.map (Zpd.Dim7Gen.AnnL A).mkQ) := by
  intro z hz
  obtain ⟨z0, hz0, rfl⟩ := Submodule.mem_map.mp hz
  rw [mulSub_eq_span] at hz0
  refine Submodule.span_induction
    (p := fun z0 _ => (Zpd.Dim7Gen.AnnL A).mkQ z0 ∈
      absMulSub (qMul A) (U.map (Zpd.Dim7Gen.AnnL A).mkQ) (W.map (Zpd.Dim7Gen.AnnL A).mkQ))
    ?_ ?_ ?_ ?_ hz0
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    change Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) (A.mul u w) ∈
      absMulSub (qMul A) (U.map (Zpd.Dim7Gen.AnnL A).mkQ) (W.map (Zpd.Dim7Gen.AnnL A).mkQ)
    rw [show Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) (A.mul u w) =
        qMul A (Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) u)
          (Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) w) from (qMul_mk A u w).symm]
    exact absMul_mem (qMul A)
      (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

lemma absPow_qMul_eq_map_apow (A : Alg7Gen K) : ∀ n : ℕ,
    absPow (qMul A) n = (Zpd.Dim7Gen.apow A n).map (Zpd.Dim7Gen.AnnL A).mkQ
  | 0 => by
      change (⊤ : Submodule K (Q A)) = (⊤ : Submodule K (V7 K)).map (Zpd.Dim7Gen.AnnL A).mkQ
      rw [quotient_top_map]
  | n + 1 => by
      change absMulSub (qMul A) (absPow (qMul A) n) ⊤ =
        (Zpd.Dim7Gen.apow A (n + 1)).map (Zpd.Dim7Gen.AnnL A).mkQ
      rw [absPow_qMul_eq_map_apow A n, apow_succ_mulSub]
      have htop : (⊤ : Submodule K (Q A)) =
          (⊤ : Submodule K (V7 K)).map (Zpd.Dim7Gen.AnnL A).mkQ := (quotient_top_map A).symm
      rw [htop]
      exact le_antisymm (qMulSub_map_le A (Zpd.Dim7Gen.apow A n) ⊤)
        (map_mulSub_le_qMulSub A (Zpd.Dim7Gen.apow A n) ⊤)

lemma absPow_eq_top_of_one_eq_top {Q : Type*} [AddCommGroup Q] [Module K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (h : absPow m 1 = ⊤) :
    ∀ n : ℕ, absPow m n = ⊤ := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      change absMulSub m (absPow m n) ⊤ = ⊤
      rw [ih]
      exact h

lemma quotient_square_finrank_ne_zero (A : Alg7Gen K)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4) :
    Module.finrank K (absPow (qMul A) 1) ≠ 0 := by
  intro hzero
  have hbot : absPow (qMul A) 1 = ⊥ := Submodule.finrank_eq_zero.mp hzero
  rw [absPow_qMul_eq_map_apow A 1] at hbot
  have hbot' : (Zpd.Dim7Gen.A2 A).map (Zpd.Dim7Gen.AnnL A).mkQ = ⊥ := hbot
  have hle : Zpd.Dim7Gen.A2 A ≤ Zpd.Dim7Gen.AnnL A := by
    intro x hx
    have hmem : (Zpd.Dim7Gen.AnnL A).mkQ x ∈ (Zpd.Dim7Gen.A2 A).map (Zpd.Dim7Gen.AnnL A).mkQ :=
      Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hbot'] at hmem
    have hx0 : (Zpd.Dim7Gen.AnnL A).mkQ x = 0 := (Submodule.mem_bot K).mp hmem
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0
    exact hx0
  have hlefin : Module.finrank K (Zpd.Dim7Gen.A2 A) ≤ Module.finrank K (Zpd.Dim7Gen.AnnL A) :=
    Submodule.finrank_mono hle
  linarith

lemma quotient_square_ne_top (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4) :
    absPow (qMul A) 1 ≠ ⊤ := by
  intro htop
  have hall := absPow_eq_top_of_one_eq_top (qMul A) htop
  obtain ⟨N, hN⟩ := qPow_eq_bot_of_nilpotent A hnil
  have htopbot : (⊤ : Submodule K (Q A)) = ⊥ := by
    rw [← hall N]
    exact hN
  have hQ0 : Module.finrank K (Q A) = 0 := by
    have h := congrArg (fun S : Submodule K (Q A) => Module.finrank K S) htopbot
    simpa only [finrank_top, finrank_bot] using h
  have hsum := finrank_quotient_AnnL A
  linarith

lemma quotient_square_finrank_ne_two (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4)
    (hsq : Module.finrank K (absPow (qMul A) 1) = 2) : False := by
  classical
  have hQdim : Module.finrank K (Q A) = 3 := by
    have hsum := finrank_quotient_AnnL A
    linarith
  obtain ⟨xb, hspanb⟩ :=
    exists_generator_of_finrank_three_square_two (qMul A) (qMul_assoc A)
      (qPow_eq_bot_of_nilpotent A hnil) hQdim hsq
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (Zpd.Dim7Gen.AnnL A) xb
  rw [← ha] at hspanb
  set aa : V7 K := A.mul a a with haa
  set aaa : V7 K := A.mul (A.mul a a) a with haaa
  have hspanm : Submodule.span K ({Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) a,
      Submodule.Quotient.mk (A.mul a a),
      Submodule.Quotient.mk (A.mul a (A.mul a a))} : Set (Q A)) = ⊤ := by
    simpa only [qMul_mk] using hspanb
  have hspanm2 : Submodule.span K ({Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) a,
      Submodule.Quotient.mk aa, Submodule.Quotient.mk aaa} : Set (Q A)) = ⊤ := by
    have := hspanm
    rw [haaa, haa]
    simpa only [A.mul_assoc a a a] using hspanm
  have hexpand : ∀ x : V7 K, ∃ c1 c2 c3 : K,
      x - (c1 • a + c2 • aa + c3 • aaa) ∈ Zpd.Dim7Gen.AnnL A := by
    intro x
    have hmem : Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) x ∈
        Submodule.span K ({Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) a,
          Submodule.Quotient.mk aa, Submodule.Quotient.mk aaa} : Set (Q A)) := by
      rw [hspanm2]
      exact Submodule.mem_top
    obtain ⟨c1, c2, c3, hc⟩ := (mem_span_three_iff).mp hmem
    refine ⟨c1, c2, c3, ?_⟩
    let combo : V7 K := c1 • a + c2 • aa + c3 • aaa
    have hlin : (Zpd.Dim7Gen.AnnL A).mkQ combo =
        c1 • (Zpd.Dim7Gen.AnnL A).mkQ a + c2 • (Zpd.Dim7Gen.AnnL A).mkQ aa + c3 • (Zpd.Dim7Gen.AnnL A).mkQ aaa := by
      simp only [combo, map_add, map_smul]
    have hEq : Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) combo =
        Submodule.Quotient.mk x := by
      calc Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) combo
          = (Zpd.Dim7Gen.AnnL A).mkQ combo := rfl
        _ = c1 • (Zpd.Dim7Gen.AnnL A).mkQ a + c2 • (Zpd.Dim7Gen.AnnL A).mkQ aa + c3 • (Zpd.Dim7Gen.AnnL A).mkQ aaa := hlin
        _ = c1 • Submodule.Quotient.mk (p := Zpd.Dim7Gen.AnnL A) a +
              c2 • Submodule.Quotient.mk aa + c3 • Submodule.Quotient.mk aaa := rfl
        _ = Submodule.Quotient.mk x := hc
    have hdiff : (Zpd.Dim7Gen.AnnL A).mkQ (x - combo) = 0 := by
      rw [map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, hEq, sub_self]
    have hmemmem : x - combo ∈ Zpd.Dim7Gen.AnnL A := by
      rw [← Submodule.Quotient.mk_eq_zero (Zpd.Dim7Gen.AnnL A)]
      simpa only [Submodule.mkQ_apply] using hdiff
    exact hmemmem
  let T : V7 K →ₗ[K] V7 K := leftMul A a
  have hT_apply : ∀ y, T y = A.mul a y := fun y => rfl
  have hprod_eq : ∀ (c1 c2 c3 : K) (y : V7 K),
      A.mul (c1 • a + c2 • aa + c3 • aaa) y =
        c1 • T y + c2 • T (T y) + c3 • T (T (T y)) := by
    intro c1 c2 c3 y
    rw [haa, haaa]
    simp only [A.mul_add_left, A.mul_smul_left, hT_apply]
    have h2 : A.mul (A.mul a a) y = A.mul a (A.mul a y) := A.mul_assoc a a y
    have h3 : A.mul (A.mul (A.mul a a) a) y = A.mul a (A.mul a (A.mul a y)) := by
      rw [A.mul_assoc (A.mul a a) a y, A.mul_assoc a a (A.mul a y)]
    rw [h2, h3]
  have hA2_le_range : Zpd.Dim7Gen.A2 A ≤ LinearMap.range T := by
    rw [Zpd.Dim7Gen.A2_eq]
    unfold Zpd.Dim7Gen.powStep
    rw [Submodule.span_le]
    rintro z ⟨x, _hx, y, rfl⟩
    obtain ⟨c1, c2, c3, hc⟩ := hexpand x
    have hmul : A.mul x y = A.mul (c1 • a + c2 • aa + c3 • aaa) y :=
      mul_eq_of_sub_mem_AnnL A hc y
    rw [hmul, hprod_eq c1 c2 c3 y]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨y, rfl⟩)
      · exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨T y, rfl⟩)
    · exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨T (T y), rfl⟩)
  have hrange_le_A2 : LinearMap.range T ≤ Zpd.Dim7Gen.A2 A := by
    rintro z ⟨y, rfl⟩
    exact Zpd.Dim7Gen.mul_mem_A2 A a y
  have hA2range : Zpd.Dim7Gen.A2 A = LinearMap.range T := le_antisymm hA2_le_range hrange_le_A2
  have hkerdim : Module.finrank K (LinearMap.ker T) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [← hA2range, hA2dim, Zpd.Dim7Gen.finrank_V7] at hrn
    linarith
  have hRker : Zpd.Dim7Gen.AnnR A = LinearMap.ker T := by
    ext y
    constructor
    · intro hy
      rw [LinearMap.mem_ker, hT_apply]
      exact (Zpd.Dim7Gen.mem_AnnR.mp hy) a
    · intro hy
      rw [LinearMap.mem_ker, hT_apply] at hy
      rw [Zpd.Dim7Gen.mem_AnnR]
      intro x
      obtain ⟨c1, c2, c3, hc⟩ := hexpand x
      have hmul : A.mul x y = A.mul (c1 • a + c2 • aa + c3 • aaa) y :=
        mul_eq_of_sub_mem_AnnL A hc y
      rw [hmul, hprod_eq c1 c2 c3 y]
      have hT0 : T 0 = 0 := map_zero T
      have hTy : T y = 0 := by rw [hT_apply, hy]
      simp [hTy, hT0]
  have hdimR2 : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 2 := by
    rw [hRker]
    exact hkerdim
  linarith

theorem quotient_square_finrank_eq_one (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4) :
    Module.finrank K (absPow (qMul A) 1) = 1 := by
  have hQdim : Module.finrank K (Q A) = 3 := by
    have hsum := finrank_quotient_AnnL A
    linarith
  have hle : Module.finrank K (absPow (qMul A) 1) ≤ 3 := by
    have hmono : absPow (qMul A) 1 ≤ (⊤ : Submodule K (Q A)) := le_top
    have h := Submodule.finrank_mono hmono
    rwa [finrank_top, hQdim] at h
  have hne0 := quotient_square_finrank_ne_zero A hA2dim hLdim
  have hnetop := quotient_square_ne_top A hnil hLdim
  rcases Nat.lt_or_ge (Module.finrank K (absPow (qMul A) 1)) 1 with hlt | hge
  · have hzero : Module.finrank K (absPow (qMul A) 1) = 0 :=
      Nat.le_zero.mp (Nat.le_of_lt_succ hlt)
    exact absurd hzero hne0
  · rcases Nat.lt_or_ge (Module.finrank K (absPow (qMul A) 1)) 2 with hlt2 | hge2
    · have hone : Module.finrank K (absPow (qMul A) 1) = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge
      exact hone
    · rcases Nat.lt_or_ge (Module.finrank K (absPow (qMul A) 1)) 3 with hlt3 | hge3
      · have htwo : Module.finrank K (absPow (qMul A) 1) = 2 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt3) hge2
        exact absurd htwo (quotient_square_finrank_ne_two A hnil hA2dim hLdim hRdim)
      · have hthree : Module.finrank K (absPow (qMul A) 1) = 3 :=
          Nat.le_antisymm hle hge3
        have htop : absPow (qMul A) 1 = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hQdim, hthree]
        exact absurd htop hnetop


lemma absPow_two_eq_bot_of_one_line {Q : Type*} [AddCommGroup Q] [Module K Q]
    [Module.Finite K Q]
    (m : Q →ₗ[K] Q →ₗ[K] Q) (hm : ∀ x y z : Q, m (m x y) z = m x (m y z))
    (hnil : ∃ N : ℕ, absPow m N = ⊥)
    (hline : Module.finrank K (absPow m 1) = 1) :
    absPow m 2 = ⊥ := by
  by_contra hne
  have hP2le : absPow m 2 ≤ absPow m 1 := absPow_two_le_one m hm
  have hP2pos : 0 < Module.finrank K (absPow m 2) := by
    by_contra h0
    have hz : Module.finrank K (absPow m 2) = 0 := Nat.le_zero.mp (Nat.le_of_not_lt h0)
    exact hne (Submodule.finrank_eq_zero.mp hz)
  have hP2dim : Module.finrank K (absPow m 2) = 1 :=
    Nat.le_antisymm (le_trans (Submodule.finrank_mono hP2le) (le_of_eq hline)) hP2pos
  have heq : absPow m 1 = absPow m 2 :=
    (Submodule.eq_of_le_of_finrank_eq hP2le (by rw [hP2dim, hline])).symm
  have hP1ne : absPow m 1 ≠ ⊥ := by
    intro h
    have hzero : Module.finrank K (absPow m 1) = 0 := by rw [h, finrank_bot]
    linarith
  exact absPow_eq_bot_of_stable m hm hnil (k := 1) (Nat.le_refl 1) hP1ne heq

lemma AnnL_le_A2_of_quotient_square_one (A : Alg7Gen K)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hsq1 : Module.finrank K (absPow (qMul A) 1) = 1) :
    Zpd.Dim7Gen.AnnL A ≤ Zpd.Dim7Gen.A2 A := by
  classical
  let f : (Zpd.Dim7Gen.A2 A) →ₗ[K] Q A := (Zpd.Dim7Gen.AnnL A).mkQ.comp (Submodule.subtype (Zpd.Dim7Gen.A2 A))
  have hrange : LinearMap.range f = (Zpd.Dim7Gen.A2 A).map (Zpd.Dim7Gen.AnnL A).mkQ := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hmapdim : Module.finrank K ((Zpd.Dim7Gen.A2 A).map (Zpd.Dim7Gen.AnnL A).mkQ) = 1 := by
    change Module.finrank K ((Zpd.Dim7Gen.apow A 1).map (Zpd.Dim7Gen.AnnL A).mkQ) = 1
    rw [← absPow_qMul_eq_map_apow A 1]
    exact hsq1
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hmapdim, hA2dim] at hrn
  have hkerdim : Module.finrank K (LinearMap.ker f) = 4 := by linarith
  let e : LinearMap.ker f ≃ₗ[K] ↥(Zpd.Dim7Gen.A2 A ⊓ Zpd.Dim7Gen.AnnL A) :=
    { toFun := fun x => ⟨x.1.1, Submodule.mem_inf.mpr ⟨x.1.2, by
        have hx0 := LinearMap.mem_ker.mp x.2
        change (Zpd.Dim7Gen.AnnL A).mkQ x.1.1 = 0 at hx0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0
        exact hx0⟩⟩
      invFun := fun y => ⟨⟨y.1, (Submodule.mem_inf.mp y.2).1⟩, by
        apply LinearMap.mem_ker.mpr
        change (Zpd.Dim7Gen.AnnL A).mkQ y.1 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_inf.mp y.2).2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl
      map_add' := fun x y => by apply Subtype.ext; rfl
      map_smul' := fun c x => by apply Subtype.ext; rfl }
  have hinterdim : Module.finrank K ↥(Zpd.Dim7Gen.A2 A ⊓ Zpd.Dim7Gen.AnnL A) = 4 := by
    rw [← LinearEquiv.finrank_eq e]
    exact hkerdim
  have hEqInter : Zpd.Dim7Gen.A2 A ⊓ Zpd.Dim7Gen.AnnL A = Zpd.Dim7Gen.AnnL A :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hinterdim, hLdim])
  rw [← hEqInter]
  exact inf_le_left

lemma A3_le_AnnL_of_quotient_square_one (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hsq1 : Module.finrank K (absPow (qMul A) 1) = 1) :
    Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.AnnL A := by
  have hcube : absPow (qMul A) 2 = ⊥ :=
    absPow_two_eq_bot_of_one_line (qMul A) (qMul_assoc A)
      (qPow_eq_bot_of_nilpotent A hnil) hsq1
  have hmap : (Zpd.Dim7Gen.apow A 2).map (Zpd.Dim7Gen.AnnL A).mkQ = ⊥ := by
    rw [← absPow_qMul_eq_map_apow A 2]
    exact hcube
  intro x hx
  have hmem : (Zpd.Dim7Gen.AnnL A).mkQ x ∈ (Zpd.Dim7Gen.apow A 2).map (Zpd.Dim7Gen.AnnL A).mkQ :=
    Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hmap] at hmem
  have hx0 : (Zpd.Dim7Gen.AnnL A).mkQ x = 0 := (Submodule.mem_bot K).mp hmem
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0
  exact hx0

lemma AnnR_opp (A : Alg7Gen K) : Zpd.Dim7Gen.AnnR (opp A) = Zpd.Dim7Gen.AnnL A := by
  ext x
  simp only [Zpd.Dim7Gen.mem_AnnR, Zpd.Dim7Gen.mem_AnnL, opp_mul]

lemma nilpotent_structure_basic (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4) :
    (Zpd.Dim7Gen.AnnL A ≤ Zpd.Dim7Gen.A2 A) ∧ (Zpd.Dim7Gen.AnnR A ≤ Zpd.Dim7Gen.A2 A) ∧
      (Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.AnnL A) ∧ (Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.AnnR A) ∧
      (Zpd.Dim7Gen.apow A 3 = ⊥) ∧
      Module.finrank K (absPow (qMul A) 1) = 1 ∧
      Module.finrank K (absPow (qMul (opp A)) 1) = 1 := by
  have hsqL := quotient_square_finrank_eq_one A hnil hA2dim hLdim hRdim
  have hnil' : Zpd.Dim7Gen.IsNilpotentAlg (opp A) := (isNilpotentAlg_opp_iff A).mpr hnil
  have hA2' : Module.finrank K (Zpd.Dim7Gen.A2 (opp A)) = 5 := by
    unfold Zpd.Dim7Gen.A2
    rw [apow_opp A 1]
    exact hA2dim
  have hL' : Module.finrank K (Zpd.Dim7Gen.AnnL (opp A)) = 4 := by
    rw [AnnL_opp]; exact hRdim
  have hR' : Module.finrank K (Zpd.Dim7Gen.AnnR (opp A)) = 4 := by
    rw [AnnR_opp]; exact hLdim
  have hsqR := quotient_square_finrank_eq_one (opp A) hnil' hA2' hL' hR'
  have hLle := AnnL_le_A2_of_quotient_square_one A hA2dim hLdim hsqL
  have hRle_opp := AnnL_le_A2_of_quotient_square_one (opp A) hA2' hL' hsqR
  have hRle : Zpd.Dim7Gen.AnnR A ≤ Zpd.Dim7Gen.A2 A := by
    rw [← AnnL_opp A]
    have h := hRle_opp
    rwa [show Zpd.Dim7Gen.A2 (opp A) = Zpd.Dim7Gen.A2 A from apow_opp A 1] at h
  have hA3L := A3_le_AnnL_of_quotient_square_one A hnil hLdim hsqL
  have hA3R_opp := A3_le_AnnL_of_quotient_square_one (opp A) hnil' hL' hsqR
  have hA3R : Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.AnnR A := by
    rw [← AnnL_opp A, ← apow_opp A 2]
    exact hA3R_opp
  have hA4 : Zpd.Dim7Gen.apow A 3 = ⊥ := by
    rw [apow_succ_mulSub A 2]
    exact mulSub_eq_bot_of_le_AnnL A hA3L
  exact ⟨hLle, hRle, hA3L, hA3R, hA4, hsqL, hsqR⟩

end ZpdNilClassGen
