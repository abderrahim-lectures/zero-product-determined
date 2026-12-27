import Mathlib

open scoped BigOperators
open Classical

namespace Zpd.PaperM2
namespace PartitionKernel

variable {m : ℕ}

/-- Number of elements of `U` occurring before the label `j` in the word `σ`
(positions `i : Fin m` carry labels `σ i`). -/
noncomputable def before (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : Fin m) : ℕ :=
  (U.filter (fun u => (σ.symm u).val < (σ.symm j).val)).card

/-- Same `U`-block data: relative order of `U` and gap counts outside `U`. -/
def SameBlock (U : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)) : Prop :=
  (∀ u ∈ U, ∀ v ∈ U,
      (σ.symm u).val < (σ.symm v).val ↔ (τ.symm u).val < (τ.symm v).val) ∧
    (∀ j : Fin m, j ∉ U → before U σ j = before U τ j)

@[refl] lemma sameBlock_refl (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    SameBlock U σ σ :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => rfl⟩

lemma sameBlock_symm {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock U σ τ) : SameBlock U τ σ :=
  ⟨fun u hu v hv => (h.1 u hu v hv).symm, fun j hj => (h.2 j hj).symm⟩

lemma sameBlock_trans {U : Finset (Fin m)} {σ τ ρ : Equiv.Perm (Fin m)}
    (h₁ : SameBlock U σ τ) (h₂ : SameBlock U τ ρ) : SameBlock U σ ρ :=
  ⟨fun u hu v hv => (h₁.1 u hu v hv).trans (h₂.1 u hu v hv),
    fun j hj => (h₁.2 j hj).trans (h₂.2 j hj)⟩

variable {F : Type*} [Field F]

/-- Sum of `α` over the `U`-block containing `σ`. -/
noncomputable def partSum (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : F :=
  (Finset.univ.filter (fun τ => SameBlock U σ τ)).sum (fun τ => α τ)

lemma partSum_congr (α : Equiv.Perm (Fin m) → F) {U : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} (h : SameBlock U σ τ) :
    partSum α U σ = partSum α U τ := by
  unfold partSum
  have hset : (Finset.univ.filter (fun ρ => SameBlock U σ ρ)) =
      (Finset.univ.filter (fun ρ => SameBlock U τ ρ)) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hρ
      exact sameBlock_trans (sameBlock_symm h) hρ
    · intro hρ
      exact sameBlock_trans h hρ
  rw [hset]

lemma partSum_of_singleton (α : Equiv.Perm (Fin m) → F) {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (h : ∀ τ : Equiv.Perm (Fin m), SameBlock U σ τ → τ = σ) :
    partSum α U σ = α σ := by
  unfold partSum
  have hset : (Finset.univ.filter (fun τ => SameBlock U σ τ)) = {σ} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hτ
      exact h τ hτ
    · intro hτ
      rw [hτ]
  rw [hset]
  exact Finset.sum_singleton α σ

/-- Cardinality of the set of labels before `x` in the word `σ` equals the
position of `x`. -/
lemma card_before_pos (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (Finset.univ.filter (fun y : Fin m => (σ.symm y).val < (σ.symm x).val)).card
      = (σ.symm x).val := by
  have h : (Finset.univ.filter (fun y : Fin m => (σ.symm y).val < (σ.symm x).val))
      = (Finset.Iio (σ.symm x)).map σ.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Iio]
    constructor
    · intro hy
      exact ⟨σ.symm y, hy, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
  rw [h, Finset.card_map]
  exact Fin.card_Iio (σ.symm x)

/-- Uniqueness of an initial segment of a finite linear order from its
cardinality. -/
lemma eq_of_card_eq_of_initial {A S T : Finset (Fin m)} {r : Fin m → ℕ}
    (hr : Function.Injective r) (hSA : S ⊆ A) (hTA : T ⊆ A)
    (hS : ∀ x ∈ S, ∀ y ∈ A, r y < r x → y ∈ S)
    (hT : ∀ x ∈ T, ∀ y ∈ A, r y < r x → y ∈ T)
    (hcard : S.card = T.card) : S = T := by
  have aux : ∀ {S T : Finset (Fin m)}, S ⊆ A → T ⊆ A →
      (∀ x ∈ S, ∀ y ∈ A, r y < r x → y ∈ S) →
      (∀ x ∈ T, ∀ y ∈ A, r y < r x → y ∈ T) →
      S.card = T.card → S ⊆ T := by
    intro S T hSA hTA hS hT hcard x hxS
    by_contra hxT
    have hxA : x ∈ A := hSA hxS
    have hTS : T ⊆ S := by
      intro y hyT
      have hyA : y ∈ A := hTA hyT
      have hyx : r y < r x := by
        rcases lt_trichotomy (r x) (r y) with hlt | heq | hgt
        · exact absurd (hT y hyT x hxA hlt) hxT
        · exfalso
          have : y = x := hr heq.symm
          exact hxT (this ▸ hyT)
        · exact hgt
      exact hS x hxS y hyA hyx
    have hproper : T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨hTS, fun hTS' => hxT (hTS'.symm ▸ hxS)⟩
    have hlt := Finset.card_lt_card hproper
    linarith
  exact Finset.Subset.antisymm (aux hSA hTA hS hT hcard) (aux hTA hSA hT hS hcard.symm)

/-- A permutation is determined by all comparisons of inverse positions. -/
lemma perm_eq_of_lt_iff {σ τ : Equiv.Perm (Fin m)}
    (h : ∀ y x : Fin m,
      (σ.symm y).val < (σ.symm x).val ↔ (τ.symm y).val < (τ.symm x).val) :
    σ = τ := by
  have hsymm : ∀ x : Fin m, σ.symm x = τ.symm x := by
    intro x
    have hset :
        (Finset.univ.filter (fun y : Fin m => (σ.symm y).val < (σ.symm x).val))
          = (Finset.univ.filter (fun y : Fin m => (τ.symm y).val < (τ.symm x).val)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h y x
    have hc := congrArg Finset.card hset
    rw [card_before_pos σ x, card_before_pos τ x] at hc
    exact Fin.ext hc
  have hEq : σ.symm = τ.symm := Equiv.ext hsymm
  have h2 := congrArg Equiv.symm hEq
  simpa using h2

lemma sameBlock_univ_eq {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock Finset.univ σ τ) : σ = τ :=
  perm_eq_of_lt_iff (fun y x =>
    h.1 y (Finset.mem_univ y) x (Finset.mem_univ x))

/-! ### Comparison lemmas for `before` -/

lemma lt_iff_before_le {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {y x : Fin m} (hy : y ∉ U) (hx : x ∈ U) :
    (σ.symm y).val < (σ.symm x).val ↔ before U σ y ≤ before U σ x := by
  constructor
  · intro hlt
    unfold before
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, Nat.lt_trans hu.2 hlt⟩
  · intro hle
    by_contra hnot
    have hne : (σ.symm x).val ≠ (σ.symm y).val := by
      intro heq
      have h1 : σ.symm x = σ.symm y := Fin.ext heq
      have hxy : x = y := σ.symm.injective h1
      exact hy (hxy ▸ hx)
    have hxy_lt : (σ.symm x).val < (σ.symm y).val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnot) hne
    have hsub :
        (U.filter (fun u => (σ.symm u).val < (σ.symm x).val)) ⊂
          (U.filter (fun u => (σ.symm u).val < (σ.symm y).val)) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, Nat.lt_trans hu.2 hxy_lt⟩
      · intro heq
        have hxmem : x ∈ U.filter (fun u => (σ.symm u).val < (σ.symm y).val) := by
          simp only [Finset.mem_filter]
          exact ⟨hx, hxy_lt⟩
        rw [← heq] at hxmem
        simp only [Finset.mem_filter] at hxmem
        exact Nat.lt_irrefl _ hxmem.2
    have hltcard := Finset.card_lt_card hsub
    unfold before at hle
    linarith

lemma lt_iff_before_lt {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {y x : Fin m} (hy : y ∈ U) (hx : x ∉ U) :
    (σ.symm y).val < (σ.symm x).val ↔ before U σ y < before U σ x := by
  have C := lt_iff_before_le (U := U) (σ := σ) (y := x) (x := y) hx hy
  have hne : (σ.symm y).val ≠ (σ.symm x).val := by
    intro heq
    have h1 : σ.symm y = σ.symm x := Fin.ext heq
    have hyx : y = x := σ.symm.injective h1
    exact hx (hyx ▸ hy)
  constructor
  · intro h
    have hnot : ¬ ((σ.symm x).val < (σ.symm y).val) := by linarith
    have hnotle : ¬ before U σ x ≤ before U σ y := fun hh => hnot (C.mpr hh)
    linarith
  · intro h
    have hnotle : ¬ before U σ x ≤ before U σ y := by linarith
    have hnot : ¬ ((σ.symm x).val < (σ.symm y).val) := fun hh => hnotle (C.mp hh)
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnot) hne

lemma lt_iff_before_lt_of_notMem {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {y x : Fin m} (hy : y ∉ U) (hx : x ∉ U)
    (hinj : before U σ y = before U σ x → y = x) :
    (σ.symm y).val < (σ.symm x).val ↔ before U σ y < before U σ x := by
  constructor
  · intro hlt
    by_contra hnot
    have hle : before U σ x ≤ before U σ y := by linarith
    have hle' : before U σ y ≤ before U σ x := by
      unfold before
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, Nat.lt_trans hu.2 hlt⟩
    have heq : before U σ y = before U σ x := le_antisymm hle' hle
    have hyx : y = x := hinj heq
    rw [hyx] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro hblt
    by_contra hnot
    have hne : (σ.symm y).val ≠ (σ.symm x).val := by
      intro he
      have h1 : σ.symm y = σ.symm x := Fin.ext he
      have hyx : y = x := σ.symm.injective h1
      rw [hyx] at hblt
      exact Nat.lt_irrefl _ hblt
    have hxy : (σ.symm x).val < (σ.symm y).val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnot) hne.symm
    have hle : before U σ x ≤ before U σ y := by
      unfold before
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, Nat.lt_trans hu.2 hxy⟩
    linarith

lemma before_eq_of_mem {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock U σ τ) {u : Fin m} (hu : u ∈ U) :
    before U σ u = before U τ u := by
  unfold before
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hlt⟩
    exact ⟨hv, (h.1 v hv u hu).mp hlt⟩
  · rintro ⟨hv, hlt⟩
    exact ⟨hv, (h.1 v hv u hu).mpr hlt⟩

/-- If the gap counts on the complement of `U` are injective, then the `U`-block
is a singleton. -/
lemma sameBlock_eq_of_before_injective {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock U σ τ)
    (hinj : ∀ j j' : Fin m, j ∉ U → j' ∉ U →
      before U σ j = before U σ j' → j = j') :
    σ = τ := by
  have hcmp : ∀ y x : Fin m,
      (σ.symm y).val < (σ.symm x).val ↔ (τ.symm y).val < (τ.symm x).val := by
    intro y x
    by_cases hy : y ∈ U <;> by_cases hx : x ∈ U
    · exact h.1 y hy x hx
    · have horσ := lt_iff_before_lt (U := U) (σ := σ) hy hx
      have horτ := lt_iff_before_lt (U := U) (σ := τ) hy hx
      have h1 : before U τ y = before U σ y := (before_eq_of_mem h hy).symm
      have h2 : before U τ x = before U σ x := (h.2 x hx).symm
      rw [horσ, horτ, h1, h2]
    · have horσ := lt_iff_before_le (U := U) (σ := σ) hy hx
      have horτ := lt_iff_before_le (U := U) (σ := τ) hy hx
      have h1 : before U τ y = before U σ y := (h.2 y hy).symm
      have h2 : before U τ x = before U σ x := (before_eq_of_mem h hx).symm
      rw [horσ, horτ, h1, h2]
    · have hinj_yx : before U σ y = before U σ x → y = x := hinj y x hy hx
      have hinj_τ : before U τ y = before U τ x → y = x := by
        intro heq
        apply hinj y x hy hx
        rw [h.2 y hy, h.2 x hx, heq]
      have horσ := lt_iff_before_lt_of_notMem (U := U) (σ := σ) hy hx hinj_yx
      have horτ := lt_iff_before_lt_of_notMem (U := U) (σ := τ) hy hx hinj_τ
      have h1 : before U τ y = before U σ y := (h.2 y hy).symm
      have h2 : before U τ x = before U σ x := (h.2 x hx).symm
      rw [horσ, horτ, h1, h2]
  exact perm_eq_of_lt_iff hcmp

/-- For `U = univ.erase j`, every `U`-block is a singleton. -/
lemma sameBlock_erase_univ_eq (j : Fin m) {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock (Finset.univ.erase j) σ τ) : σ = τ := by
  set U : Finset (Fin m) := Finset.univ.erase j with hU
  have hmemU : ∀ x : Fin m, x ∈ U ↔ x ≠ j := by intro x; simp [hU]
  have hfilter_eq :
      (U.filter (fun u => (σ.symm u).val < (σ.symm j).val)) =
        (U.filter (fun u => (τ.symm u).val < (τ.symm j).val)) := by
    apply eq_of_card_eq_of_initial (A := U) (r := fun x => (σ.symm x).val)
    · intro a b hab
      exact σ.symm.injective (Fin.ext hab)
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
    · intro x hx y hy hlt
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hy, lt_trans hlt hx.2⟩
    · intro x hx y hy hlt
      simp only [Finset.mem_filter] at hx ⊢
      have hyx : (τ.symm y).val < (τ.symm x).val := (h.1 y hy x hx.1).mp hlt
      exact ⟨hy, lt_trans hyx hx.2⟩
    · exact h.2 j (by simp [hU])
  have hcmp : ∀ y x : Fin m,
      (σ.symm y).val < (σ.symm x).val ↔ (τ.symm y).val < (τ.symm x).val := by
    intro y x
    by_cases hy : y = j <;> by_cases hx : x = j
    · subst y; subst x; simp
    · subst y
      have hxU : x ∈ U := (hmemU x).mpr hx
      have hxS : ((σ.symm x).val < (σ.symm j).val) ↔
          ((τ.symm x).val < (τ.symm j).val) := by
        have hmem := congrArg (fun F => x ∈ F) hfilter_eq
        simp only [Finset.mem_filter, hxU, true_and] at hmem
        exact Iff.of_eq hmem
      constructor
      · intro hh
        have hnot : ¬ ((σ.symm x).val < (σ.symm j).val) := by linarith
        have hnotY : ¬ ((τ.symm x).val < (τ.symm j).val) := fun hY => hnot (hxS.mpr hY)
        have hneτ : (τ.symm x).val ≠ (τ.symm j).val := by
          intro he
          have h1 : τ.symm x = τ.symm j := Fin.ext he
          exact hx (τ.symm.injective h1)
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnotY) hneτ.symm
      · intro hh
        have hnot : ¬ ((τ.symm x).val < (τ.symm j).val) := by linarith
        have hnotX : ¬ ((σ.symm x).val < (σ.symm j).val) := fun hX => hnot (hxS.mp hX)
        have hne : (σ.symm x).val ≠ (σ.symm j).val := by
          intro he
          have h1 : σ.symm x = σ.symm j := Fin.ext he
          exact hx (σ.symm.injective h1)
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnotX) hne.symm
    · subst x
      have hyU : y ∈ U := (hmemU y).mpr hy
      have hyS : ((σ.symm y).val < (σ.symm j).val) ↔
          ((τ.symm y).val < (τ.symm j).val) := by
        have hmem := congrArg (fun F => y ∈ F) hfilter_eq
        simp only [Finset.mem_filter, hyU, true_and] at hmem
        exact Iff.of_eq hmem
      exact hyS
    · have hyU : y ∈ U := (hmemU y).mpr hy
      have hxU : x ∈ U := (hmemU x).mpr hx
      exact h.1 y hyU x hxU
  exact perm_eq_of_lt_iff hcmp

/-! ### Refinement of blocks -/

lemma sameBlock_of_subset {U V : Finset (Fin m)} (hUV : U ⊆ V)
    {σ τ : Equiv.Perm (Fin m)} (h : SameBlock V σ τ) : SameBlock U σ τ := by
  constructor
  · intro u hu v hv
    exact h.1 u (hUV hu) v (hUV hv)
  · intro j hj
    by_cases hjV : j ∈ V
    · have hsets :
          U.filter (fun u => (σ.symm u).val < (σ.symm j).val) =
            U.filter (fun u => (τ.symm u).val < (τ.symm j).val) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hu, hlt⟩
          exact ⟨hu, (h.1 u (hUV hu) j hjV).mp hlt⟩
        · rintro ⟨hu, hlt⟩
          exact ⟨hu, (h.1 u (hUV hu) j hjV).mpr hlt⟩
      unfold before
      rw [hsets]
    · have hfilter_eq :
          (V.filter (fun u => (σ.symm u).val < (σ.symm j).val)) =
            (V.filter (fun u => (τ.symm u).val < (τ.symm j).val)) := by
        apply eq_of_card_eq_of_initial (A := V) (r := fun x => (σ.symm x).val)
        · intro a b hab
          exact σ.symm.injective (Fin.ext hab)
        · exact Finset.filter_subset _ _
        · exact Finset.filter_subset _ _
        · intro x hx y hy hlt
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hy, lt_trans hlt hx.2⟩
        · intro x hx y hy hlt
          simp only [Finset.mem_filter] at hx ⊢
          have hyx : (τ.symm y).val < (τ.symm x).val := (h.1 y hy x hx.1).mp hlt
          exact ⟨hy, lt_trans hyx hx.2⟩
        · exact h.2 j hjV
      have hUsetsσ :
          U.filter (fun u => (σ.symm u).val < (σ.symm j).val) =
            U.filter (fun u => u ∈ V.filter (fun v => (σ.symm v).val < (σ.symm j).val)) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · intro hup
          exact ⟨hup.1, hUV hup.1, hup.2⟩
        · intro hup
          exact ⟨hup.1, hup.2.2⟩
      have hUsetsτ :
          U.filter (fun u => (τ.symm u).val < (τ.symm j).val) =
            U.filter (fun u => u ∈ V.filter (fun v => (τ.symm v).val < (τ.symm j).val)) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · intro hup
          exact ⟨hup.1, hUV hup.1, hup.2⟩
        · intro hup
          exact ⟨hup.1, hup.2.2⟩
      unfold before
      rw [hUsetsσ, hUsetsτ, hfilter_eq]

/-! ### The partition proposition and the easy boundary cases -/

/-- The block-sum proportionality condition for all `U` with `U.card < d`. -/
def PartitionProp (α β : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  ∀ U : Finset (Fin m), U.card < d →
    ∃ lam : F, ∀ σ : Equiv.Perm (Fin m), partSum β U σ = lam * partSum α U σ

/-- The pure partition lemma (open combinatorial statement). -/
def PartitionLemma (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin m) → F,
    PartitionProp α β d → ∃ lam : F, β = lam • α

theorem partitionProp_of_lt {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hm : m < d) (hP : PartitionProp α β d) : ∃ lam : F, β = lam • α := by
  obtain ⟨lam, hlam⟩ := hP Finset.univ (by simpa using hm)
  refine ⟨lam, ?_⟩
  funext σ
  have hβ := partSum_of_singleton β (U := Finset.univ) (σ := σ)
    (fun τ hτ => (sameBlock_univ_eq hτ).symm)
  have hα := partSum_of_singleton α (U := Finset.univ) (σ := σ)
    (fun τ hτ => (sameBlock_univ_eq hτ).symm)
  have h := hlam σ
  rw [hβ, hα] at h
  simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h

theorem partitionProp_of_le {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hd : 2 ≤ d) (hm : m ≤ d) (hP : PartitionProp α β d) : ∃ lam : F, β = lam • α := by
  by_cases hlt : m < d
  · exact partitionProp_of_lt hlt hP
  · have hmd : m = d := le_antisymm hm (le_of_not_gt hlt)
    have hm0 : 0 < m := by linarith
    let j : Fin m := ⟨0, hm0⟩
    have hjcard : (Finset.univ.erase j).card < d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hsub : m - 1 < m := Nat.sub_lt hm0 Nat.zero_lt_one
      simpa only [hmd] using hsub
    obtain ⟨lam, hlam⟩ := hP (Finset.univ.erase j) hjcard
    refine ⟨lam, ?_⟩
    funext σ
    have hβ := partSum_of_singleton β (U := Finset.univ.erase j) (σ := σ)
      (fun τ hτ => (sameBlock_erase_univ_eq j hτ).symm)
    have hα := partSum_of_singleton α (U := Finset.univ.erase j) (σ := σ)
      (fun τ hτ => (sameBlock_erase_univ_eq j hτ).symm)
    have h := hlam σ
    rw [hβ, hα] at h
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h

theorem partitionLemma_of_le {F : Type*} [Field F] (d m : ℕ)
    (hd : 2 ≤ d) (hm : m ≤ d) : PartitionLemma F d m :=
  fun α β hP => partitionProp_of_le hd hm hP

/-! ### Block key and constant propagation along `U ⊆ V` -/

lemma before_lt_of_lt {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {u v : Fin m} (hu : u ∈ U) (hv : v ∈ U)
    (hlt : (σ.symm u).val < (σ.symm v).val) :
    before U σ u < before U σ v := by
  unfold before
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hlt⟩
  · intro heq
    have humem : u ∈ U.filter (fun x => (σ.symm x).val < (σ.symm v).val) := by
      simp only [Finset.mem_filter]
      exact ⟨hu, hlt⟩
    rw [← heq] at humem
    simp only [Finset.mem_filter] at humem
    exact Nat.lt_irrefl _ humem.2

lemma before_lt_iff_of_mem {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {u v : Fin m} (hu : u ∈ U) (hv : v ∈ U) :
    (σ.symm u).val < (σ.symm v).val ↔ before U σ u < before U σ v := by
  constructor
  · exact before_lt_of_lt hu hv
  · intro hblt
    by_contra hnot
    rcases lt_trichotomy (σ.symm u).val (σ.symm v).val with h | h | h
    · exact hnot h
    · exfalso
      have huv : u = v := σ.symm.injective (Fin.ext h)
      rw [huv] at hblt
      exact Nat.lt_irrefl _ hblt
    · exfalso
      have hvu : before U σ v < before U σ u := before_lt_of_lt hv hu h
      linarith

lemma sameBlock_iff_blockKey {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)} :
    SameBlock U σ τ ↔
      (fun j : Fin m => before U σ j) = (fun j : Fin m => before U τ j) := by
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ U
    · exact before_eq_of_mem h hj
    · exact h.2 j hj
  · intro hkey
    constructor
    · intro u hu v hv
      have h1 : before U σ u = before U τ u := congrFun hkey u
      have h2 : before U σ v = before U τ v := congrFun hkey v
      rw [before_lt_iff_of_mem (σ := σ) hu hv,
        before_lt_iff_of_mem (σ := τ) hu hv, h1, h2]
    · intro j hj
      exact congrFun hkey j

lemma partSum_eq_sum_key (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    partSum α U σ =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin m) =>
        (fun j : Fin m => before U τ j) = (fun j : Fin m => before U σ j))).sum α := by
  unfold partSum
  apply Finset.sum_congr
  · ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sameBlock_iff_blockKey]
    exact eq_comm
  · intro τ hτ
    rfl

lemma blockKey_mono {U V : Finset (Fin m)} (hUV : U ⊆ V)
    {τ ρ : Equiv.Perm (Fin m)}
    (h : (fun j : Fin m => before V τ j) = (fun j : Fin m => before V ρ j)) :
    (fun j : Fin m => before U τ j) = (fun j : Fin m => before U ρ j) :=
  (sameBlock_iff_blockKey).mp
    (sameBlock_of_subset hUV ((sameBlock_iff_blockKey).mpr h))

/-- Constant propagation: if `U ⊆ V` and the `α`-block sum at `U` is nonzero,
then the proportionality constants `lam_U` and `lam_V` agree. -/
theorem lam_eq_of_subset {α β : Equiv.Perm (Fin m) → F} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (σ0 : Equiv.Perm (Fin m)) (hne : partSum α U σ0 ≠ 0) :
    lamU = lamV := by
  classical
  set kU : Fin m → ℕ := fun j => before U σ0 j with hkU
  set S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun τ => (fun j : Fin m => before U τ j) = kU) with hS
  have hSb : ∀ τ : Equiv.Perm (Fin m),
      τ ∈ S ↔ (fun j : Fin m => before U τ j) = kU := by
    intro τ; simp [S]
  let g : Equiv.Perm (Fin m) → (Fin m → ℕ) := fun τ j => before V τ j
  let T : Finset (Fin m → ℕ) := S.image g
  have hgT : ∀ τ ∈ S, g τ ∈ T := fun τ hτ => Finset.mem_image_of_mem g hτ
  have hfibα := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := g) (f := α) hgT
  have hfibβ := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := g) (f := β) hgT
  have hSUα : S.sum α = partSum α U σ0 := by
    rw [partSum_eq_sum_key]
  have hSUβ : S.sum β = partSum β U σ0 := by
    rw [partSum_eq_sum_key]
  have hstep : ∀ y ∈ T,
      (S.filter (fun x => g x = y)).sum β =
        lamV * (S.filter (fun x => g x = y)).sum α := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ρ, hρS, hgy⟩
    have hfil : S.filter (fun x => g x = y) =
        Finset.univ.filter (fun x => g x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        exact hx.2
      · intro hx
        refine ⟨?_, hx⟩
        apply (hSb x).mpr
        have hVx : g x = g ρ := by rw [hx, hgy]
        have hUx := blockKey_mono hUV hVx
        rw [hUx]
        exact (hSb ρ).mp hρS
    have h1 : (Finset.univ.filter (fun x => g x = y)) =
        Finset.univ.filter (fun x => g x = g ρ) := by rw [hgy]
    have hpartα : (S.filter (fun x => g x = y)).sum α = partSum α V ρ := by
      rw [hfil, h1]
      exact (partSum_eq_sum_key α V ρ).symm
    have hpartβ : (S.filter (fun x => g x = y)).sum β = partSum β V ρ := by
      rw [hfil, h1]
      exact (partSum_eq_sum_key β V ρ).symm
    rw [hpartβ, hpartα, hV ρ]
  have hstepSum : T.sum (fun y => (S.filter (fun x => g x = y)).sum β) =
      lamV * T.sum (fun y => (S.filter (fun x => g x = y)).sum α) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact hstep y hy
  have hβV : partSum β U σ0 = lamV * partSum α U σ0 := by
    rw [← hSUβ, ← hSUα, ← hfibβ, ← hfibα]
    exact hstepSum
  have hEq : lamU * partSum α U σ0 = lamV * partSum α U σ0 := by
    rw [← hU σ0]
    exact hβV
  exact mul_right_cancel₀ hne hEq

end PartitionKernel
end PaperM2
