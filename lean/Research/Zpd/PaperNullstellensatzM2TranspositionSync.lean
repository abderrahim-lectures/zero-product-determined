import Research.Zpd.PaperNullstellensatzM2ParityCover
import Research.Zpd.PaperNullstellensatzM2TotalSumReduction

/-!
# Transposition synchronization from staircase partition proportionality

The parity proof in `PaperNullstellensatzM2ParityCover` actually constructs a
position cover, although its public statement records only the resulting
isolation property.  This module retains that stronger information.  If two
words differ by a label transposition and the retained set contains both
swapped labels, the same position cover works for both words.  One allowed
staircase partition therefore isolates both words and assigns one common
scalar to their two coefficients.

The module also proves the connected-support closure.  No claim is made that
an arbitrary zero-total support is connected; synchronizing distinct support
components remains a separate problem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TranspositionSync

open Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- Position covers are preserved by enlarging the retained label set. -/
lemma positionCover_mono {σ : Equiv.Perm (Fin m)} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (h : PositionCover σ U) : PositionCover σ V := by
  intro i hi
  rcases h i hi with hleft | hright
  · exact Or.inl (hUV hleft)
  · exact Or.inr (hUV hright)

/-- Swapping two retained labels preserves membership in the retained set. -/
lemma swap_mem_iff {a b x : Fin m} {U : Finset (Fin m)}
    (ha : a ∈ U) (hb : b ∈ U) :
    (Equiv.swap a b) x ∈ U ↔ x ∈ U := by
  by_cases hxa : x = a
  · subst x
    rw [Equiv.swap_apply_left]
    exact iff_of_true hb ha
  · by_cases hxb : x = b
    · subst x
      rw [Equiv.swap_apply_right]
      exact iff_of_true ha hb
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- A position cover for `σ` remains a position cover after left
multiplication by a transposition whose two labels are retained. -/
lemma positionCover_swap_left {σ : Equiv.Perm (Fin m)} {a b : Fin m}
    {U : Finset (Fin m)} (ha : a ∈ U) (hb : b ∈ U)
    (h : PositionCover σ U) : PositionCover (Equiv.swap a b * σ) U := by
  intro i hi
  have hmem (x : Fin m) : (Equiv.swap a b * σ) x ∈ U ↔ σ x ∈ U := by
    rw [Equiv.Perm.mul_apply]
    exact swap_mem_iff ha hb
  rcases h i hi with hleft | hright
  · exact Or.inl ((hmem i).mpr hleft)
  · exact Or.inr ((hmem ⟨i.val + 1, hi⟩).mpr hright)

/-- The two parity class sizes add to the number of positions.  The proof
uses the located division-with-remainder identity rather than a broad
arithmetic closer. -/
lemma succ_div_two_add_div_two (m : ℕ) : (m + 1) / 2 + m / 2 = m := by
  have hdiv : (m + 1) / 2 = m / 2 + if m % 2 = 1 then 1 else 0 := by
    rw [Nat.add_div (by norm_num : 0 < 2)]
    have hmod : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hm : m % 2 = 0
    · simp [hm]
    · have hm1 : m % 2 = 1 := (Nat.mod_two_eq_zero_or_one m).resolve_left hm
      simp [hm1]
  rw [hdiv]
  by_cases hm : m % 2 = 1
  · rw [ite_eq_left hm]
    have hmod := Nat.mod_add_div m 2
    rw [hm] at hmod
    linarith
  · rw [ite_eq_right hm]
    have hm0 : m % 2 = 0 := (Nat.mod_two_eq_zero_or_one m).resolve_right hm
    have hmod := Nat.mod_add_div m 2
    rw [hm0] at hmod
    linarith

/-- Strong form of the parity-cover lemma: the constructed superset is a
position cover, not merely an isolating set.  The cardinality argument is the
same two-parity-class count as in the canonical isolation lemma. -/
lemma exists_positionCover_superset_parity (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    ∃ U : Finset (Fin m), T ⊆ U ∧ PositionCover σ U ∧
      U.card ≤ (m + T.card) / 2 := by
  let E := baseForward σ
  let O := baseOdd σ
  have hEO : E ∪ O = Finset.univ := baseForward_union_baseOdd σ
  have hdisjEO : Disjoint E O := disjoint_baseForward_baseOdd σ
  have hinterUnion : (T ∩ E) ∪ (T ∩ O) = T := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hjT, _⟩ | ⟨hjT, _⟩)
      · exact hjT
      · exact hjT
    · intro hjT
      by_cases hjE : j ∈ E
      · exact Or.inl ⟨hjT, hjE⟩
      · apply Or.inr
        refine ⟨hjT, ?_⟩
        have hjU : j ∈ E ∪ O := by rw [hEO]; exact Finset.mem_univ j
        rcases Finset.mem_union.mp hjU with hjE' | hjO
        · exact (hjE hjE').elim
        · exact hjO
  have hdisjInter : Disjoint (T ∩ E) (T ∩ O) := by
    rw [Finset.disjoint_left]
    intro j hjEI hjOI
    exact (Finset.disjoint_left.mp hdisjEO) (a := j)
      (Finset.mem_inter.mp hjEI).2 (Finset.mem_inter.mp hjOI).2
  have hcardInter : (T ∩ E).card + (T ∩ O).card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisjInter, hinterUnion]
  have hcardSum : (T ∪ E).card + (T ∪ O).card = m + T.card := by
    have hE := Finset.card_union_add_card_inter T E
    have hO := Finset.card_union_add_card_inter T O
    have hEcard : E.card = (m + 1) / 2 := card_baseForward σ
    have hOcard : O.card = m / 2 := card_baseOdd σ
    have hEOr : E.card + O.card = m := by
      rw [hEcard, hOcard]
      exact succ_div_two_add_div_two m
    linarith
  by_cases hle : (T ∪ E).card ≤ (T ∪ O).card
  · refine ⟨T ∪ E, Finset.subset_union_left, ?_, ?_⟩
    · exact positionCover_mono Finset.subset_union_right (positionCover_baseForward σ)
    · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
      linarith
  · refine ⟨T ∪ O, Finset.subset_union_left, ?_, ?_⟩
    · exact positionCover_mono Finset.subset_union_right (positionCover_baseOdd σ)
    · have hle' : (T ∪ O).card ≤ (T ∪ E).card := le_of_not_ge hle
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
      linarith

/-- One parity-constructed set isolates both a word and its image under a
label transposition, provided the set contains the two swapped labels. -/
lemma exists_common_isolating_swap (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    ∃ U : Finset (Fin m), ({a, b} : Finset (Fin m)) ⊆ U ∧
      Isolates U σ ∧ Isolates U (Equiv.swap a b * σ) ∧
      U.card ≤ (m + ({a, b} : Finset (Fin m)).card) / 2 := by
  obtain ⟨U, hTU, hcover, hcard⟩ := exists_positionCover_superset_parity σ {a, b}
  have ha : a ∈ U := hTU (by exact Finset.mem_insert_self a {b})
  have hb : b ∈ U := hTU (by
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hcoverSwap : PositionCover (Equiv.swap a b * σ) U :=
    positionCover_swap_left ha hb hcover
  exact ⟨U, hTU, isolates_of_positionCover hcover,
    isolates_of_positionCover hcoverSwap, hcard⟩

/-- The parity bound for a two-element retained set is below the matrix
dimension throughout the source range. -/
lemma pair_cover_card_lt {U : Finset (Fin m)} {a b : Fin m}
    (_hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hcard : U.card ≤ (m + ({a, b} : Finset (Fin m)).card) / 2) :
    U.card < d := by
  have hpair : ({a, b} : Finset (Fin m)).card ≤ 2 := by
    exact le_trans (Finset.card_insert_le a {b}) (by
      rw [Finset.card_singleton])
  have hbound : (m + ({a, b} : Finset (Fin m)).card) / 2 < d := by
    apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr
    have hsource' : m + 3 < 2 * d := Nat.lt_sub_iff_add_lt.mp hsource
    have hstep : m + 2 < m + 3 := by
      exact Nat.lt_add_one (m + 2)
    have hlt : m + 2 < 2 * d := lt_trans hstep hsource'
    have hmul : m + 2 < d * 2 := by rwa [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.add_le_add_left hpair m) hmul
  exact lt_of_le_of_lt hcard hbound

/-- Every coefficient has a scalar relation in the source range.  The scalar
may depend on the word; the next theorem synchronizes it across a label
transposition. -/
theorem exists_pair_scalar_of_partitionProp_source
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    ∃ lam : F, β σ = lam * α σ ∧
      β (Equiv.swap a b * σ) = lam * α (Equiv.swap a b * σ) := by
  obtain ⟨U, _hTU, hisolσ, hisolSwap, hcard⟩ := exists_common_isolating_swap σ a b
  have hUcard : U.card < d := pair_cover_card_lt hd hsource hcard
  obtain ⟨lam, hlam⟩ := hP U hUcard
  refine ⟨lam, ?_, ?_⟩
  · have h := hlam σ
    rw [partSum_of_singleton β hisolσ, partSum_of_singleton α hisolσ] at h
    exact h
  · have h := hlam (Equiv.swap a b * σ)
    rw [partSum_of_singleton β hisolSwap, partSum_of_singleton α hisolSwap] at h
    exact h

/-- Specializing the pair theorem to the trivial transposition gives a
pointwise scalar relation for every coefficient. -/
theorem exists_scalar_apply_of_partitionProp_source
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) (σ : Equiv.Perm (Fin m)) :
    ∃ lam : F, β σ = lam * α σ := by
  classical
  by_cases hm : m = 0
  · subst m
    obtain ⟨lam, hlam⟩ := partitionProp_of_lt (d := d)
      (lt_of_lt_of_le (by norm_num : 0 < 2) hd) hP
    refine ⟨lam, ?_⟩
    have h := congrFun hlam σ
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact h
  · let a : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    obtain ⟨lam, hσ, _⟩ := exists_pair_scalar_of_partitionProp_source
      hd hsource hP σ a a
    exact ⟨lam, hσ⟩

/-- Support inclusion is unconditional in the source range. -/
theorem support_subset_of_partitionProp_source
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) {σ : Equiv.Perm (Fin m)}
    (hσ : α σ = 0) : β σ = 0 := by
  obtain ⟨lam, hlam⟩ := exists_scalar_apply_of_partitionProp_source hd hsource hP σ
  rw [hσ, mul_zero] at hlam
  exact hlam

/-- One oriented edge of the coefficient-support graph: the target is obtained
by a label transposition and both endpoint coefficients are nonzero. -/
def SupportStep (α : Equiv.Perm (Fin m) → F)
    (σ τ : Equiv.Perm (Fin m)) : Prop :=
  ∃ a b : Fin m, τ = Equiv.swap a b * σ ∧ α σ ≠ 0 ∧ α τ ≠ 0

/-- Connectivity of the nonzero-coefficient support under all label
transpositions. -/
def SupportConnected (α : Equiv.Perm (Fin m) → F) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin m), α σ ≠ 0 → α τ ≠ 0 →
    Relation.ReflTransGen (SupportStep α) σ τ

/-- The initial scalar propagates along a support path.  At each edge the pair
theorem supplies a common scalar; nonvanishing at the source identifies it
with the scalar already propagated. -/
lemma scalar_apply_of_supportPath
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) {σ τ : Equiv.Perm (Fin m)}
    (hpath : Relation.ReflTransGen (SupportStep α) σ τ)
    {lam : F} (hσ : α σ ≠ 0) (hstart : β σ = lam * α σ) :
    β τ = lam * α τ := by
  revert hσ hstart
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro _hσ hstart
      exact hstart
  | @head ρ η hρη htail ih =>
      intro _hρ hstart
      rcases hρη with ⟨a, b, rfl, hρ, hη⟩
      obtain ⟨mu, hρmu, hηmu⟩ :=
        exists_pair_scalar_of_partitionProp_source hd hsource hP ρ a b
      have hmu : mu = lam := by
        apply mul_right_cancel₀ hρ
        rw [← hρmu, ← hstart]
      apply ih hη
      rw [← hmu]
      exact hηmu

/-- Connected support closes global proportionality unconditionally from
`PartitionProp` in the source range.  Zero coefficients are handled by the
proved support-inclusion theorem. -/
theorem exists_smul_of_supportConnected_source
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) (hconn : SupportConnected α) :
    ∃ lam : F, β = lam • α := by
  by_cases hα : α = 0
  · subst α
    refine ⟨0, ?_⟩
    funext σ
    have hβ := support_subset_of_partitionProp_source hd hsource hP (σ := σ) rfl
    rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero]
    exact hβ
  · have hnonzero : ∃ σ : Equiv.Perm (Fin m), α σ ≠ 0 := by
      by_contra hn
      apply hα
      funext σ
      by_contra hσ
      exact hn ⟨σ, hσ⟩
    obtain ⟨σ₀, hσ₀⟩ := hnonzero
    obtain ⟨lam, hlam⟩ := exists_scalar_apply_of_partitionProp_source hd hsource hP σ₀
    refine ⟨lam, ?_⟩
    funext σ
    by_cases hσ : α σ = 0
    · have hβ := support_subset_of_partitionProp_source hd hsource hP hσ
      rw [Pi.smul_apply, smul_eq_mul, hσ, hβ, mul_zero]
    · have hpath : Relation.ReflTransGen (SupportStep α) σ₀ σ :=
        hconn σ₀ σ hσ₀ hσ
      have hβ := scalar_apply_of_supportPath hd hsource hP hpath hσ₀ hlam
      rw [Pi.smul_apply, smul_eq_mul]
      exact hβ

/-- Direct zero-locus form of the connected-support closure.  The staircase
pencil supplies `PartitionProp`; no additional matrix evaluation is needed. -/
theorem exists_smul_of_zeroLocus_of_supportConnected
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hconn : SupportConnected f) : ∃ lam : F, g = lam • f := by
  exact exists_smul_of_supportConnected_source hd hsource
    (Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ) hconn

end Zpd.PaperM2.TranspositionSync
