import Research.Zpd.PaperNullstellensatzM2SingletonCover

/-!
# Parity covers and a small-detected-set synchronization criterion

For a word `σ`, a label set `U` isolates `σ` whenever every adjacent pair of
positions has an endpoint whose label lies in `U`.  The even and odd position
labels give two such covers.  Their union with an arbitrary detected set `T`
proves that some isolating superset of `T` has cardinality at most
`(m + T.card) / 2`.  If this bound is below `d`, all partition constants sync
to the constant at `T`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m u d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- `U` meets every adjacent pair of positions in the word `σ`. -/
def PositionCover (σ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) : Prop :=
  ∀ (i : Fin m) (hi : i.val + 1 < m),
    σ i ∈ U ∨ σ (⟨i.val + 1, hi⟩ : Fin m) ∈ U

/-- A position cover gives an isolating staircase partition.  Outside `U`,
the next position after any label is again in `U`; hence the ordered-gap
counter is injective outside `U`. -/
lemma isolates_of_positionCover {σ : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    (hcover : PositionCover σ U) : Isolates U σ := by
  have strict_before : ∀ {j j' : Fin m}, j ∉ U → j' ∉ U →
      (σ.symm j).val < (σ.symm j').val → before U σ j < before U σ j' := by
    intro j j' hj hj' hlt
    let p : Fin m := σ.symm j
    let q : Fin m := σ.symm j'
    have hp : σ p = j := Equiv.apply_symm_apply σ j
    have hq : σ q = j' := Equiv.apply_symm_apply σ j'
    have hpU : σ p ∉ U := by rwa [hp]
    have hqU : σ q ∉ U := by rwa [hq]
    have hsucc : p.val + 1 < q.val := by
      by_contra hn
      have hqeq : q.val = p.val + 1 := by
        dsimp only [p, q] at hlt ⊢
        exact le_antisymm (Nat.le_of_not_gt hn) (Nat.succ_le_of_lt hlt)
      have hpm : p.val + 1 < m := by
        dsimp only [q] at hqeq
        rw [← hqeq]
        exact q.isLt
      rcases hcover p hpm with hpCov | hqCov
      · exact hpU (by simpa only [hp] using hpCov)
      · apply hqU
        rw [hq]
        have hnext : σ (⟨p.val + 1, hpm⟩ : Fin m) = j' := by
          rw [← hq]
          congr 1
          exact Fin.ext hqeq.symm
        rwa [hnext] at hqCov
    let k : Fin m := ⟨p.val + 1, by omega⟩
    have hkU : σ k ∈ U := by
      have hqm : q.val < m := q.isLt
      have hpm : p.val + 1 < m := by omega
      rcases hcover p hpm with hpCov | hkCov
      · exact (hpU (by simpa only [hp] using hpCov)).elim
      · simpa only [k] using hkCov
    apply before_lt_of_between (σ := σ) (U := U) (j := j) (j' := j') k
    · change p.val < k.val
      dsimp only [k]
      exact Nat.lt_succ_self p.val
    · change k.val < q.val
      exact hsucc
    · exact hkU
  intro τ hτ
  symm
  apply sameBlock_eq_of_before_injective hτ
  intro j j' hj hj' heq
  rcases lt_trichotomy (σ.symm j).val (σ.symm j').val with hlt | hpos | hgt
  · exact (Nat.ne_of_lt (strict_before hj hj' hlt) heq).elim
  · exact σ.symm.injective (Fin.ext hpos)
  · exact (Nat.ne_of_gt (strict_before hj' hj hgt) heq).elim

/-- Position `2 * i + 1`, parametrized by `i < m / 2`. -/
def oddPos (m : ℕ) (i : Fin (m / 2)) : Fin m :=
  ⟨2 * i.val + 1, by omega⟩

lemma oddPos_injective (m : ℕ) : Function.Injective (oddPos m) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  dsimp only [oddPos] at hval
  exact Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel hval)

/-- Labels in the odd positions of `σ`. -/
def baseOdd (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.image (fun i : Fin (m / 2) => σ (oddPos m i))

lemma mem_baseOdd {σ : Equiv.Perm (Fin m)} {p : Fin m} :
    σ p ∈ baseOdd σ ↔ p.val % 2 = 1 := by
  constructor
  · intro hp
    obtain ⟨i, _hi, hip⟩ := Finset.mem_image.mp hp
    have hpos : oddPos m i = p := σ.injective hip
    rw [← hpos]
    dsimp only [oddPos]
    rw [Nat.add_mod, Nat.mul_mod]
    rw [Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
  · intro hp
    let i : Fin (m / 2) := ⟨p.val / 2, by omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    apply congrArg σ
    apply Fin.ext
    dsimp only [oddPos, i]
    have h2 : 2 * (p.val / 2) + 1 = p.val / 2 * 2 + p.val % 2 := by
      rw [Nat.mul_comm 2 (p.val / 2), hp]
    rw [h2, Nat.mul_comm (p.val / 2) 2, Nat.div_add_mod p.val 2]

lemma mem_baseOdd_symm {σ : Equiv.Perm (Fin m)} {j : Fin m} :
    j ∈ baseOdd σ ↔ (σ.symm j).val % 2 = 1 := by
  have h := mem_baseOdd (σ := σ) (p := σ.symm j)
  simpa only [Equiv.apply_symm_apply] using h

lemma card_baseOdd (σ : Equiv.Perm (Fin m)) : (baseOdd σ).card = m / 2 := by
  unfold baseOdd
  rw [Finset.card_image_of_injective Finset.univ
    (fun _i _j hij => oddPos_injective m (σ.injective hij))]
  exact Finset.card_univ.trans (Fintype.card_fin _)

lemma positionCover_baseForward (σ : Equiv.Perm (Fin m)) :
    PositionCover σ (baseForward σ) := by
  intro i hi
  rw [mem_baseForward (σ := σ) (p := i),
    mem_baseForward (σ := σ) (p := (⟨i.val + 1, hi⟩ : Fin m))]
  change i.val % 2 = 0 ∨ (i.val + 1) % 2 = 0
  rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
  · exact Or.inl h0
  · right
    rw [Nat.add_mod, h1]

lemma positionCover_baseOdd (σ : Equiv.Perm (Fin m)) :
    PositionCover σ (baseOdd σ) := by
  intro i hi
  rw [mem_baseOdd (σ := σ) (p := i),
    mem_baseOdd (σ := σ) (p := (⟨i.val + 1, hi⟩ : Fin m))]
  change i.val % 2 = 1 ∨ (i.val + 1) % 2 = 1
  rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
  · right
    rw [Nat.add_mod, h0, Nat.zero_add]
  · exact Or.inl h1

/-- The odd-position labels also isolate their reference word. -/
lemma baseOdd_isolates (σ : Equiv.Perm (Fin m)) : Isolates (baseOdd σ) σ :=
  isolates_of_positionCover (positionCover_baseOdd σ)

lemma baseForward_union_baseOdd (σ : Equiv.Perm (Fin m)) :
    baseForward σ ∪ baseOdd σ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rw [mem_baseForward_symm, mem_baseOdd_symm]
  exact Nat.mod_two_eq_zero_or_one (σ.symm j).val

lemma disjoint_baseForward_baseOdd (σ : Equiv.Perm (Fin m)) :
    Disjoint (baseForward σ) (baseOdd σ) := by
  rw [Finset.disjoint_left]
  intro j hjE hjO
  rw [mem_baseForward_symm] at hjE
  rw [mem_baseOdd_symm] at hjO
  rw [hjE] at hjO
  exact Nat.zero_ne_one hjO

/-- Parity covers give an isolating superset of every label set `T`, with the
generic cardinality bound `floor ((m + |T|) / 2)`. -/
lemma exists_isolating_superset_parity (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    ∃ U : Finset (Fin m), T ⊆ U ∧ Isolates U σ ∧ U.card ≤ (m + T.card) / 2 := by
  let E := baseForward σ
  let O := baseOdd σ
  have hEO : E ∪ O = Finset.univ := baseForward_union_baseOdd σ
  have hdisjEO : Disjoint E O := disjoint_baseForward_baseOdd σ
  have hcardE : E.card = (m + 1) / 2 := card_baseForward σ
  have hcardO : O.card = m / 2 := card_baseOdd σ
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
    have hEOcard : E.card + O.card = m := by
      rw [← Finset.card_union_of_disjoint hdisjEO, hEO, Finset.card_univ, Fintype.card_fin]
    have hA : (T ∪ E).card + (T ∪ O).card + T.card =
        (T.card + E.card) + (T.card + O.card) := by
      calc (T ∪ E).card + (T ∪ O).card + T.card
          = (T ∪ E).card + (T ∪ O).card + ((T ∩ E).card + (T ∩ O).card) := by rw [hcardInter]
        _ = ((T ∪ E).card + (T ∩ E).card) + ((T ∪ O).card + (T ∩ O).card) := by ac_rfl
        _ = (T.card + E.card) + (T.card + O.card) := by rw [hE, hO]
    have hB : (T.card + E.card) + (T.card + O.card) = (m + T.card) + T.card := by
      have h : (T.card + E.card) + (T.card + O.card) =
          T.card + T.card + (E.card + O.card) := by ac_rfl
      rw [h, hEOcard]
      ac_rfl
    exact Nat.add_right_cancel (hA.trans hB)
  by_cases hle : (T ∪ E).card ≤ (T ∪ O).card
  · refine ⟨T ∪ E, Finset.subset_union_left, ?_, ?_⟩
    · exact (baseForward_isolates σ).mono Finset.subset_union_right
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [← hcardSum, Nat.mul_comm, Nat.two_mul]
      exact Nat.add_le_add_left hle (T ∪ E).card
  · refine ⟨T ∪ O, Finset.subset_union_left, ?_, ?_⟩
    · exact (baseOdd_isolates σ).mono Finset.subset_union_right
    · have hle' : (T ∪ O).card ≤ (T ∪ E).card := le_of_not_ge hle
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [← hcardSum, Nat.mul_comm, Nat.two_mul]
      exact Nat.add_le_add_right hle' (T ∪ O).card

/-- One detected set whose isolating supersets are all allowed synchronizes
all partition constants.  No active-connectivity hypothesis is needed. -/
theorem exists_smul_of_detected_of_isolating_superset_cover
    {T : Finset (Fin m)} (hTcard : T.card < d) (hTdet : Detected α T)
    (hP : PartitionProp α β d)
    (hcover : ∀ σ : Equiv.Perm (Fin m), ∃ U : Finset (Fin m),
      T ⊆ U ∧ Isolates U σ ∧ U.card < d) :
    ∃ lam : F, β = lam • α := by
  obtain ⟨lamT, hT⟩ := hP T hTcard
  obtain ⟨σ₀, hσ₀⟩ := hTdet
  refine ⟨lamT, ?_⟩
  funext σ
  obtain ⟨U, hTU, hUisol, hUcard⟩ := hcover σ
  obtain ⟨lamU, hU⟩ := hP U hUcard
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU σ₀ hσ₀
  have h := hU σ
  rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at h
  rw [← hlam] at h
  simpa only [Pi.smul_apply, smul_eq_mul] using h

/-- The parity bound gives a purely arithmetic sufficient condition for global
proportionality from one detected set. -/
theorem exists_smul_of_detected_of_parity_bound {T : Finset (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hcard : (m + T.card) / 2 < d) : ∃ lam : F, β = lam • α := by
  have hTm : T.card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ T))
  have hTcard : T.card < d := by omega
  apply exists_smul_of_detected_of_isolating_superset_cover hTcard hTdet hP
  intro σ
  obtain ⟨U, hTU, hUisol, hUcard⟩ := exists_isolating_superset_parity σ T
  exact ⟨U, hTU, hUisol, lt_of_le_of_lt hUcard hcard⟩

/-- The division-free form of the parity criterion: `m + |T| < 2d`. -/
theorem exists_smul_of_detected_of_two_mul_bound {T : Finset (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hcard : m + T.card < 2 * d) : ∃ lam : F, β = lam • α := by
  apply exists_smul_of_detected_of_parity_bound hP hTdet
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), Nat.mul_comm d 2]
  exact hcard

/-- At the even minimal boundary `m = 2q`, `d = q + 2`, every detected set of
size at most three synchronizes the partition constants. -/
theorem exists_smul_of_detected_even_boundary_of_card_le_three
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hP : PartitionProp α β (q + 2)) (hTdet : Detected α T)
    (hT : T.card ≤ 3) : ∃ lam : F, β = lam • α := by
  apply exists_smul_of_detected_of_parity_bound hP hTdet
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  have hle : 2 * q + T.card ≤ 2 * q + 3 := Nat.add_le_add_left hT (2 * q)
  have hlt : 2 * q + 3 < 2 * q + 4 := Nat.lt_succ_self _
  have heq : (q + 2) * 2 = 2 * q + 4 := by ring
  rw [heq]
  exact Nat.lt_of_le_of_lt hle hlt

/-- At the odd minimal boundary `m = 2q + 1`, `d = q + 3`, the same argument
closes every detected set of size at most four. -/
theorem exists_smul_of_detected_odd_boundary_of_card_le_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q + 1)) → F} {T : Finset (Fin (2 * q + 1))}
    (hP : PartitionProp α β (q + 3)) (hTdet : Detected α T)
    (hT : T.card ≤ 4) : ∃ lam : F, β = lam • α := by
  apply exists_smul_of_detected_of_parity_bound hP hTdet
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  have hle : 2 * q + 1 + T.card ≤ 2 * q + 1 + 4 := Nat.add_le_add_left hT (2 * q + 1)
  have hlt : 2 * q + 1 + 4 < 2 * q + 1 + 5 := Nat.lt_succ_self _
  have heq : (q + 3) * 2 = 2 * q + 1 + 5 := by ring
  rw [heq]
  exact Nat.lt_of_le_of_lt hle hlt

end Zpd.PaperM2.PartitionKernel
