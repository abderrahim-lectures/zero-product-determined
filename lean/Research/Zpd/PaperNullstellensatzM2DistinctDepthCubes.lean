import Research.Zpd.PaperNullstellensatzM2CubeBlockSign
import Research.Zpd.PaperNullstellensatzM2SupportEquality
import Research.Zpd.PaperNullstellensatzM2EvenBoundaryEquivalence

/-!
# Cube combinations whose depths are pairwise distinct

A covered cube has exactly `2 ^ l.length` staircase block keys, and its block
sum is nonzero at each of them.  Suppose a scalar combination of covered cubes
cancels in every block.  If `j` is the unique deepest cube, every key of `j`
must also occur in a shallower cube.  Pairwise distinct depths bound the total
number of keys of all shallower cubes by `2 ^ l_j.length - 1`, a contradiction.
Thus complete cancellation is impossible.

Consequently detection of a combination with pairwise distinct cube depths is
exactly the union of the constituent matching-cover families.  The canonical
arbitrary-matching connectivity theorem then applies for every field and all
nonzero scalar coefficients.  Equal-depth combinations are not addressed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DistinctDepthCubes

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.SupportEquality

variable {m : ℕ} {F : Type*} [Field F]

/-- The canonical staircase block key of a word at a retained set. -/
noncomputable def blockKey (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Fin m → ℕ :=
  fun j => before U σ j

/-- The finite image of a cube's support under the staircase block key. -/
noncomputable def cubeBlockKeys (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) : Finset (Fin m → ℕ) :=
  (wordSupport (cubeVec (F := F) l w)).image (blockKey U)

/-- A covered cube has exactly `2 ^ l.length` distinct block keys. -/
lemma card_cubeBlockKeys {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U) :
    (cubeBlockKeys (F := F) l w U).card = 2 ^ l.length := by
  unfold cubeBlockKeys
  calc
    ((wordSupport (cubeVec (F := F) l w)).image (blockKey U)).card =
        (wordSupport (cubeVec (F := F) l w)).card := by
      apply Finset.card_image_of_injOn
      intro σ hσ τ hτ heq
      have hσne : cubeVec (F := F) l w σ ≠ 0 := mem_wordSupport.mp hσ
      have hτne : cubeVec (F := F) l w τ ≠ 0 := mem_wordSupport.mp hτ
      have hsame : SameBlock U σ τ := by
        apply sameBlock_iff_blockKey.mpr
        exact heq
      exact (cubeVec_support_eq_of_sameBlock_of_support
        hl w σ τ hσne hτne U hcover hsame).symm
    _ = 2 ^ l.length := card_wordSupport_cubeVec l hl w

/-- A nonzero block sum has a nonzero coefficient in that same block. -/
lemma exists_support_of_partSum_ne_zero {α : Equiv.Perm (Fin m) → F}
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (h : partSum α U σ ≠ 0) :
    ∃ τ : Equiv.Perm (Fin m), SameBlock U σ τ ∧ α τ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold partSum
  apply Finset.sum_eq_zero
  intro τ hτ
  exact hn τ (Finset.mem_filter.mp hτ).2

/-- Outside its block-key image, a covered cube has zero block sum. -/
lemma partSum_cubeVec_eq_zero_of_notMem_cubeBlockKeys
    {l : List (Edge m)} (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U)
    (hnot : blockKey U σ ∉ cubeBlockKeys (F := F) l w U) :
    partSum (cubeVec (F := F) l w) U σ = 0 := by
  by_contra hne
  obtain ⟨τ, hblock, hτ⟩ := exists_support_of_partSum_ne_zero hne
  apply hnot
  unfold cubeBlockKeys
  apply Finset.mem_image.mpr
  refine ⟨τ, mem_wordSupport.mpr hτ, ?_⟩
  exact (sameBlock_iff_blockKey.mp hblock).symm

/-- Every key in a covered cube's image supplies a nonzero block sum. -/
lemma exists_partSum_ne_zero_of_mem_cubeBlockKeys
    {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U)
    {k : Fin m → ℕ} (hk : k ∈ cubeBlockKeys (F := F) l w U) :
    ∃ σ : Equiv.Perm (Fin m), blockKey U σ = k ∧
      partSum (cubeVec (F := F) l w) U σ ≠ 0 := by
  unfold cubeBlockKeys at hk
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
  refine ⟨σ, rfl, ?_⟩
  have hσne : cubeVec (F := F) l w σ ≠ 0 := mem_wordSupport.mp hσ
  rw [partSum_cubeVec_eq_apply_of_support hl w σ U hcover hσne]
  exact hσne

/-- A finite scalar combination of disjoint-edge cubes on one index set. -/
noncomputable def cubeCombination {ι : Type*} (s : Finset ι)
    (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m)) (a : ι → F) :
    Equiv.Perm (Fin m) → F :=
  ∑ i ∈ s, a i • cubeVec (F := F) (l i) (w i)

/-- Block sums distribute over a finite cube combination and its scalars. -/
lemma partSum_cubeCombination {ι : Type*} (s : Finset ι)
    (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m)) (a : ι → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (cubeCombination s l w a) U σ =
      ∑ i ∈ s, a i * partSum (cubeVec (F := F) (l i) (w i)) U σ := by
  unfold cubeCombination
  rw [partSum_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  exact partSum_smul (a i) (cubeVec (F := F) (l i) (w i)) U σ

/-- Complete cancellation forces every key of a selected covered cube to occur
in another covered cube.  No depth hypothesis is needed for this inclusion. -/
lemma cubeBlockKeys_subset_biUnion_erase_of_not_detected {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m))
    (a : ι → F) (hl : ∀ i ∈ s, DisjointEdges (l i))
    (ha : ∀ i ∈ s, a i ≠ 0) {j : ι} (hj : j ∈ s) (U : Finset (Fin m))
    (hcover : ∀ i ∈ s, EdgeCover (l i) (w i) U)
    (hdet : ¬ Detected (cubeCombination s l w a) U) :
    cubeBlockKeys (F := F) (l j) (w j) U ⊆
      (s.erase j).biUnion (fun i => cubeBlockKeys (F := F) (l i) (w i) U) := by
  intro k hk
  obtain ⟨σ, rfl, hpartj⟩ := exists_partSum_ne_zero_of_mem_cubeBlockKeys
    (hl j hj) (w j) U (hcover j hj) hk
  have hzero : partSum (cubeCombination s l w a) U σ = 0 := by
    by_contra hne
    exact hdet ⟨σ, hne⟩
  by_contra hnot
  have hnotmem : ∀ i ∈ s.erase j,
      blockKey U σ ∉ cubeBlockKeys (F := F) (l i) (w i) U := by
    intro i hi hmem
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩
  have hsum : partSum (cubeCombination s l w a) U σ =
      a j * partSum (cubeVec (F := F) (l j) (w j)) U σ := by
    rw [partSum_cubeCombination]
    apply Finset.sum_eq_single j
    · intro i hi hij
      have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      rw [partSum_cubeVec_eq_zero_of_notMem_cubeBlockKeys
        (hl i hi) (w i) σ U (hcover i hi) (hnotmem i hi'), mul_zero]
    · intro hnotj
      exact (hnotj hj).elim
  rw [hsum] at hzero
  exact (mul_ne_zero (ha j hj) hpartj) hzero

/-- The initial geometric sum is one less than the next power of two. -/
lemma sum_range_two_pow_add_one (L : ℕ) :
    (∑ k ∈ Finset.range L, 2 ^ k) + 1 = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have hstep : (∑ k ∈ Finset.range L, 2 ^ k) + 2 ^ L + 1 =
          2 ^ L * 2 := by omega
      exact hstep

/-- The sum of all lower powers of two is strictly below the next power. -/
lemma sum_range_two_pow_lt (L : ℕ) :
    (∑ k ∈ Finset.range L, 2 ^ k) < 2 ^ L := by
  have hsum := sum_range_two_pow_add_one L
  have hpos : 0 < 2 ^ L := pow_pos (by omega) L
  have hlt : (∑ k ∈ Finset.range L, 2 ^ k) < 2 ^ L := by omega
  exact hlt

/-- Distinct depths below a selected maximum have total key count strictly
below the selected cube's number of keys. -/
lemma sum_two_pow_erase_lt_of_length_lt {ι : Type*} {s : Finset ι}
    {len : ι → ℕ} {j : ι}
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, len i = len k → i = k)
    (hmax : ∀ i ∈ s, i ≠ j → len i < len j) :
    (∑ i ∈ s.erase j, 2 ^ len i) < 2 ^ len j := by
  have hinj : Set.InjOn len (s.erase j) := by
    intro i hi k hk hik
    exact hdepth i (Finset.mem_erase.mp hi).2 k (Finset.mem_erase.mp hk).2 hik
  have himage : (∑ k ∈ (s.erase j).image len, 2 ^ k) =
      ∑ i ∈ s.erase j, 2 ^ len i := Finset.sum_image hinj
  rw [← himage]
  have hsub : (s.erase j).image len ⊆ Finset.range (len j) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    exact hmax i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
  calc
    (∑ k ∈ (s.erase j).image len, 2 ^ k) ≤
        ∑ k ∈ Finset.range (len j), 2 ^ k :=
      Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ len j := sum_range_two_pow_lt (len j)

/-- A unique strictly deepest covered cube cannot cancel against all shallower
cubes, because its block-key image is too large to be covered by theirs. -/
lemma detected_cubeCombination_of_length_lt {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m))
    (a : ι → F) (hl : ∀ i ∈ s, DisjointEdges (l i))
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    {j : ι} (hj : j ∈ s)
    (hmax : ∀ i ∈ s, i ≠ j → (l i).length < (l j).length)
    (U : Finset (Fin m)) (hcover : ∀ i ∈ s, EdgeCover (l i) (w i) U) :
    Detected (cubeCombination s l w a) U := by
  by_contra hdet
  have hsub := cubeBlockKeys_subset_biUnion_erase_of_not_detected
    s l w a hl ha hj U hcover hdet
  have hcard₁ := Finset.card_le_card hsub
  have hcard₂ := Finset.card_biUnion_le (s := s.erase j)
    (t := fun i => cubeBlockKeys (F := F) (l i) (w i) U)
  have hcards : (∑ i ∈ s.erase j,
      (cubeBlockKeys (F := F) (l i) (w i) U).card) =
      ∑ i ∈ s.erase j, 2 ^ (l i).length := by
    apply Finset.sum_congr rfl
    intro i hi
    exact card_cubeBlockKeys (hl i (Finset.mem_erase.mp hi).2)
      (w i) U (hcover i (Finset.mem_erase.mp hi).2)
  have hle : 2 ^ (l j).length ≤ ∑ i ∈ s.erase j, 2 ^ (l i).length := by
    rw [← card_cubeBlockKeys (F := F) (hl j hj) (w j) U (hcover j hj)]
    calc
      (cubeBlockKeys (F := F) (l j) (w j) U).card ≤
          ((s.erase j).biUnion
            (fun i => cubeBlockKeys (F := F) (l i) (w i) U)).card := hcard₁
      _ ≤ ∑ i ∈ s.erase j,
          (cubeBlockKeys (F := F) (l i) (w i) U).card := hcard₂
      _ = ∑ i ∈ s.erase j, 2 ^ (l i).length := hcards
  have hlt := sum_two_pow_erase_lt_of_length_lt
    (s := s) (len := fun i => (l i).length) (j := j) hdepth hmax
  exact (Nat.not_le_of_gt hlt) hle

/-- Detection of a pairwise-distinct-depth cube combination is exactly the
union of the constituent cube detection families. -/
theorem detected_cubeCombination_iff {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m))
    (a : ι → F) (hl : ∀ i ∈ s, DisjointEdges (l i))
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    (U : Finset (Fin m)) :
    Detected (cubeCombination s l w a) U ↔
      ∃ i ∈ s, Detected (cubeVec (F := F) (l i) (w i)) U := by
  constructor
  · intro hdet
    by_contra hno
    push Not at hno
    obtain ⟨σ, hσ⟩ := hdet
    apply hσ
    rw [partSum_cubeCombination]
    apply Finset.sum_eq_zero
    intro i hi
    have hzero : partSum (cubeVec (F := F) (l i) (w i)) U σ = 0 := by
      by_contra hne
      exact hno i hi ⟨σ, hne⟩
    rw [hzero, mul_zero]
  · rintro ⟨i, hi, hdeti⟩
    let I : Finset ι := s.filter (fun k => Detected (cubeVec (F := F) (l k) (w k)) U)
    have hI : I.Nonempty := by
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdeti⟩⟩
    obtain ⟨j, hjI, hjmax⟩ := Finset.exists_max_image I (fun k => (l k).length) hI
    have hcover : ∀ k ∈ I, EdgeCover (l k) (w k) U := by
      intro k hk
      exact (detected_cubeVec_iff_edgeCover (l k) (hl k (Finset.mem_filter.mp hk).1)
        (w k) U).mp (Finset.mem_filter.mp hk).2
    have hmax : ∀ k ∈ I, k ≠ j → (l k).length < (l j).length := by
      intro k hk hkj
      have hle := hjmax k hk
      have hne : (l k).length ≠ (l j).length := by
        intro heq
        apply hkj
        exact hdepth k (Finset.mem_filter.mp hk).1 j (Finset.mem_filter.mp hjI).1 heq
      exact lt_of_le_of_ne hle hne
    have hsubdet : Detected (cubeCombination I l w a) U := by
      apply detected_cubeCombination_of_length_lt I l w a
      · intro k hk
        exact hl k (Finset.mem_filter.mp hk).1
      · intro k hk
        exact ha k (Finset.mem_filter.mp hk).1
      · intro k hk r hr
        exact hdepth k (Finset.mem_filter.mp hk).1 r (Finset.mem_filter.mp hr).1
      · exact hjI
      · exact hmax
      · exact hcover
    obtain ⟨σ, hσ⟩ := hsubdet
    refine ⟨σ, ?_⟩
    rw [partSum_cubeCombination] at hσ ⊢
    have hsum : (∑ k ∈ I, a k * partSum (cubeVec (F := F) (l k) (w k)) U σ) =
        ∑ k ∈ s, a k * partSum (cubeVec (F := F) (l k) (w k)) U σ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hkS hkI
      have hnotdet : ¬ Detected (cubeVec (F := F) (l k) (w k)) U := by
        intro hd
        exact hkI (Finset.mem_filter.mpr ⟨hkS, hd⟩)
      have hzero : partSum (cubeVec (F := F) (l k) (w k)) U σ = 0 := by
        by_contra hne
        exact hnotdet ⟨σ, hne⟩
      rw [hzero, mul_zero]
    rw [← hsum]
    exact hσ

/-- Pairwise distinct depths give middle connectivity for all nonzero
coefficients, including complete-sign exceptional coefficients. -/
theorem middleConnected_cubeCombination {q : ℕ} {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge (2 * q)))
    (w : ι → Equiv.Perm (Fin (2 * q))) (a : ι → F)
    (hl : ∀ i ∈ s, DisjointEdges (l i)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k) :
    MiddleConnected (cubeCombination s l w a) q (q + 1) := by
  let Ms : Finset (Finset (Finset (Fin (2 * q)))) :=
    s.image (fun i => cubePairs (l i) (w i))
  apply middleConnected_of_pairMatchingFamilyDetected (Ms := Ms)
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    exact pairMatching_cubePairs (hl i hi) (w i)
  · intro U
    rw [detected_cubeCombination_iff s l w a hl ha hdepth U]
    constructor
    · rintro ⟨i, hi, hdet⟩
      refine ⟨cubePairs (l i) (w i), Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      exact (matchingDetected_cubeVec (hl i hi) (w i) U).mp hdet
    · rintro ⟨P, hP, hcover⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
      refine ⟨i, hi, ?_⟩
      exact (matchingDetected_cubeVec (hl i hi) (w i) U).mpr hcover

/-- A combination of positive-depth cubes has total coefficient sum zero. -/
theorem sum_cubeCombination_eq_zero {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge m)) (w : ι → Equiv.Perm (Fin m))
    (a : ι → F) (hl : ∀ i ∈ s, DisjointEdges (l i))
    (hpos : ∀ i ∈ s, 0 < (l i).length) :
    (∑ σ : Equiv.Perm (Fin m), cubeCombination s l w a σ) = 0 := by
  rw [← Zpd.PaperM2.StaircasePencil.partSum_empty
    (cubeCombination s l w a) (1 : Equiv.Perm (Fin m)), partSum_cubeCombination]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Zpd.PaperM2.StaircasePencil.partSum_empty,
    sum_cubeVec_eq_zero_of_length_pos (hl i hi) (w i) (hpos i hi), mul_zero]

/-- The first open even boundary has a general distinct-depth subclass: every
positive-depth, pairwise-distinct-depth cube family on ten labels is zero-total
and has connected detected middle graph. -/
theorem zeroTotal_and_middleConnected_ten {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge 10))
    (w : ι → Equiv.Perm (Fin 10)) (a : ι → F)
    (hl : ∀ i ∈ s, DisjointEdges (l i)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    (hpos : ∀ i ∈ s, 0 < (l i).length) :
    (∑ σ : Equiv.Perm (Fin 10), cubeCombination s l w a σ) = 0 ∧
      MiddleConnected (cubeCombination s l w a) 5 6 := by
  have hsum := sum_cubeCombination_eq_zero s l w a hl hpos
  have hmid := middleConnected_cubeCombination (q := 5) s l w a hl ha hdepth
  exact ⟨hsum, hmid⟩

/-- Source-range proportionality at `(d,m) = (7,10)` for every right-hand
vector paired with a pairwise-distinct-depth cube combination. -/
theorem exists_smul_of_partitionProp_ten {ι : Type*}
    (s : Finset ι) (l : ι → List (Edge 10))
    (w : ι → Equiv.Perm (Fin 10)) (a : ι → F)
    (hl : ∀ i ∈ s, DisjointEdges (l i)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    (β : Equiv.Perm (Fin 10) → F)
    (hP : PartitionProp (cubeCombination s l w a) β 7) :
    ∃ lam : F, β = lam • cubeCombination s l w a := by
  have hmid := middleConnected_cubeCombination (q := 5) s l w a hl ha hdepth
  have hactive : ActiveConnected (cubeCombination s l w a) 6 :=
    activeConnected_of_middleConnected_even (q := 5) (by omega) hmid
  have hcover : SingletonCover 10 6 :=
    singletonCover_source (d := 7) (by omega) (by omega) (by omega)
  exact exists_smul_of_activeConnected (d := 7) (by omega) hcover hactive hP

end Zpd.PaperM2.DistinctDepthCubes
