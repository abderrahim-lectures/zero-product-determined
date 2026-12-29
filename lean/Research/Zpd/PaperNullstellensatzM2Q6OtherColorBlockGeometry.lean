import Research.Zpd.PaperNullstellensatzM2Q6TripartiteColorGeometry
import Research.Zpd.PaperNullstellensatzM2MixedDepthCubes

/-!
# Exact other-colored block geometry at `q = 6`

P148 proves the root-gap normal form `(1,2,2,2,1)` for every source-supported
word. This module classifies the possible *other-colored* words in a fixed
root staircase block. Parity of the root and second non-root gaps, together
with the first non-root root-gap normal form, leaves exactly sixteen patterns.
The sixteen root-gap vectors are distinct. Swapping the two non-root colors
gives the matching classification for the third color.

At the permutation level, a nonzero root block with no root-colored support
word must contain support words of both other colors. Their color patterns
are the uniquely paired entries for the block's gap type. This is exact
incidence geometry, not a proof that their coefficients cannot cancel.
-/

open scoped BigOperators

namespace Zpd.PaperM2.Q6OtherColorBlockGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry

/-- The list form of the P148 root-gap normal form. -/
def RootGapNormalList (w : List (Fin 3)) (r : Fin 3) : Prop :=
  colorGapsList w r = [1, 2, 2, 2, 1]

/-- Admissibility of a color-one word in a root-zero staircase block.
The first two parity conditions are the twin-residual conditions; the last
condition is P148's normal form with color one regarded as the root. -/
def OtherColorVList (w : List (Fin 3)) : Prop :=
  w.length = 12 ∧ BalancedColorList w ∧
    EvenColorGapsList w 0 ∧ EvenColorGapsList w 2 ∧ RootGapNormalList w 1

/-- The sixteen admissible color-one patterns, keyed by their root-zero gap
vector. There is exactly one pattern for each displayed gap vector. -/
def otherColorVTable : List (List ℕ × List (Fin 3)) :=
  [  ([0, 2, 2, 2, 2], [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]),
  ([0, 2, 2, 4, 0], [0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 1, 0]),
  ([0, 2, 4, 0, 2], [0, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 2]),
  ([0, 2, 4, 2, 0], [0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0]),
  ([0, 4, 0, 2, 2], [0, 1, 2, 2, 1, 0, 0, 1, 2, 0, 1, 2]),
  ([0, 4, 0, 4, 0], [0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0]),
  ([0, 4, 2, 0, 2], [0, 1, 2, 2, 1, 0, 2, 1, 0, 0, 1, 2]),
  ([0, 4, 2, 2, 0], [0, 1, 2, 2, 1, 0, 2, 1, 0, 2, 1, 0]),
  ([2, 0, 2, 2, 2], [2, 1, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2]),
  ([2, 0, 2, 4, 0], [2, 1, 0, 0, 1, 2, 0, 1, 2, 2, 1, 0]),
  ([2, 0, 4, 0, 2], [2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2]),
  ([2, 0, 4, 2, 0], [2, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 0]),
  ([2, 2, 0, 2, 2], [2, 1, 0, 2, 1, 0, 0, 1, 2, 0, 1, 2]),
  ([2, 2, 0, 4, 0], [2, 1, 0, 2, 1, 0, 0, 1, 2, 2, 1, 0]),
  ([2, 2, 2, 0, 2], [2, 1, 0, 2, 1, 0, 2, 1, 0, 0, 1, 2]),
  ([2, 2, 2, 2, 0], [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0])]

/-- Concrete decision procedure for color-one admissibility. -/
instance decidableOtherColorVList (w : List (Fin 3)) :
    Decidable (OtherColorVList w) := by
  unfold OtherColorVList RootGapNormalList BalancedColorList EvenColorGapsList
  infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `000`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_000 :
    ∀ xs ∈ balancedWords 9 1 4 4,
      OtherColorVList (0 :: 0 :: 0 :: xs) →
      (colorGapsList (0 :: 0 :: 0 :: xs) 0, 0 :: 0 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `001`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_001 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      OtherColorVList (0 :: 0 :: 1 :: xs) →
      (colorGapsList (0 :: 0 :: 1 :: xs) 0, 0 :: 0 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `002`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_002 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      OtherColorVList (0 :: 0 :: 2 :: xs) →
      (colorGapsList (0 :: 0 :: 2 :: xs) 0, 0 :: 0 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `010`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_010 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      OtherColorVList (0 :: 1 :: 0 :: xs) →
      (colorGapsList (0 :: 1 :: 0 :: xs) 0, 0 :: 1 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `011`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_011 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      OtherColorVList (0 :: 1 :: 1 :: xs) →
      (colorGapsList (0 :: 1 :: 1 :: xs) 0, 0 :: 1 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `012`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_012 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (0 :: 1 :: 2 :: xs) →
      (colorGapsList (0 :: 1 :: 2 :: xs) 0, 0 :: 1 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `020`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_020 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      OtherColorVList (0 :: 2 :: 0 :: xs) →
      (colorGapsList (0 :: 2 :: 0 :: xs) 0, 0 :: 2 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `021`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_021 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (0 :: 2 :: 1 :: xs) →
      (colorGapsList (0 :: 2 :: 1 :: xs) 0, 0 :: 2 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `022`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_022 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      OtherColorVList (0 :: 2 :: 2 :: xs) →
      (colorGapsList (0 :: 2 :: 2 :: xs) 0, 0 :: 2 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `100`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_100 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      OtherColorVList (1 :: 0 :: 0 :: xs) →
      (colorGapsList (1 :: 0 :: 0 :: xs) 0, 1 :: 0 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `101`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_101 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      OtherColorVList (1 :: 0 :: 1 :: xs) →
      (colorGapsList (1 :: 0 :: 1 :: xs) 0, 1 :: 0 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `102`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_102 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (1 :: 0 :: 2 :: xs) →
      (colorGapsList (1 :: 0 :: 2 :: xs) 0, 1 :: 0 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `110`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_110 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      OtherColorVList (1 :: 1 :: 0 :: xs) →
      (colorGapsList (1 :: 1 :: 0 :: xs) 0, 1 :: 1 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `111`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_111 :
    ∀ xs ∈ balancedWords 9 4 1 4,
      OtherColorVList (1 :: 1 :: 1 :: xs) →
      (colorGapsList (1 :: 1 :: 1 :: xs) 0, 1 :: 1 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `112`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_112 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      OtherColorVList (1 :: 1 :: 2 :: xs) →
      (colorGapsList (1 :: 1 :: 2 :: xs) 0, 1 :: 1 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `120`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_120 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (1 :: 2 :: 0 :: xs) →
      (colorGapsList (1 :: 2 :: 0 :: xs) 0, 1 :: 2 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `121`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_121 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      OtherColorVList (1 :: 2 :: 1 :: xs) →
      (colorGapsList (1 :: 2 :: 1 :: xs) 0, 1 :: 2 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `122`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_122 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      OtherColorVList (1 :: 2 :: 2 :: xs) →
      (colorGapsList (1 :: 2 :: 2 :: xs) 0, 1 :: 2 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `200`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_200 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      OtherColorVList (2 :: 0 :: 0 :: xs) →
      (colorGapsList (2 :: 0 :: 0 :: xs) 0, 2 :: 0 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `201`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_201 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (2 :: 0 :: 1 :: xs) →
      (colorGapsList (2 :: 0 :: 1 :: xs) 0, 2 :: 0 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `202`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_202 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      OtherColorVList (2 :: 0 :: 2 :: xs) →
      (colorGapsList (2 :: 0 :: 2 :: xs) 0, 2 :: 0 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `210`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_210 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      OtherColorVList (2 :: 1 :: 0 :: xs) →
      (colorGapsList (2 :: 1 :: 0 :: xs) 0, 2 :: 1 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `211`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_211 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      OtherColorVList (2 :: 1 :: 1 :: xs) →
      (colorGapsList (2 :: 1 :: 1 :: xs) 0, 2 :: 1 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `212`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_212 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      OtherColorVList (2 :: 1 :: 2 :: xs) →
      (colorGapsList (2 :: 1 :: 2 :: xs) 0, 2 :: 1 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `220`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_220 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      OtherColorVList (2 :: 2 :: 0 :: xs) →
      (colorGapsList (2 :: 2 :: 0 :: xs) 0, 2 :: 2 :: 0 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `221`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_221 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      OtherColorVList (2 :: 2 :: 1 :: xs) →
      (colorGapsList (2 :: 2 :: 1 :: xs) 0, 2 :: 2 :: 1 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `222`: every admissible suffix
selects the unique table entry for its root-zero gap vector. -/
theorem vCertificate_222 :
    ∀ xs ∈ balancedWords 9 4 4 1,
      OtherColorVList (2 :: 2 :: 2 :: xs) →
      (colorGapsList (2 :: 2 :: 2 :: xs) 0, 2 :: 2 :: 2 :: xs) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

set_option linter.unusedTactic false in
/-- **Exact sixteen-pattern classification.** An admissible color-one word
and its root-zero gap vector form one entry of `otherColorVTable`. -/
theorem mem_otherColorVTable_of_otherColorVList (w : List (Fin 3))
    (hw : OtherColorVList w) :
    (colorGapsList w 0, w) ∈ otherColorVTable := by
  obtain ⟨hlen, hbal, heven0, heven2, hroot⟩ := hw
  obtain ⟨x, y, z, xs, rfl, hxs⟩ :=
    exists_three_prefix_of_length_eq_twelve w hlen
  have hmem := mem_balancedWords xs 9 (Nat.le_of_eq hxs)
  have hb0 := hbal 0
  have hb1 := hbal 1
  have hb2 := hbal 2
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp at hb0 hb1 hb2

  · have hr0 : xs.count 0 = 1 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_000 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_001 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_002 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_010 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_011 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_012 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_020 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_021 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_022 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_100 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_101 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_102 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_110 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 1 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_111 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_112 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_120 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_121 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_122 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_200 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_201 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_202 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_210 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_211 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_212 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_220 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_221 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 1 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact vCertificate_222 xs hmem ⟨hlen, hbal, heven0, heven2, hroot⟩

/-- Two entries of the table with the same root-zero gap vector have the same
pattern. The finite certificate also records that all sixteen keys differ. -/
theorem pattern_unique_of_mem_otherColorVTable :
    ∀ g p q, (g, p) ∈ otherColorVTable → (g, q) ∈ otherColorVTable → p = q := by
  intro g p q hgp hgq
  have hmem : ∀ x ∈ otherColorVTable, ∀ y ∈ otherColorVTable,
      x.1 = y.1 → x.2 = y.2 := by exact of_decide_eq_true rfl
  exact hmem (g, p) hgp (g, q) hgq rfl

/-- Admissibility of a color-two word, obtained by exchanging the roles of
colors one and two in `OtherColorVList`. -/
def OtherColorRList (w : List (Fin 3)) : Prop :=
  w.length = 12 ∧ BalancedColorList w ∧
    EvenColorGapsList w 0 ∧ EvenColorGapsList w 1 ∧ RootGapNormalList w 2

/-- Concrete decision procedure for color-two admissibility. -/
instance decidableOtherColorRList (w : List (Fin 3)) :
    Decidable (OtherColorRList w) := by
  unfold OtherColorRList RootGapNormalList BalancedColorList EvenColorGapsList
  infer_instance

/-- The involution fixing the root color and exchanging the two other colors. -/
def swapVR : Fin 3 → Fin 3 := fun x =>
  if x = 1 then 2 else if x = 2 then 1 else 0

/-- `swapVR` is involutive, so it is its own inverse. -/
theorem swapVR_involutive (x : Fin 3) : swapVR (swapVR x) = x := by
  fin_cases x <;> exact of_decide_eq_true rfl

/-- `swapVR` is injective. -/
theorem swapVR_injective : Function.Injective swapVR := by
  intro x y hxy
  calc
    x = swapVR (swapVR x) := (swapVR_involutive x).symm
    _ = swapVR (swapVR y) := by rw [hxy]
    _ = y := swapVR_involutive y

/-- Mapping gaps through any color function respects a prescribed preimage
color. This does not require injectivity of the color function. -/
theorem colorGapsAux_map_of_iff (s : Fin 3 → Fin 3) (r r' : Fin 3)
    (hs : ∀ x, s x = r ↔ x = r') (l : List (Fin 3)) (k : ℕ) :
    colorGapsAux r (l.map s) k = colorGapsAux r' l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : s x = r
      · have hx' : x = r' := (hs x).mp hx
        simp only [List.map_cons, colorGapsAux]
        rw [ite_eq_left hx, ite_eq_left hx']
        exact congrArg (List.cons k) (ih 0)
      · have hx' : x ≠ r' := fun h => hx ((hs x).mpr h)
        simp only [List.map_cons, colorGapsAux]
        rw [ite_eq_right hx, ite_eq_right hx']
        exact ih (k + 1)

/-- The root gaps are unchanged by `swapVR`. -/
theorem colorGapsList_map_swapVR_zero (w : List (Fin 3)) :
    colorGapsList (w.map swapVR) 0 = colorGapsList w 0 := by
  unfold colorGapsList
  apply colorGapsAux_map_of_iff swapVR 0 0
  intro x
  fin_cases x <;> exact of_decide_eq_true rfl

/-- Color-two gaps after swapping are color-one gaps before swapping. -/
theorem colorGapsList_map_swapVR_two (w : List (Fin 3)) :
    colorGapsList (w.map swapVR) 2 = colorGapsList w 1 := by
  unfold colorGapsList
  apply colorGapsAux_map_of_iff swapVR 2 1
  intro x
  fin_cases x <;> exact of_decide_eq_true rfl

/-- Color-one gaps after swapping are color-two gaps before swapping. -/
theorem colorGapsList_map_swapVR_one (w : List (Fin 3)) :
    colorGapsList (w.map swapVR) 1 = colorGapsList w 2 := by
  unfold colorGapsList
  apply colorGapsAux_map_of_iff swapVR 1 2
  intro x
  fin_cases x <;> exact of_decide_eq_true rfl

/-- Length is preserved by the color swap. -/
theorem length_map_swapVR (w : List (Fin 3)) :
    (w.map swapVR).length = w.length := by
  exact List.length_map swapVR

/-- Balance is preserved by the color swap. -/
theorem balancedColorList_map_swapVR {w : List (Fin 3)}
    (hw : BalancedColorList w) : BalancedColorList (w.map swapVR) := by
  intro r
  calc
    (w.map swapVR).count r = w.count (swapVR r) := by
      have hcount := List.count_map_of_injective w swapVR swapVR_injective (swapVR r)
      simpa only [swapVR_involutive] using hcount
    _ = 4 := hw (swapVR r)

/-- Root evenness is preserved by the color swap. -/
theorem evenColorGapsList_map_swapVR_zero {w : List (Fin 3)}
    (hw : EvenColorGapsList w 0) : EvenColorGapsList (w.map swapVR) 0 := by
  unfold EvenColorGapsList
  rw [colorGapsList_map_swapVR_zero]
  exact hw

/-- Evenness of the second color is preserved after exchanging colors. -/
theorem evenColorGapsList_map_swapVR_one {w : List (Fin 3)}
    (hw : EvenColorGapsList w 1) : EvenColorGapsList (w.map swapVR) 2 := by
  unfold EvenColorGapsList
  rw [colorGapsList_map_swapVR_two]
  exact hw

/-- Evenness of the third color is preserved after exchanging colors. -/
theorem evenColorGapsList_map_swapVR_two {w : List (Fin 3)}
    (hw : EvenColorGapsList w 2) : EvenColorGapsList (w.map swapVR) 1 := by
  unfold EvenColorGapsList
  rw [colorGapsList_map_swapVR_one]
  exact hw

/-- The color-two normal form becomes the color-one normal form after
swapping the two non-root colors. -/
theorem otherColorVList_map_swapVR_of_otherColorRList {w : List (Fin 3)}
    (hw : OtherColorRList w) : OtherColorVList (w.map swapVR) := by
  obtain ⟨hlen, hbal, heven0, heven1, hroot⟩ := hw
  refine ⟨?_, balancedColorList_map_swapVR hbal,
    evenColorGapsList_map_swapVR_zero heven0,
    evenColorGapsList_map_swapVR_one heven1, ?_⟩
  · exact length_map_swapVR w |>.trans hlen
  · unfold RootGapNormalList
    rw [colorGapsList_map_swapVR_one]
    exact hroot

/-- The unique third-color table is the first-color table with every pattern
swapped; root-zero gap keys remain unchanged. -/
def otherColorRTable : List (List ℕ × List (Fin 3)) :=
  otherColorVTable.map (fun p => (p.1, p.2.map swapVR))

/-- Exact sixteen-pattern classification for color two. -/
theorem mem_otherColorRTable_of_otherColorRList {w : List (Fin 3)}
    (hw : OtherColorRList w) :
    (colorGapsList w 0, w) ∈ otherColorRTable := by
  have hv := mem_otherColorVTable_of_otherColorVList _
    (otherColorVList_map_swapVR_of_otherColorRList hw)
  have hroot : colorGapsList (w.map swapVR) 0 = colorGapsList w 0 :=
    colorGapsList_map_swapVR_zero w
  rw [hroot] at hv
  apply List.mem_map.mpr
  refine ⟨(colorGapsList w 0, w.map swapVR), hv, ?_⟩
  have hcomp : swapVR ∘ swapVR = id := funext swapVR_involutive
  change (colorGapsList w 0, (w.map swapVR).map swapVR) =
    (colorGapsList w 0, w)
  rw [List.map_map, hcomp, List.map_id]

/-- **Paired patterns in one root block.** If a color-one and a color-two
word have the same root-zero gap vector, their patterns are obtained from a
single table entry by swapping the two non-root colors. -/
theorem exists_paired_pattern_of_otherColorLists {wV wR : List (Fin 3)}
    (hV : OtherColorVList wV) (hR : OtherColorRList wR)
    (hgap : colorGapsList wV 0 = colorGapsList wR 0) :
    ∃ p, (colorGapsList wV 0, p) ∈ otherColorVTable ∧
      wV = p ∧ wR = p.map swapVR := by
  have hVmem := mem_otherColorVTable_of_otherColorVList _ hV
  have hRmap := mem_otherColorVTable_of_otherColorVList _
    (otherColorVList_map_swapVR_of_otherColorRList hR)
  have hroot : colorGapsList (wR.map swapVR) 0 = colorGapsList wR 0 :=
    colorGapsList_map_swapVR_zero wR
  have hRmem : (colorGapsList wV 0, wR.map swapVR) ∈ otherColorVTable := by
    rw [hroot, ← hgap] at hRmap
    exact hRmap
  have hswap : wV = wR.map swapVR :=
    pattern_unique_of_mem_otherColorVTable _ _ _ hVmem hRmem
  refine ⟨wV, hVmem, rfl, ?_⟩
  have hcomp : swapVR ∘ swapVR = id := funext swapVR_involutive
  calc
    wR = wR.map id := by rw [List.map_id]
    _ = wR.map (swapVR ∘ swapVR) := by rw [hcomp]
    _ = (wR.map swapVR).map swapVR := by rw [List.map_map]
    _ = wV.map swapVR := by rw [← hswap]

/-- The three tripartite color counts are the three label-set cardinalities. -/
theorem balancedColorList_tripartiteColor {T V R : Finset (Fin 12)}
    (hdisj : Disjoint T V) (hR : R = (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4) (hRcard : R.card = 4)
    (σ : Equiv.Perm (Fin 12)) :
    BalancedColorList (List.ofFn (fun i => tripartiteColor T V (σ i))) := by
  have hcolorT : ∀ x, x ∈ T ↔ tripartiteColor T V x = 0 :=
    mem_iff_tripartiteColor_eq_zero T V
  have hcolorV : ∀ x, x ∈ V ↔ tripartiteColor T V x = 1 :=
    mem_iff_tripartiteColor_eq_one hdisj
  have hcolorR : ∀ x, x ∈ R ↔ tripartiteColor T V x = 2 := by
    subst R
    exact mem_compl_union_iff_tripartiteColor_eq_two_direct T V
  intro r
  fin_cases r
  · exact (count_color_eq_card T 0 _ hcolorT σ).trans hTcard
  · exact (count_color_eq_card V 1 _ hcolorV σ).trans hVcard
  · exact (count_color_eq_card R 2 _ hcolorR σ).trans hRcard

/-- Convert a pointwise four-set root-gap normal form to the computational
list normal form used by the finite classification. -/
theorem rootGapNormalList_of_gapVector {S : Finset (Fin 12)} (r : Fin 3)
    (color : Fin 12 → Fin 3) (hS : ∀ x, x ∈ S ↔ color x = r)
    (σ : Equiv.Perm (Fin 12)) (hcard : S.card = 4)
    (hgap : ∀ j : Fin (S.card + 1), gapVector S σ j =
      (![1, 2, 2, 2, 1] : Fin 5 → ℕ) (Fin.cast (by rw [hcard]) j)) :
    RootGapNormalList (List.ofFn (fun i => color (σ i))) r := by
  unfold RootGapNormalList
  rw [colorGaps_eq_gapVector S r color hS σ]
  calc
    List.ofFn (gapVector S σ) =
        List.ofFn (fun i : Fin 5 => gapVector S σ (Fin.cast (by rw [hcard]) i)) :=
      List.ofFn_congr (by rw [hcard]) (gapVector S σ)
    _ = List.ofFn ![1, 2, 2, 2, 1] := by
      apply List.ofFn_inj.mpr
      funext i
      exact hgap (Fin.cast (by rw [hcard]) i)
    _ = [1, 2, 2, 2, 1] := by rfl
/-- Positions selected by the run-cover rule on a list of position/color
pairs. The natural argument is the offset in the current complementary run. -/
def runCoverIndicesAux (r : Fin 3) : List (Fin 12 × Fin 3) → ℕ → List (Fin 12)
  | [], _ => []
  | (i, x) :: xs, k =>
      (if x = r then [i] else if k % 2 = 1 then [i] else []) ++
        runCoverIndicesAux r xs (if x = r then 0 else k + 1)

/-- Positions selected by the run-cover rule for a twelve-color word. -/
def runCoverIndices (w : List (Fin 3)) (r : Fin 3) : List (Fin 12) :=
  runCoverIndicesAux r ((List.ofFn id).zip w) 0

/-- The common seven positions selected by either other color's own run cover. -/
def standardOtherRunCover : List (Fin 12) := [1, 3, 4, 6, 7, 9, 10]

/-- Every color-one table pattern has the standard own-color run-cover
positions. -/
theorem runCoverIndices_of_mem_otherColorVTable {g : List ℕ} {p : List (Fin 3)}
    (hp : (g, p) ∈ otherColorVTable) :
    runCoverIndices p 1 = standardOtherRunCover := by
  have hmem : ∀ x ∈ otherColorVTable,
      runCoverIndices x.2 1 = standardOtherRunCover := by
    exact of_decide_eq_true rfl
  exact hmem (g, p) hp

/-- Every color-two table pattern has the standard own-color run-cover
positions. -/
theorem runCoverIndices_of_mem_otherColorRTable {g : List ℕ} {p : List (Fin 3)}
    (hp : (g, p) ∈ otherColorRTable) :
    runCoverIndices p 2 = standardOtherRunCover := by
  have hmem : ∀ x ∈ otherColorRTable,
      runCoverIndices x.2 2 = standardOtherRunCover := by
    exact of_decide_eq_true rfl
  exact hmem (g, p) hp

/-- Every admissible color-one word has the standard own-color run-cover
positions. -/
theorem runCoverIndices_of_otherColorVList {w : List (Fin 3)}
    (hw : OtherColorVList w) : runCoverIndices w 1 = standardOtherRunCover := by
  exact runCoverIndices_of_mem_otherColorVTable
    (mem_otherColorVTable_of_otherColorVList w hw)

/-- Every admissible color-two word has the standard own-color run-cover
positions. -/
theorem runCoverIndices_of_otherColorRList {w : List (Fin 3)}
    (hw : OtherColorRList w) : runCoverIndices w 2 = standardOtherRunCover := by
  exact runCoverIndices_of_mem_otherColorRTable
    (mem_otherColorRTable_of_otherColorRList hw)

/-- The two words in a paired block have identical own-color run-cover
positions. -/
theorem runCoverIndices_pair_of_otherColorLists {wV wR : List (Fin 3)}
    (hV : OtherColorVList wV) (hR : OtherColorRList wR) :
    runCoverIndices wV 1 = runCoverIndices wR 2 := by
  rw [runCoverIndices_of_otherColorVList hV, runCoverIndices_of_otherColorRList hR]

/-- Zipping two `List.ofFn` lists is `List.ofFn` of the pointwise pairs. -/
theorem zip_ofFn {n : ℕ} {α β : Type*} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_ofFn, Nat.min_self]
  · intro i h₁ h₂
    rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]

/-- Mapping selected positions to their labels gives exactly the canonical
`runCoverLabels`. The selection predicates agree at every recursion step. -/
theorem map_runCoverIndicesAux_eq_runCoverLabels
    (S : Finset (Fin 12)) (r : Fin 3) (label : Fin 12 → Fin 12)
    (color : Fin 12 → Fin 3)
    (hS : ∀ x, label x ∈ S ↔ color x = r)
    (l : List (Fin 12)) (k : ℕ) :
    (runCoverIndicesAux r (l.map (fun x => (x, color x))) k).map label =
      runCoverLabels S (l.map label) k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : color x = r
      · have hxS : label x ∈ S := (hS x).mpr hx
        simp only [List.map_cons, runCoverIndicesAux, runCoverLabels]
        rw [ite_eq_left hx, ite_eq_left hxS]
        simp only [hx, ite_true, List.singleton_append, List.map_cons]
        exact congrArg (List.cons (label x)) (ih 0)
      · have hxS : label x ∉ S := fun h => hx ((hS x).mp h)
        by_cases hk : k % 2 = 1
        · simp only [List.map_cons, runCoverIndicesAux, runCoverLabels,
            hx, hxS, hk, ite_true, ite_false, List.singleton_append, List.map_cons]
          exact congrArg (List.cons (label x)) (ih (k + 1))
        · simp only [List.map_cons, runCoverIndicesAux, runCoverLabels,
            hx, hxS, hk, ite_false, List.nil_append]
          exact ih (k + 1)

/-- **Canonical run-cover connector.** For a permutation word, the canonical
selected labels are the permutation images of the computational selected
positions. -/
theorem runCoverLabels_eq_map_runCoverIndices
    (S : Finset (Fin 12)) (r : Fin 3) (color : Fin 12 → Fin 3)
    (hS : ∀ x, x ∈ S ↔ color x = r) (σ : Equiv.Perm (Fin 12)) :
    runCoverLabels S (List.ofFn σ) 0 =
      (runCoverIndices (List.ofFn (fun i => color (σ i))) r).map σ := by
  unfold runCoverIndices
  rw [zip_ofFn]
  have h := map_runCoverIndicesAux_eq_runCoverLabels S r σ (fun i => color (σ i))
    (fun x => hS (σ x)) (List.ofFn id) 0
  rw [List.map_ofFn, List.map_ofFn] at h
  exact h.symm
/-- **Color-one admissibility from the canonical q=6 hypotheses.** A
source-supported word of ratio `lamV` has balanced tripartite colors, even
root and color-two gaps, and the color-one root-gap normal form. -/
theorem otherColorVList_of_ratioV_qSix
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 12) → F}
    (hP : PartitionProp α β 8) {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamV * α σ) :
    OtherColorVList (List.ofFn (fun i => tripartiteColor T V (σ i))) := by
  let color : Fin 12 → Fin 3 := tripartiteColor T V
  have hcolorT : ∀ x, x ∈ T ↔ color x = 0 := mem_iff_tripartiteColor_eq_zero T V
  have hcolorV : ∀ x, x ∈ V ↔ color x = 1 := mem_iff_tripartiteColor_eq_one hdisj
  have hcolorR : ∀ x, x ∈ (T ∪ V)ᶜ ↔ color x = 2 :=
    mem_compl_union_iff_tripartiteColor_eq_two_direct T V
  have hbal : BalancedColorList (List.ofFn (fun i => color (σ i))) :=
    balancedColorList_tripartiteColor (R := (T ∪ V)ᶜ) hdisj rfl
      hTcard hVcard hRcard σ
  obtain ⟨_hisolation, hTodd, hRodd⟩ :=
    Q6TwinResidualIsolation.complementary_or_two_isolatedScalarBlocks_of_ratioV_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hα hratio
  have hevenT : EvenColorGapsList (List.ofFn (fun i => color (σ i))) 0 :=
    evenColorGaps_of_oddGapCount_eq_zero T 0 color hcolorT σ hTodd
  have hevenR : EvenColorGapsList (List.ofFn (fun i => color (σ i))) 2 :=
    evenColorGaps_of_oddGapCount_eq_zero (T ∪ V)ᶜ 2 color hcolorR σ hRodd
  have hRminVT : MinimalDetected α (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hRmin
  have hRcardVT : (V ∪ T)ᶜ.card = 4 := by
    simpa only [Finset.union_comm] using hRcard
  have hRVT : ∀ τ, partSum β (V ∪ T)ᶜ τ = lamR * partSum α (V ∪ T)ᶜ τ := by
    simpa only [Finset.union_comm] using hR
  have hVRroot : Disjoint V (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hVR
  have hTRother : Disjoint T (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hTR
  have huniqueV : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = V ∨ E = T ∨ E = (V ∪ T)ᶜ := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inl hEV
    · exact Or.inr (Or.inr (by simpa only [Finset.union_comm] using hER))
  have hroot := gapVector_and_isolates_compl_of_ratio_qSix
    hP hVmin hTmin hRminVT hVcard hTcard hRcardVT hdisj.symm hVRroot
    hTRother hV hT hRVT hne.symm hRneV hRneT huniqueV hα hratio
  have hnormal : RootGapNormalList (List.ofFn (fun i => color (σ i))) 1 :=
    rootGapNormalList_of_gapVector 1 color hcolorV σ hVcard hroot.1
  exact ⟨List.length_ofFn, hbal, hevenT, hevenR, hnormal⟩

/-- **Color-two admissibility from the canonical q=6 hypotheses.** The
third tripartite class is treated as the root; its complementary union with
`T` has complement exactly `V`. -/
theorem otherColorRList_of_ratioR_qSix
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 12) → F}
    (hP : PartitionProp α β 8) {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamR * α σ) :
    OtherColorRList (List.ofFn (fun i => tripartiteColor T V (σ i))) := by
  let color : Fin 12 → Fin 3 := tripartiteColor T V
  have hcolorT : ∀ x, x ∈ T ↔ color x = 0 := mem_iff_tripartiteColor_eq_zero T V
  have hcolorV : ∀ x, x ∈ V ↔ color x = 1 := mem_iff_tripartiteColor_eq_one hdisj
  have hcolorR : ∀ x, x ∈ (T ∪ V)ᶜ ↔ color x = 2 :=
    mem_compl_union_iff_tripartiteColor_eq_two_direct T V
  have hbal : BalancedColorList (List.ofFn (fun i => color (σ i))) :=
    balancedColorList_tripartiteColor (R := (T ∪ V)ᶜ) hdisj rfl
      hTcard hVcard hRcard σ
  obtain ⟨_hisolation, hTodd, hVodd⟩ :=
    Q6TwinResidualIsolation.complementary_or_two_isolatedScalarBlocks_of_ratioR_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hα hratio
  have hevenT : EvenColorGapsList (List.ofFn (fun i => color (σ i))) 0 :=
    evenColorGaps_of_oddGapCount_eq_zero T 0 color hcolorT σ hTodd
  have hevenV : EvenColorGapsList (List.ofFn (fun i => color (σ i))) 1 :=
    evenColorGaps_of_oddGapCount_eq_zero V 1 color hcolorV σ hVodd
  have hcomp : (((T ∪ V)ᶜ ∪ T)ᶜ) = V :=
    Q6TwinResidualIsolation.compl_union_left_eq_of_three_disjoint_four
      hTcard hVcard hRcard hdisj hTR hVR
  have hVminComp : MinimalDetected α (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hVmin
  have hVcardComp : (((T ∪ V)ᶜ ∪ T)ᶜ).card = 4 := by
    rw [hcomp]
    exact hVcard
  have hRcomp : Disjoint (T ∪ V)ᶜ (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    have hxNot : x ∉ (T ∪ V)ᶜ ∪ T := Finset.mem_compl.mp hxC
    exact hxNot (Finset.mem_union.mpr (Or.inl hxR))
  have hTcomp : Disjoint T (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hdisj
  have hVcompScalar : ∀ τ, partSum β (((T ∪ V)ᶜ ∪ T)ᶜ) τ =
      lamV * partSum α (((T ∪ V)ᶜ ∪ T)ᶜ) τ := by
    intro τ
    rw [hcomp]
    exact hV τ
  have huniqueR : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = (T ∪ V)ᶜ ∨ E = T ∨ E = (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inr (Or.inr (by rw [hcomp]; exact hEV))
    · exact Or.inl hER
  have hroot := gapVector_and_isolates_compl_of_ratio_qSix
    hP hRmin hTmin hVminComp hRcard hTcard hVcardComp hTR.symm hRcomp
    hTcomp hR hT hVcompScalar hRneT hRneV.symm hne.symm huniqueR hα hratio
  have hnormal : RootGapNormalList (List.ofFn (fun i => color (σ i))) 2 :=
    rootGapNormalList_of_gapVector 2 color hcolorR σ hRcard hroot.1
  exact ⟨List.length_ofFn, hbal, hevenT, hevenV, hnormal⟩
/-- **One other color must occur.** If a nonzero block has no support word of
ratio `lamX`, root-freeness forces every support word to have ratio `lamY`.
The whole block then has scalar `lamY`, contradicting its scalar `lam0`.
This argument sums coefficients directly and uses no moment identity. -/
theorem exists_support_firstRatio_of_rootFree_block
    {F : Type*} [Field F] {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} {lam0 lamX lamY : F}
    (hcolors : ∀ τ, β τ = lam0 * α τ ∨ β τ = lamX * α τ ∨ β τ = lamY * α τ)
    (h0neY : lam0 ≠ lamY)
    (h0 : ∀ τ, partSum β T τ = lam0 * partSum α T τ)
    {σ : Equiv.Perm (Fin m)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lam0 * α τ) :
    ∃ τ, SameBlock T σ τ ∧ α τ ≠ 0 ∧ β τ = lamX * α τ := by
  by_contra hno
  push Not at hno
  have hsingle : partSum β T σ = lamY * partSum α T σ := by
    unfold partSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    have hblock : SameBlock T σ τ := (Finset.mem_filter.mp hτ).2
    by_cases hα : α τ = 0
    · have hβ : β τ = 0 := by
        rcases hcolors τ with hroot | hX | hY
        · rw [hroot, hα, mul_zero]
        · rw [hX, hα, mul_zero]
        · rw [hY, hα, mul_zero]
      rw [hβ, hα, mul_zero]
    · have hnroot := hfree τ hblock hα
      have hnX := hno τ hblock hα
      rcases hcolors τ with hroot | hX | hY
      · exact (hnroot hroot).elim
      · exact (hnX hX).elim
      · exact hY
  have heq : lam0 * partSum α T σ = lamY * partSum α T σ :=
    (h0 σ).symm.trans hsingle
  have hscalar : lam0 = lamY := mul_right_cancel₀ hpart heq
  exact h0neY hscalar

/-- A root-free nonzero block contains support words of both other ratios. -/
theorem exists_both_otherRatios_of_rootFree_block
    {F : Type*} [Field F] {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} {lam0 lamV lamR : F}
    (hcolors : ∀ τ, β τ = lam0 * α τ ∨ β τ = lamV * α τ ∨ β τ = lamR * α τ)
    (h0neV : lam0 ≠ lamV) (h0neR : lam0 ≠ lamR)
    (h0 : ∀ τ, partSum β T τ = lam0 * partSum α T τ)
    {σ : Equiv.Perm (Fin m)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lam0 * α τ) :
    (∃ τV, SameBlock T σ τV ∧ α τV ≠ 0 ∧ β τV = lamV * α τV) ∧
    (∃ τR, SameBlock T σ τR ∧ α τR ≠ 0 ∧ β τR = lamR * α τR) := by
  constructor
  · exact exists_support_firstRatio_of_rootFree_block hcolors h0neR h0 hpart hfree
  · apply exists_support_firstRatio_of_rootFree_block (lamX := lamR) (lamY := lamV)
      ?_ h0neV h0 hpart hfree
    intro τ
    rcases hcolors τ with hroot | hV | hR
    · exact Or.inl hroot
    · exact Or.inr (Or.inr hV)
    · exact Or.inr (Or.inl hR)

/-- **Exact paired geometry of a root-free q=6 block.** A nonzero `T`-block
with no root-colored support word contains a `lamV`-supported word and a
`lamR`-supported word. Their tripartite color words are the unique pair for
one of the sixteen root-gap types, related by `swapVR`. -/
theorem exists_paired_otherColor_support_of_rootFree_block_qSix
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 12) → F}
    (hP : PartitionProp α β 8) {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    ∃ τV τR p,
      SameBlock T σ τV ∧ α τV ≠ 0 ∧ β τV = lamV * α τV ∧
      SameBlock T σ τR ∧ α τR ≠ 0 ∧ β τR = lamR * α τR ∧
      (colorGapsList (List.ofFn (fun i => tripartiteColor T V (τV i))) 0, p) ∈
        otherColorVTable ∧
      List.ofFn (fun i => tripartiteColor T V (τV i)) = p ∧
      List.ofFn (fun i => tripartiteColor T V (τR i)) = p.map swapVR ∧
      runCoverIndices (List.ofFn (fun i => tripartiteColor T V (τV i))) 1 =
        standardOtherRunCover ∧
      runCoverIndices (List.ofFn (fun i => tripartiteColor T V (τR i))) 2 =
        standardOtherRunCover := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  obtain ⟨⟨τV, hblockV, hαV, hratioV⟩, ⟨τR, hblockR, hαR, hratioR⟩⟩ :=
    exists_both_otherRatios_of_rootFree_block hcolors hne hRneT.symm hT hpart hfree
  have hVlist := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique hαV hratioV
  have hRlist := otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique hαR hratioR
  have hblockVR : SameBlock T τV τR := sameBlock_trans (sameBlock_symm hblockV) hblockR
  have hgapVector : gapVector T τV = gapVector T τR :=
    Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hblockVR
  have hcolorT : ∀ x, x ∈ T ↔ tripartiteColor T V x = 0 :=
    mem_iff_tripartiteColor_eq_zero T V
  have hgap : colorGapsList (List.ofFn (fun i => tripartiteColor T V (τV i))) 0 =
      colorGapsList (List.ofFn (fun i => tripartiteColor T V (τR i))) 0 := by
    rw [colorGaps_eq_gapVector T 0 _ hcolorT, colorGaps_eq_gapVector T 0 _ hcolorT,
      hgapVector]
  obtain ⟨p, hptable, hpV, hpR⟩ :=
    exists_paired_pattern_of_otherColorLists hVlist hRlist hgap
  exact ⟨τV, τR, p, hblockV, hαV, hratioV, hblockR, hαR, hratioR,
    hptable, hpV, hpR, runCoverIndices_of_otherColorVList hVlist,
    runCoverIndices_of_otherColorRList hRlist⟩
/-- Every displayed color-one table entry is admissible and has its displayed
root-zero gap key. -/
theorem otherColorVList_and_gaps_of_mem_otherColorVTable {g : List ℕ}
    {p : List (Fin 3)} (hp : (g, p) ∈ otherColorVTable) :
    OtherColorVList p ∧ colorGapsList p 0 = g := by
  have hmem : ∀ x ∈ otherColorVTable,
      OtherColorVList x.2 ∧ colorGapsList x.2 0 = x.1 := by
    exact of_decide_eq_true rfl
  exact hmem (g, p) hp

/-- Every displayed color-two table entry is admissible and has its displayed
root-zero gap key. -/
theorem otherColorRList_and_gaps_of_mem_otherColorRTable {g : List ℕ}
    {p : List (Fin 3)} (hp : (g, p) ∈ otherColorRTable) :
    OtherColorRList p ∧ colorGapsList p 0 = g := by
  have hmem : ∀ x ∈ otherColorRTable,
      OtherColorRList x.2 ∧ colorGapsList x.2 0 = x.1 := by
    exact of_decide_eq_true rfl
  exact hmem (g, p) hp

/-- Exact membership characterization for the sixteen color-one types. -/
theorem mem_otherColorVTable_iff (g : List ℕ) (p : List (Fin 3)) :
    (g, p) ∈ otherColorVTable ↔ OtherColorVList p ∧ colorGapsList p 0 = g := by
  constructor
  · exact otherColorVList_and_gaps_of_mem_otherColorVTable
  · rintro ⟨hp, rfl⟩
    exact mem_otherColorVTable_of_otherColorVList p hp

/-- Exact membership characterization for the sixteen color-two types. -/
theorem mem_otherColorRTable_iff (g : List ℕ) (p : List (Fin 3)) :
    (g, p) ∈ otherColorRTable ↔ OtherColorRList p ∧ colorGapsList p 0 = g := by
  constructor
  · exact otherColorRList_and_gaps_of_mem_otherColorRTable
  · rintro ⟨hp, rfl⟩
    exact mem_otherColorRTable_of_otherColorRList hp

/-- The color-one table has exactly sixteen entries. -/
theorem otherColorVTable_length : otherColorVTable.length = 16 := by
  exact of_decide_eq_true rfl

/-- The color-two table has exactly sixteen entries. -/
theorem otherColorRTable_length : otherColorRTable.length = 16 := by
  exact of_decide_eq_true rfl

/-- Nonvacuity witness for the color-one classification. -/
theorem otherColorVList_canonical :
    OtherColorVList [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := by
  exact of_decide_eq_true rfl

/-- Nonvacuity witness for the color-two classification. -/
theorem otherColorRList_canonical :
    OtherColorRList [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1] := by
  exact of_decide_eq_true rfl

end Zpd.PaperM2.Q6OtherColorBlockGeometry
