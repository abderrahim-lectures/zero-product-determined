import Research.Zpd.PaperNullstellensatzM2Q6TwinResidualIsolation
import Research.Zpd.PaperNullstellensatzM2Q6QuadraticColor
import Research.Zpd.PaperNullstellensatzM2GapCoverCounterexample

/-!
# Split finite color-pattern certificate for the q=6 tripartite configuration

The finite search is split by the first three colors into 27 certificates. Each
checks at most 1,680 balanced suffixes, using ordinary Lean kernel reduction.
-/

open scoped BigOperators

namespace Zpd.PaperM2.Q6TripartiteColorGeometry

open Zpd.PaperM2.PartitionKernel

/-- Computational complementary-run lengths around one color. -/
def colorGapsAux (r : Fin 3) : List (Fin 3) → ℕ → List ℕ
  | [], k => [k]
  | x :: xs, k => if x = r then k :: colorGapsAux r xs 0 else colorGapsAux r xs (k + 1)

/-- Complementary-run lengths in a color list. -/
def colorGapsList (w : List (Fin 3)) (r : Fin 3) : List ℕ :=
  colorGapsAux r w 0

/-- Every complementary run around `r` has even length. -/
def EvenColorGapsList (w : List (Fin 3)) (r : Fin 3) : Prop :=
  ∀ g ∈ colorGapsList w r, g % 2 = 0

/-- No two adjacent entries have color `r`. -/
def NoAdjacentColorList (w : List (Fin 3)) (r : Fin 3) : Prop :=
  w.IsChain (fun x y => ¬ (x = r ∧ y = r))

/-- The geometric input supplied by twin-residual isolation for color zero. -/
def ColorGeometryList (w : List (Fin 3)) : Prop :=
  EvenColorGapsList w 1 ∧ EvenColorGapsList w 2 ∧
    (NoAdjacentColorList w 0 ∨ (NoAdjacentColorList w 1 ∧ NoAdjacentColorList w 2))

/-- Each of the three colors occurs four times. -/
def BalancedColorList (w : List (Fin 3)) : Prop :=
  ∀ r : Fin 3, w.count r = 4

/-- Generate exactly the words with the prescribed three color counts. -/
def balancedWords : ℕ → ℕ → ℕ → ℕ → List (List (Fin 3))
  | _, 0, 0, 0 => [[]]
  | 0, _, _, _ => []
  | fuel + 1, a, b, c =>
      (if 0 < a then (balancedWords fuel (a - 1) b c).map (List.cons 0) else []) ++
      (if 0 < b then (balancedWords fuel a (b - 1) c).map (List.cons 1) else []) ++
      (if 0 < c then (balancedWords fuel a b (c - 1)).map (List.cons 2) else [])

/-- The generator contains every word when supplied with its own color counts. -/
theorem mem_balancedWords (w : List (Fin 3)) (fuel : ℕ)
    (hfuel : w.length ≤ fuel) :
    w ∈ balancedWords fuel (w.count 0) (w.count 1) (w.count 2) := by
  induction fuel generalizing w with
  | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
      subst w
      simp only [List.count_nil, balancedWords]
      exact List.mem_singleton_self []
  | succ fuel ih =>
      cases w with
      | nil =>
          simp only [List.count_nil, balancedWords]
          exact List.mem_singleton_self []
      | cons x xs =>
          have hxs : xs.length ≤ fuel := by
            have hlen : xs.length + 1 ≤ fuel + 1 := by
              simpa only [List.length_cons] using hfuel
            exact Nat.succ_le_succ_iff.mp hlen
          have hmem := ih xs hxs
          fin_cases x <;> simp [balancedWords]
          all_goals exact hmem

/-- Concrete decision procedures for the list predicates. -/
instance decidableEvenColorGapsList (w : List (Fin 3)) (r : Fin 3) : Decidable (EvenColorGapsList w r) := by
  unfold EvenColorGapsList
  infer_instance

instance decidableNoAdjacentColorList (w : List (Fin 3)) (r : Fin 3) : Decidable (NoAdjacentColorList w r) := by
  unfold NoAdjacentColorList
  infer_instance

instance decidableColorGeometryList (w : List (Fin 3)) : Decidable (ColorGeometryList w) := by
  unfold ColorGeometryList
  infer_instance


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `000`. -/
theorem certificate_000 :
    ∀ xs ∈ balancedWords 9 1 4 4,
      ColorGeometryList (0 :: 0 :: 0 :: xs) →
      colorGapsList (0 :: 0 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `001`. -/
theorem certificate_001 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      ColorGeometryList (0 :: 0 :: 1 :: xs) →
      colorGapsList (0 :: 0 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `002`. -/
theorem certificate_002 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      ColorGeometryList (0 :: 0 :: 2 :: xs) →
      colorGapsList (0 :: 0 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `010`. -/
theorem certificate_010 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      ColorGeometryList (0 :: 1 :: 0 :: xs) →
      colorGapsList (0 :: 1 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `011`. -/
theorem certificate_011 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      ColorGeometryList (0 :: 1 :: 1 :: xs) →
      colorGapsList (0 :: 1 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `012`. -/
theorem certificate_012 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (0 :: 1 :: 2 :: xs) →
      colorGapsList (0 :: 1 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `020`. -/
theorem certificate_020 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      ColorGeometryList (0 :: 2 :: 0 :: xs) →
      colorGapsList (0 :: 2 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `021`. -/
theorem certificate_021 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (0 :: 2 :: 1 :: xs) →
      colorGapsList (0 :: 2 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `022`. -/
theorem certificate_022 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      ColorGeometryList (0 :: 2 :: 2 :: xs) →
      colorGapsList (0 :: 2 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `100`. -/
theorem certificate_100 :
    ∀ xs ∈ balancedWords 9 2 3 4,
      ColorGeometryList (1 :: 0 :: 0 :: xs) →
      colorGapsList (1 :: 0 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `101`. -/
theorem certificate_101 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      ColorGeometryList (1 :: 0 :: 1 :: xs) →
      colorGapsList (1 :: 0 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `102`. -/
theorem certificate_102 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (1 :: 0 :: 2 :: xs) →
      colorGapsList (1 :: 0 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `110`. -/
theorem certificate_110 :
    ∀ xs ∈ balancedWords 9 3 2 4,
      ColorGeometryList (1 :: 1 :: 0 :: xs) →
      colorGapsList (1 :: 1 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `111`. -/
theorem certificate_111 :
    ∀ xs ∈ balancedWords 9 4 1 4,
      ColorGeometryList (1 :: 1 :: 1 :: xs) →
      colorGapsList (1 :: 1 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `112`. -/
theorem certificate_112 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      ColorGeometryList (1 :: 1 :: 2 :: xs) →
      colorGapsList (1 :: 1 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `120`. -/
theorem certificate_120 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (1 :: 2 :: 0 :: xs) →
      colorGapsList (1 :: 2 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `121`. -/
theorem certificate_121 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      ColorGeometryList (1 :: 2 :: 1 :: xs) →
      colorGapsList (1 :: 2 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `122`. -/
theorem certificate_122 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      ColorGeometryList (1 :: 2 :: 2 :: xs) →
      colorGapsList (1 :: 2 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `200`. -/
theorem certificate_200 :
    ∀ xs ∈ balancedWords 9 2 4 3,
      ColorGeometryList (2 :: 0 :: 0 :: xs) →
      colorGapsList (2 :: 0 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `201`. -/
theorem certificate_201 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (2 :: 0 :: 1 :: xs) →
      colorGapsList (2 :: 0 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `202`. -/
theorem certificate_202 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      ColorGeometryList (2 :: 0 :: 2 :: xs) →
      colorGapsList (2 :: 0 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `210`. -/
theorem certificate_210 :
    ∀ xs ∈ balancedWords 9 3 3 3,
      ColorGeometryList (2 :: 1 :: 0 :: xs) →
      colorGapsList (2 :: 1 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `211`. -/
theorem certificate_211 :
    ∀ xs ∈ balancedWords 9 4 2 3,
      ColorGeometryList (2 :: 1 :: 1 :: xs) →
      colorGapsList (2 :: 1 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `212`. -/
theorem certificate_212 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      ColorGeometryList (2 :: 1 :: 2 :: xs) →
      colorGapsList (2 :: 1 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `220`. -/
theorem certificate_220 :
    ∀ xs ∈ balancedWords 9 3 4 2,
      ColorGeometryList (2 :: 2 :: 0 :: xs) →
      colorGapsList (2 :: 2 :: 0 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `221`. -/
theorem certificate_221 :
    ∀ xs ∈ balancedWords 9 4 3 2,
      ColorGeometryList (2 :: 2 :: 1 :: xs) →
      colorGapsList (2 :: 2 :: 1 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Kernel certificate for the prefix `222`. -/
theorem certificate_222 :
    ∀ xs ∈ balancedWords 9 4 4 1,
      ColorGeometryList (2 :: 2 :: 2 :: xs) →
      colorGapsList (2 :: 2 :: 2 :: xs) 0 = [1, 2, 2, 2, 1] := by
  exact of_decide_eq_true rfl


set_option linter.unusedTactic false in
/-- Every twelve-list begins with three entries and a nine-entry suffix. -/
theorem exists_three_prefix_of_length_eq_twelve (w : List (Fin 3))
    (hw : w.length = 12) :
    ∃ x y z xs, w = x :: y :: z :: xs ∧ xs.length = 9 := by
  cases w with
  | nil =>
      have hzero : (0 : ℕ) = 12 := by
        simpa only [List.length_nil] using hw
      exact (of_decide_eq_false rfl hzero).elim
  | cons x w =>
      cases w with
      | nil =>
          have hone : (1 : ℕ) = 12 := by
            simpa only [List.length_cons, List.length_nil] using hw
          exact (of_decide_eq_false rfl hone).elim
      | cons y w =>
          cases w with
          | nil =>
              have htwo : (2 : ℕ) = 12 := by
                simpa only [List.length_cons, List.length_nil] using hw
              exact (of_decide_eq_false rfl htwo).elim
          | cons z xs =>
              refine ⟨x, y, z, xs, rfl, ?_⟩
              have hs : xs.length = 9 := by
                have hlen : xs.length + 1 + 1 + 1 = 12 := by
                  simpa only [List.length_cons] using hw
                omega; done
              exact hs

set_option linter.unusedTactic false in
/-- The geometric normal form: the root gaps are exactly `(1,2,2,2,1)`.
The 27 prefix cases are discharged independently above; only count arithmetic
and generator completeness remain in this assembling proof. -/
theorem colorGapsList_eq_of_balanced_geometry (w : List (Fin 3))
    (hw : w.length = 12) (hbal : BalancedColorList w)
    (hgeom : ColorGeometryList w) :
    colorGapsList w 0 = [1, 2, 2, 2, 1] := by
  obtain ⟨x, y, z, xs, rfl, hxs⟩ := exists_three_prefix_of_length_eq_twelve w hw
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
    exact certificate_000 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_001 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_002 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_010 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_011 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_012 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_020 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_021 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_022 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_100 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_101 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_102 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_110 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 1 := by omega; done
    have hr2 : xs.count 2 = 4 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_111 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_112 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_120 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_121 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_122 xs hmem hgeom

  · have hr0 : xs.count 0 = 2 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_200 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_201 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_202 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_210 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 2 := by omega; done
    have hr2 : xs.count 2 = 3 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_211 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_212 xs hmem hgeom

  · have hr0 : xs.count 0 = 3 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_220 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 3 := by omega; done
    have hr2 : xs.count 2 = 2 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_221 xs hmem hgeom

  · have hr0 : xs.count 0 = 4 := by omega; done
    have hr1 : xs.count 1 = 4 := by omega; done
    have hr2 : xs.count 2 = 1 := by omega; done
    rw [hr0, hr1, hr2] at hmem
    exact certificate_222 xs hmem hgeom

section PermutationGeometry

open Classical

/-- Transport the computational color-gap recursion to the canonical
`unforcedRunLengths` along a color-preserving label set. -/
theorem colorGapsAux_map_eq_unforcedRunLengths {m : ℕ}
    (S : Finset (Fin m)) (r : Fin 3) (color : Fin m → Fin 3)
    (hS : ∀ x, x ∈ S ↔ color x = r) (l : List (Fin m)) (k : ℕ) :
    colorGapsAux r (l.map color) k = unforcedRunLengths S l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x ∈ S
      · have hxcolor : color x = r := (hS x).mp hx
        simp only [List.map_cons, colorGapsAux, unforcedRunLengths, hx, hxcolor,
          ite_eq_left, List.cons.injEq, true_and]
        exact ih 0
      · have hxcolor : color x ≠ r := fun h => hx ((hS x).mpr h)
        simp only [List.map_cons, colorGapsAux, unforcedRunLengths, hx, hxcolor]
        exact ih (k + 1)

/-- Color-run lengths are precisely the canonical gap vector of the
corresponding label set in a permutation word. -/
theorem colorGaps_eq_gapVector {m : ℕ} (S : Finset (Fin m)) (r : Fin 3)
    (color : Fin m → Fin 3) (hS : ∀ x, x ∈ S ↔ color x = r)
    (σ : Equiv.Perm (Fin m)) :
    colorGapsList (List.ofFn (fun i => color (σ i))) r =
      List.ofFn (gapVector S σ) := by
  unfold colorGapsList
  rw [List.ofFn_comp' σ color, colorGapsAux_map_eq_unforcedRunLengths S r color hS,
    unforcedRunLengths_ofFn]

/-- The number of positions of a color in a permutation is the cardinality of
its label set. -/
theorem count_color_eq_card {m : ℕ} (S : Finset (Fin m)) (r : Fin 3)
    (color : Fin m → Fin 3) (hS : ∀ x, x ∈ S ↔ color x = r)
    (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (fun i => color (σ i))).count r = S.card := by
  rw [List.count_ofFn]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    apply (hS (σ i)).mpr
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro i _hi j _hj hij
    exact σ.injective hij
  · intro j hj
    refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.apply_symm_apply]
    exact (hS j).mp hj

/-- Zero canonical odd-gap defect becomes evenness of the computational color
runs. -/
theorem evenColorGaps_of_oddGapCount_eq_zero {m : ℕ} (S : Finset (Fin m))
    (r : Fin 3) (color : Fin m → Fin 3)
    (hS : ∀ x, x ∈ S ↔ color x = r) (σ : Equiv.Perm (Fin m))
    (hodd : oddGapCount S σ = 0) :
    EvenColorGapsList (List.ofFn (fun i => color (σ i))) r := by
  unfold EvenColorGapsList
  rw [colorGaps_eq_gapVector S r color hS σ, List.forall_mem_ofFn_iff]
  intro j
  exact gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero hodd j

/-- Isolation by the complement of a color class excludes adjacent positions
of that color. Swapping such an adjacent pair preserves the staircase block. -/
theorem noAdjacentColor_of_isolates_compl (S : Finset (Fin 12)) (r : Fin 3)
    (color : Fin 12 → Fin 3) (hS : ∀ x, x ∈ S ↔ color x = r)
    (σ : Equiv.Perm (Fin 12)) (hiso : Isolates Sᶜ σ) :
    NoAdjacentColorList (List.ofFn (fun i => color (σ i))) r := by
  unfold NoAdjacentColorList
  rw [List.isChain_ofFn]
  intro i hi hpair
  let e : Zpd.PaperM2.CubeFiltration.Edge 12 :=
    ⟨⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩, hi⟩
  have hpos : σ e.pos ∉ Sᶜ := by
    simp only [Finset.mem_compl, not_not]
    exact (hS (σ e.pos)).mpr hpair.1
  have hsucc : σ e.succ ∉ Sᶜ := by
    simp only [Finset.mem_compl, not_not]
    exact (hS (σ e.succ)).mpr hpair.2
  exact Zpd.PaperM2.GapCoverCounterexample.not_isolates_of_outside_edge
    e hpos hsucc hiso

/-- The three colors of a pair of disjoint label classes and their complement. -/
def tripartiteColor (T V : Finset (Fin 12)) (x : Fin 12) : Fin 3 :=
  if x ∈ T then 0 else if x ∈ V then 1 else 2

/-- Membership in the first class is exactly color zero. -/
theorem mem_iff_tripartiteColor_eq_zero (T V : Finset (Fin 12)) (x : Fin 12) :
    x ∈ T ↔ tripartiteColor T V x = 0 := by
  constructor
  · intro hx
    rw [tripartiteColor, ite_eq_left hx]
  · intro hcolor
    by_contra hx
    rw [tripartiteColor, ite_eq_right hx] at hcolor
    by_cases hxV : x ∈ V
    · rw [ite_eq_left hxV] at hcolor
      exact (of_decide_eq_false rfl hcolor).elim
    · rw [ite_eq_right hxV] at hcolor
      exact (of_decide_eq_false rfl hcolor).elim

/-- Under disjointness, membership in the second class is exactly color one. -/
theorem mem_iff_tripartiteColor_eq_one {T V : Finset (Fin 12)}
    (hdisj : Disjoint T V) (x : Fin 12) :
    x ∈ V ↔ tripartiteColor T V x = 1 := by
  constructor
  · intro hxV
    have hxT : x ∉ T := fun hxT => Finset.disjoint_left.mp hdisj hxT hxV
    rw [tripartiteColor, ite_eq_right hxT, ite_eq_left hxV]
  · intro hcolor
    by_contra hxV
    by_cases hxT : x ∈ T
    · rw [tripartiteColor, ite_eq_left hxT] at hcolor
      exact (of_decide_eq_false rfl hcolor).elim
    · rw [tripartiteColor, ite_eq_right hxT, ite_eq_right hxV] at hcolor
      exact (of_decide_eq_false rfl hcolor).elim

/-- Membership in the complementary third class is exactly color two. -/
theorem mem_compl_union_iff_tripartiteColor_eq_two_direct
    (T V : Finset (Fin 12)) (x : Fin 12) :
    x ∈ (T ∪ V)ᶜ ↔ tripartiteColor T V x = 2 := by
  by_cases hxT : x ∈ T
  · rw [tripartiteColor, ite_eq_left hxT]
    constructor
    · intro hx
      exact (Finset.mem_compl.mp hx (Finset.mem_union_left V hxT)).elim
    · intro hcolor
      exact (of_decide_eq_false rfl hcolor).elim
  · by_cases hxV : x ∈ V
    · rw [tripartiteColor, ite_eq_right hxT, ite_eq_left hxV]
      constructor
      · intro hx
        exact (Finset.mem_compl.mp hx (Finset.mem_union_right T hxV)).elim
      · intro hcolor
        exact (of_decide_eq_false rfl hcolor).elim
    · rw [tripartiteColor, ite_eq_right hxT, ite_eq_right hxV]
      constructor
      · intro _hx
        rfl
      · intro _hcolor
        exact Finset.mem_compl.mpr (fun hx => (Finset.mem_union.mp hx).elim hxT hxV)

/-- The complementary union of the second and third classes is the complement
of the first class. -/
theorem union_right_compl_eq_compl_left {T V : Finset (Fin 12)}
    (hdisj : Disjoint T V) : V ∪ (T ∪ V)ᶜ = Tᶜ := by
  ext x
  constructor
  · intro hx
    apply Finset.mem_compl.mpr
    intro hxT
    rcases Finset.mem_union.mp hx with hxV | hxR
    · exact Finset.disjoint_left.mp hdisj hxT hxV
    · exact Finset.mem_compl.mp hxR (Finset.mem_union_left V hxT)
  · intro hx
    by_cases hxV : x ∈ V
    · exact Finset.mem_union_left _ hxV
    · apply Finset.mem_union_right _
      apply Finset.mem_compl.mpr
      intro hxunion
      rcases Finset.mem_union.mp hxunion with hxT | hxV'
      · exact Finset.mem_compl.mp hx hxT
      · exact hxV hxV'

/-- The union of the first class with the third class is the complement of the
second class. -/
theorem union_left_compl_eq_compl_right {T V : Finset (Fin 12)}
    (hdisj : Disjoint T V) : T ∪ (T ∪ V)ᶜ = Vᶜ := by
  ext x
  constructor
  · intro hx
    apply Finset.mem_compl.mpr
    intro hxV
    rcases Finset.mem_union.mp hx with hxT | hxR
    · exact Finset.disjoint_left.mp hdisj hxT hxV
    · exact Finset.mem_compl.mp hxR (Finset.mem_union_right T hxV)
  · intro hx
    by_cases hxT : x ∈ T
    · exact Finset.mem_union_left _ hxT
    · apply Finset.mem_union_right _
      apply Finset.mem_compl.mpr
      intro hxunion
      rcases Finset.mem_union.mp hxunion with hxT' | hxV
      · exact hxT hxT'
      · exact Finset.mem_compl.mp hx hxV

set_option linter.unusedTactic false in
/-- **Exact q=6 root-color geometry.** At a source-supported word of ratio
`lamT`, the gap vector of its own tripartite class is `(1,2,2,2,1)`, and its
complement isolates the word. This strengthens twin-residual isolation without
claiming any scalar equation on an eight-label block. -/
theorem gapVector_and_isolates_compl_of_ratio_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0) (hratio : β σ = lamT * α σ) :
    (∀ j : Fin (T.card + 1), gapVector T σ j =
      (![1, 2, 2, 2, 1] : Fin 5 → ℕ) (Fin.cast (by rw [hTcard]) j)) ∧
      Isolates Tᶜ σ ∧ oddGapCount T σ = 2 ∧ runCoverBound σ T = 7 := by
  obtain ⟨hiso, hVodd, hRodd⟩ :=
    Q6TwinResidualIsolation.complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hα hratio
  let color : Fin 12 → Fin 3 := tripartiteColor T V
  have hcolorT : ∀ x, x ∈ T ↔ color x = 0 := mem_iff_tripartiteColor_eq_zero T V
  have hcolorV : ∀ x, x ∈ V ↔ color x = 1 := mem_iff_tripartiteColor_eq_one hdisj
  have hcolorR : ∀ x, x ∈ (T ∪ V)ᶜ ↔ color x = 2 :=
    mem_compl_union_iff_tripartiteColor_eq_two_direct T V
  have hbal : BalancedColorList (List.ofFn (fun i => color (σ i))) := by
    intro r
    fin_cases r
    · exact (count_color_eq_card T 0 color hcolorT σ).trans hTcard
    · exact (count_color_eq_card V 1 color hcolorV σ).trans hVcard
    · exact (count_color_eq_card (T ∪ V)ᶜ 2 color hcolorR σ).trans hRcard
  have hgeom : ColorGeometryList (List.ofFn (fun i => color (σ i))) := by
    refine ⟨evenColorGaps_of_oddGapCount_eq_zero V 1 color hcolorV σ hVodd,
      evenColorGaps_of_oddGapCount_eq_zero (T ∪ V)ᶜ 2 color hcolorR σ hRodd, ?_⟩
    rcases hiso with hcomp | ⟨hTV, hTRiso⟩
    · left
      have hcompl : Isolates Tᶜ σ := by
        rw [← union_right_compl_eq_compl_left hdisj]
        exact hcomp.1
      exact noAdjacentColor_of_isolates_compl T 0 color hcolorT σ hcompl
    · right
      constructor
      · have hcomplV : Isolates Vᶜ σ := by
          rw [← union_left_compl_eq_compl_right hdisj]
          exact hTRiso.1
        exact noAdjacentColor_of_isolates_compl V 1 color hcolorV σ hcomplV
      · have hcomplR : Isolates ((T ∪ V)ᶜ)ᶜ σ := by
          simpa only [compl_compl] using hTV.1
        exact noAdjacentColor_of_isolates_compl (T ∪ V)ᶜ 2 color hcolorR σ hcomplR
  have hgaps := colorGapsList_eq_of_balanced_geometry
    (List.ofFn (fun i => color (σ i))) (List.length_ofFn) hbal hgeom
  have htransport := colorGaps_eq_gapVector T 0 color hcolorT σ
  have hlist : List.ofFn (gapVector T σ) = List.ofFn ![1, 2, 2, 2, 1] := by
    calc
      List.ofFn (gapVector T σ) = colorGapsList (List.ofFn (fun i => color (σ i))) 0 :=
        htransport.symm
      _ = [1, 2, 2, 2, 1] := hgaps
      _ = List.ofFn ![1, 2, 2, 2, 1] := by rfl
  have hpoint : ∀ j : Fin (T.card + 1), gapVector T σ j =
      (![1, 2, 2, 2, 1] : Fin 5 → ℕ) (Fin.cast (by rw [hTcard]) j) := by
    intro j
    have hget := congrArg (fun l : List ℕ => l[j.val]?) hlist
    have hj : j.val < 5 := by omega; done
    simp only [List.getElem?_ofFn, j.isLt, hj, ↓reduceDIte,
      Fin.eta, Option.some.injEq] at hget
    exact hget
  have hpos : ∀ k : Fin 5, (![1, 2, 2, 2, 1] : Fin 5 → ℕ) k ≠ 0 := by
    intro k
    fin_cases k <;> exact of_decide_eq_false rfl
  have hisol : Isolates Tᶜ σ := by
    apply Zpd.PaperM2.ComplementBoundary.isolates_compl_of_gapVector_succ_ne_zero
    intro i
    rw [hpoint i.succ]
    exact hpos _
  have hmod : List.ofFn (fun j => gapVector T σ j % 2) = [1, 0, 0, 0, 1] := by
    rw [List.ofFn_comp' (gapVector T σ) (fun n : ℕ => n % 2), hlist]
    exact of_decide_eq_true rfl
  have hodd : oddGapCount T σ = 2 := by
    unfold oddGapCount
    rw [← List.sum_ofFn, hmod]
    exact of_decide_eq_true rfl
  have hrun : runCoverBound σ T = 7 := by
    have hid := two_mul_runCoverBound_add_oddGapCount σ T
    rw [hodd, hTcard] at hid
    have harith : 2 * runCoverBound σ T + 2 = 16 := by
      exact hid
    omega; done
  exact ⟨hpoint, hisol, hodd, hrun⟩

/-- **Same-block color exclusion.** A nonzero word of either of the other two
ratio colors cannot share the root's `T`-staircase block. The proof compares
the root's first gap, which is one, with the all-even gap vector forced on an
other-colored word. No synchronization of the three scalars is asserted. -/
theorem eq_zero_of_sameBlock_of_otherRatio_qSix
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
    {σ τ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamT * α σ) (hblock : SameBlock T σ τ)
    (hother : β τ = lamV * α τ ∨ β τ = lamR * α τ) : α τ = 0 := by
  by_contra hτα
  have hroot := gapVector_and_isolates_compl_of_ratio_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hα hratio
  have hTodd : oddGapCount T τ = 0 := by
    rcases hother with hratioV | hratioR
    · obtain ⟨_hiso, hTodd, _hRodd⟩ :=
        Q6TwinResidualIsolation.complementary_or_two_isolatedScalarBlocks_of_ratioV_qSix
          hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
          hT hV hR hne hRneT hRneV hunique hτα hratioV
      exact hTodd
    · obtain ⟨_hiso, hTodd, _hVodd⟩ :=
        Q6TwinResidualIsolation.complementary_or_two_isolatedScalarBlocks_of_ratioR_qSix
          hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
          hT hV hR hne hRneT hRneV hunique hτα hratioR
      exact hTodd
  let j : Fin (T.card + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hzero : gapVector T τ j % 2 = 0 :=
    gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero hTodd j
  rw [← Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hblock] at hzero
  have hone : gapVector T σ j = 1 := by
    rw [hroot.1 j]
    rfl
  rw [hone] at hzero
  exact (of_decide_eq_false rfl hzero).elim

/-- Every word in the root's staircase block is either source-zero or has the
root ratio. This is a pointwise coefficient normal form on the whole block,
obtained by combining same-block exclusion with the canonical three-ratio
trichotomy. -/
theorem eq_zero_or_ratio_of_sameBlock_of_rootRatio_qSix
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
    {σ τ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamT * α σ) (hblock : SameBlock T σ τ) :
    α τ = 0 ∨ β τ = lamT * α τ := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique τ
  rcases hcolors with hratioT | hratioV | hratioR
  · exact Or.inr hratioT
  · left
    exact eq_zero_of_sameBlock_of_otherRatio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hα hratio hblock (Or.inl hratioV)
  · left
    exact eq_zero_of_sameBlock_of_otherRatio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hα hratio hblock (Or.inr hratioR)

end PermutationGeometry

end Zpd.PaperM2.Q6TripartiteColorGeometry
