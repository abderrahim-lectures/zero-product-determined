import Research.Zpd.PaperNullstellensatzM2JointPositionCancellation
import Research.Zpd.PaperNullstellensatzM2MiddlePartition

/-!
# Arbitrary expansions with pairwise-distinct matchings and no triple common cover

If all listed cubes have different label matchings, two cubes detected on the
same set cannot cancel there.  If no three distinct listed cubes have a common
covered set, at most two listed cubes contribute on any one set.  Thus detection
of the whole expansion is exactly the union of its matching-cover families,
with no restriction on the length or depth of the expansion.  Canonical
matching completion then proves middle connectivity.

The remaining alternatives are therefore a repeated matching or a genuine
triple common cover; neither is asserted away here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CommonMatchingTripleFree

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.RepeatedMatching

universe u

variable {F : Type u} [Field F]

/-- Evaluation of a finite signed-cube expansion does not depend on the order
of its terms. -/
lemma evalList_eq_of_perm {m t : ℕ} {Cs Ds : List (CubeTerm F m t)}
    (hperm : Cs.Perm Ds) : evalList Cs = evalList Ds := by
  unfold evalList
  exact List.Perm.sum_eq (hperm.map eval)

/-- **Detection union for a triple-cover-free expansion.**  The `Pairwise`
hypothesis refers to list positions, so in particular equal cube terms cannot
occur twice.  The geometric hypothesis says that no three distinct listed
cubes are all detected on one set. -/
theorem detected_evalList_iff_of_pairwise_ne_of_no_triple_common {m t : ℕ}
    (Cs : List (CubeTerm F m t))
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    (hpair : Cs.Pairwise (fun C D =>
      cubePairs C.edges C.base ≠ cubePairs D.edges D.base))
    (hno : ∀ U : Finset (Fin m), ∀ C ∈ Cs, ∀ D ∈ Cs, ∀ E ∈ Cs,
      C ≠ D → C ≠ E → D ≠ E →
        ¬ (Detected (cubeVec (F := F) C.edges C.base) U ∧
           Detected (cubeVec (F := F) D.edges D.base) U ∧
           Detected (cubeVec (F := F) E.edges E.base) U))
    (U : Finset (Fin m)) :
    Detected (evalList Cs) U ↔ ∃ C ∈ Cs, Detected (eval C) U := by
  constructor
  · exact exists_detected_eval_of_detected_evalList
  · rintro ⟨C, hC, hCdet⟩
    let _ : Std.Symm (fun C D : CubeTerm F m t =>
        cubePairs C.edges C.base ≠ cubePairs D.edges D.base) :=
      { symm := fun _ _ h => h.symm }
    have hnodup : Cs.Nodup := by
      apply List.nodup_iff_pairwise_ne.mpr
      exact hpair.imp (fun {C D} h => by
        intro hCD
        subst D
        exact h rfl)
    by_cases hother : ∃ D ∈ Cs, D ≠ C ∧ Detected (eval D) U
    · obtain ⟨D, hD, hDC, hDdet⟩ := hother
      let tail := (Cs.erase C).erase D
      have hDtail0 : D ∈ Cs.erase C := hnodup.mem_erase_iff.mpr ⟨hDC, hD⟩
      have hperm : Cs.Perm (C :: D :: tail) := by
        apply (List.perm_cons_erase hC).trans
        exact List.Perm.cons C (List.perm_cons_erase hDtail0)
      have htail : ¬ Detected (evalList tail) U := by
        intro hdet
        obtain ⟨E, hE, hEdet⟩ := exists_detected_eval_of_detected_evalList hdet
        have hEtail0 : E ∈ Cs.erase C := List.mem_of_mem_erase hE
        have hEcs : E ∈ Cs := List.mem_of_mem_erase hEtail0
        have hEC : E ≠ C := (hnodup.mem_erase_iff.mp hEtail0).1
        have hED : E ≠ D := ((hnodup.erase C).mem_erase_iff.mp hE).1
        have hCD : C ≠ D := hDC.symm
        have hCE : C ≠ E := hEC.symm
        exact hno U C hC D hD E hEcs hCD hCE hED.symm
          ⟨detected_cubeVec_of_detected_eval C (hcoeff C hC) hCdet,
           detected_cubeVec_of_detected_eval D (hcoeff D hD) hDdet,
           detected_cubeVec_of_detected_eval E (hcoeff E hEcs) hEdet⟩
      have hCD : C ≠ D := hDC.symm
      have hmatchCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base :=
        hpair.forall hC hD hCD
      have hpairDet : Detected (eval C + eval D) U :=
        detected_eval_pair_of_cubePairs_ne C D (hcoeff C hC) (hcoeff D hD)
          hmatchCD hCdet hDdet
      have hsum : Detected ((eval C + eval D) + evalList tail) U :=
        detected_add_left_of_not_detected_right hpairDet htail
      rw [evalList_eq_of_perm hperm]
      simp only [evalList_cons]
      rw [← add_assoc]
      exact hsum
    · let tail := Cs.erase C
      have htail : ¬ Detected (evalList tail) U := by
        intro hdet
        obtain ⟨D, hDtail, hDdet⟩ := exists_detected_eval_of_detected_evalList hdet
        have hDcs : D ∈ Cs := List.mem_of_mem_erase hDtail
        have hDC : D ≠ C := (hnodup.mem_erase_iff.mp hDtail).1
        exact hother ⟨D, hDcs, hDC, hDdet⟩
      have hsum : Detected (eval C + evalList tail) U :=
        detected_add_left_of_not_detected_right hCdet htail
      have hperm : Cs.Perm (C :: tail) := List.perm_cons_erase hC
      rw [evalList_eq_of_perm hperm, evalList_cons]
      exact hsum

/-- The same hypotheses identify detection with the union of the pair-matching
cover families. -/
theorem matchingFamilyDetected_evalList_of_pairwise_ne_of_no_triple_common {m t : ℕ}
    (Cs : List (CubeTerm F m t))
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    (hpair : Cs.Pairwise (fun C D =>
      cubePairs C.edges C.base ≠ cubePairs D.edges D.base))
    (hno : ∀ U : Finset (Fin m), ∀ C ∈ Cs, ∀ D ∈ Cs, ∀ E ∈ Cs,
      C ≠ D → C ≠ E → D ≠ E →
        ¬ (Detected (cubeVec (F := F) C.edges C.base) U ∧
           Detected (cubeVec (F := F) D.edges D.base) U ∧
           Detected (cubeVec (F := F) E.edges E.base) U)) :
    MatchingFamilyDetected (evalList Cs)
      (Cs.toFinset.image (fun C => cubePairs C.edges C.base)) := by
  intro U
  rw [detected_evalList_iff_of_pairwise_ne_of_no_triple_common Cs hcoeff hpair hno U]
  constructor
  · rintro ⟨C, hC, hCdet⟩
    refine ⟨cubePairs C.edges C.base, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hC)
    · exact (matchingDetected_cubeVec C.disjoint C.base U).mp
        (detected_cubeVec_of_detected_eval C (hcoeff C hC) hCdet)
  · rintro ⟨P, hP, hPcover⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hP
    have hCcs : C ∈ Cs := List.mem_toFinset.mp hC
    refine ⟨C, hCcs, ?_⟩
    apply (detected_smul_iff_of_ne_zero (hcoeff C hCcs) U).mpr
    exact (matchingDetected_cubeVec C.disjoint C.base U).mpr hPcover

/-- **Arbitrary-length, arbitrary-depth connectivity.**  Pairwise-distinct
matchings with no triple common cover form a detection-union family, so the
existing common-middle-cover construction for pair matchings applies. -/
theorem middleConnected_evalList_of_pairwise_ne_of_no_triple_common {q t : ℕ}
    (Cs : List (CubeTerm F (2 * q) t))
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    (hpair : Cs.Pairwise (fun C D =>
      cubePairs C.edges C.base ≠ cubePairs D.edges D.base))
    (hno : ∀ U : Finset (Fin (2 * q)), ∀ C ∈ Cs, ∀ D ∈ Cs, ∀ E ∈ Cs,
      C ≠ D → C ≠ E → D ≠ E →
        ¬ (Detected (cubeVec (F := F) C.edges C.base) U ∧
           Detected (cubeVec (F := F) D.edges D.base) U ∧
           Detected (cubeVec (F := F) E.edges E.base) U)) :
    MiddleConnected (evalList Cs) q (q + 1) := by
  apply middleConnected_of_pairMatchingFamilyDetected
    (Ms := Cs.toFinset.image (fun C => cubePairs C.edges C.base))
  · intro P hP
    obtain ⟨C, _hC, rfl⟩ := Finset.mem_image.mp hP
    exact pairMatching_cubePairs C.disjoint C.base
  · exact matchingFamilyDetected_evalList_of_pairwise_ne_of_no_triple_common
      Cs hcoeff hpair hno

/-- Even-boundary partition proportionality for the same arbitrary-length
class.  In particular, the depth-four specialization applies at `(7,10)`. -/
theorem exists_smul_of_partitionProp_evalList_of_pairwise_ne_of_no_triple_common
    {q t : ℕ} (hq : 1 ≤ q) (Cs : List (CubeTerm F (2 * q) t))
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp (evalList Cs) β (q + 2))
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    (hpair : Cs.Pairwise (fun C D =>
      cubePairs C.edges C.base ≠ cubePairs D.edges D.base))
    (hno : ∀ U : Finset (Fin (2 * q)), ∀ C ∈ Cs, ∀ D ∈ Cs, ∀ E ∈ Cs,
      C ≠ D → C ≠ E → D ≠ E →
        ¬ (Detected (cubeVec (F := F) C.edges C.base) U ∧
           Detected (cubeVec (F := F) D.edges D.base) U ∧
           Detected (cubeVec (F := F) E.edges E.base) U)) :
    ∃ lam : F, β = lam • evalList Cs := by
  have hmid : MiddleConnected (evalList Cs) q (q + 1) :=
    middleConnected_evalList_of_pairwise_ne_of_no_triple_common Cs hcoeff hpair hno
  exact Zpd.PaperM2.MiddlePartition.exists_smul_of_partitionProp_of_middleConnected_even
    hq hmid hP

/-- Matrix zero-locus form of the preceding theorem, with the corrected
conclusion `β = lam • α`. -/
theorem exists_smul_of_zeroLocus_evalList_of_pairwise_ne_of_no_triple_common
    {q t : ℕ} (hq : 1 ≤ q) (Cs : List (CubeTerm F (2 * q) t))
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hZ : ZPm F (2 * q) (q + 2) (evalList Cs) ⊆ ZPm F (2 * q) (q + 2) β)
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    (hpair : Cs.Pairwise (fun C D =>
      cubePairs C.edges C.base ≠ cubePairs D.edges D.base))
    (hno : ∀ U : Finset (Fin (2 * q)), ∀ C ∈ Cs, ∀ D ∈ Cs, ∀ E ∈ Cs,
      C ≠ D → C ≠ E → D ≠ E →
        ¬ (Detected (cubeVec (F := F) C.edges C.base) U ∧
           Detected (cubeVec (F := F) D.edges D.base) U ∧
           Detected (cubeVec (F := F) E.edges E.base) U)) :
    ∃ lam : F, β = lam • evalList Cs := by
  have hmid : MiddleConnected (evalList Cs) q (q + 1) :=
    middleConnected_evalList_of_pairwise_ne_of_no_triple_common Cs hcoeff hpair hno
  exact Zpd.PaperM2.MiddlePartition.exists_smul_of_zeroLocus_of_middleConnected_even
    hq hmid hZ

end Zpd.PaperM2.CommonMatchingTripleFree
