import Research.Zpd.PaperNullstellensatzM2ThreeCubeCommonMatching

/-!
# Repeated common matchings and isolated label positions

This module extends the forcing-label argument from two cubes to an arbitrary
finite expansion with one distinguished cube.  All cubes have the same label
matching.  If the distinguished cube's possible positions of a label are
disjoint from those of every other cube, then no other cube has a support word
in the distinguished cube's block on a retained set containing that label.
Consequently the distinguished cube's nonzero block sum survives the whole
sum, and the forcing-label hub theorem proves middle connectivity.

No enumeration or additional existence axiom is used.  The disjoint-position
hypothesis is explicit; expansions without such an isolated label position are
not covered.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.RepeatedMatching

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.TwoCubeConnectivity

universe u

variable {F : Type u} [Field F]

/-- Detection of a finite signed-cube expansion detects at least one of its
constituents.  This is the list form of `detected_add_cases`. -/
lemma exists_detected_eval_of_detected_evalList {m t : ℕ}
    {Cs : List (CubeTerm F m t)} {U : Finset (Fin m)}
    (hdet : Detected (evalList Cs) U) :
    ∃ C ∈ Cs, Detected (eval C) U := by
  induction Cs with
  | nil =>
      rw [evalList_nil] at hdet
      obtain ⟨σ, hσ⟩ := hdet
      exact (hσ (partSum_zero U σ)).elim
  | cons C Cs ih =>
      rw [evalList_cons] at hdet
      rcases Zpd.PaperM2.SupportSurgery.detected_add_cases hdet with hC | hCs
      · exact ⟨C, List.mem_cons_self, hC⟩
      · obtain ⟨D, hD, hDdet⟩ := ih hCs
        exact ⟨D, List.mem_cons_of_mem C hD, hDdet⟩

/-- If every nonzero signed constituent has the prescribed label matching,
then every detected set of their sum covers that matching. -/
lemma pairCover_of_detected_evalList_of_common_matching {m t : ℕ}
    {Cs : List (CubeTerm F m t)} {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0)
    {U : Finset (Fin m)} (hdet : Detected (evalList Cs) U) :
    PairCover P U := by
  obtain ⟨C, hC, hCdet⟩ := exists_detected_eval_of_detected_evalList hdet
  have hunsigned : Detected (cubeVec (F := F) C.edges C.base) U :=
    detected_cubeVec_of_detected_eval C (hcoeff C hC) hCdet
  rw [← hmatch C hC]
  exact (matchingDetected_cubeVec C.disjoint C.base U).mp hunsigned

/-- **Isolated-position survival.**  Let `C` and every cube in `Cs` have the
same label matching `P`.  Suppose the possible support positions of `r` in
`C` are disjoint from those in every cube of `Cs`.  On any `P`-cover `U`
containing `r`, a nonzero block sum of `C` cannot meet a support word of any
other term: `SameBlock` fixes the position of the retained label `r`.  Hence
the whole expansion detects `U`. -/
theorem detected_eval_add_evalList_of_isolated_posImage {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    (P : Finset (Finset (Fin m))) (r : Fin m)
    (hCmatch : cubePairs C.edges C.base = P)
    (hCcoeff : C.coeff ≠ 0)
    (hisolated : ∀ D ∈ Cs,
      Disjoint (posImage (F := F) C.edges C.base r)
        (posImage (F := F) D.edges D.base r))
    {U : Finset (Fin m)} (hUcover : PairCover P U) (hrU : r ∈ U) :
    Detected (eval C + evalList Cs) U := by
  have hCpair : PairCover (cubePairs C.edges C.base) U := by
    rw [hCmatch]
    exact hUcover
  have hCunsigned : Detected (cubeVec (F := F) C.edges C.base) U :=
    (matchingDetected_cubeVec C.disjoint C.base U).mpr hCpair
  obtain ⟨σ, hσ⟩ := hCunsigned
  obtain ⟨τ, hστ, hτ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hσ
  have hτpart : partSum (cubeVec (F := F) C.edges C.base) U τ ≠ 0 := by
    rw [← partSum_congr (cubeVec (F := F) C.edges C.base) hστ]
    exact hσ
  have htail : partSum (evalList Cs) U τ = 0 := by
    rw [partSum_evalList]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
    have hDzero : partSum (cubeVec (F := F) D.edges D.base) U τ = 0 := by
      by_contra hDne
      obtain ⟨ρ, hτρ, hρ⟩ :=
        Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hDne
      have hpos : τ.symm r = ρ.symm r :=
        Zpd.PaperM2.PartitionKernel.symm_eq_of_sameBlock_of_mem hτρ hrU
      have hdC : (τ.symm r).val ∈ posImage (F := F) C.edges C.base r :=
        mem_posImage.mpr ⟨τ, hτ, rfl⟩
      have hdD : (τ.symm r).val ∈ posImage (F := F) D.edges D.base r := by
        apply mem_posImage.mpr
        exact ⟨ρ, hρ, congrArg Fin.val hpos.symm⟩
      exact (Finset.disjoint_left.mp (hisolated D hD) hdC) hdD
    rw [hDzero, mul_zero]
  refine ⟨τ, ?_⟩
  rw [partSum_add, htail, add_zero]
  unfold eval
  rw [partSum_smul]
  exact mul_ne_zero hCcoeff hτpart

/-- **Arbitrary-length common-matching connectivity.**  An isolated support
position image supplies a forcing label for the common matching.  Every
detected middle set covers that matching, so the canonical forcing-label hub
criterion gives a connected detected middle graph. -/
theorem middleConnected_eval_add_evalList_of_isolated_posImage {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (r : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hisolated : ∀ D ∈ Cs,
      Disjoint (posImage (F := F) C.edges C.base r)
        (posImage (F := F) D.edges D.base r)) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  have hP : P = cubePairs C.edges C.base :=
    (hmatch C List.mem_cons_self).symm
  subst P
  have hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected (eval C + evalList Cs) U → PairCover (cubePairs C.edges C.base) U := by
    intro U _hUcard hUdet
    apply pairCover_of_detected_evalList_of_common_matching
      (Cs := C :: Cs) hmatch hcoeff
    rwa [evalList_cons]
  apply Zpd.PaperM2.TwoCubeHub.middleConnected_of_pairCover_forcing_label
    (pairMatching_cubePairs C.disjoint C.base) hsub r
  intro U _hUcard hUcover hrU
  apply detected_eval_add_evalList_of_isolated_posImage
    C Cs (cubePairs C.edges C.base) r (hmatch C List.mem_cons_self)
    (hcoeff C List.mem_cons_self) hisolated hUcover hrU

/-- **Private-position survival.**  It suffices for one possible position `d`
of `r` in the distinguished cube to be absent from the position image of every
other cube.  A support word of `C` at `d` has nonzero block sum on every cover,
and no other term has a support word in that block when `r` is retained. -/
theorem detected_eval_add_evalList_of_private_posImage {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    (P : Finset (Finset (Fin m))) (r : Fin m)
    (hCmatch : cubePairs C.edges C.base = P)
    (hCcoeff : C.coeff ≠ 0)
    (hprivate : ∃ d : ℕ, d ∈ posImage (F := F) C.edges C.base r ∧
      ∀ D ∈ Cs, d ∉ posImage (F := F) D.edges D.base r)
    {U : Finset (Fin m)} (hUcover : PairCover P U) (hrU : r ∈ U) :
    Detected (eval C + evalList Cs) U := by
  obtain ⟨d, hdC, hprivate⟩ := hprivate
  obtain ⟨τ, hτ, hdτ⟩ := mem_posImage.mp hdC
  have hCpair : PairCover (cubePairs C.edges C.base) U := by
    rw [hCmatch]
    exact hUcover
  have hCcover : EdgeCover C.edges C.base U :=
    Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs hCpair
  have hτpart : partSum (cubeVec (F := F) C.edges C.base) U τ ≠ 0 := by
    rw [Zpd.PaperM2.CubeBlockSign.partSum_cubeVec_eq_apply_of_support
      C.disjoint C.base τ U hCcover hτ]
    exact hτ
  have htail : partSum (evalList Cs) U τ = 0 := by
    rw [partSum_evalList]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
    have hDzero : partSum (cubeVec (F := F) D.edges D.base) U τ = 0 := by
      by_contra hDne
      obtain ⟨ρ, hτρ, hρ⟩ :=
        Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hDne
      have hpos : τ.symm r = ρ.symm r :=
        Zpd.PaperM2.PartitionKernel.symm_eq_of_sameBlock_of_mem hτρ hrU
      have hdD : d ∈ posImage (F := F) D.edges D.base r := by
        apply mem_posImage.mpr
        refine ⟨ρ, hρ, ?_⟩
        calc
          (ρ.symm r).val = (τ.symm r).val := congrArg Fin.val hpos.symm
          _ = d := hdτ
      exact hprivate D hD hdD
    rw [hDzero, mul_zero]
  refine ⟨τ, ?_⟩
  rw [partSum_add, htail, add_zero]
  unfold eval
  rw [partSum_smul]
  exact mul_ne_zero hCcoeff hτpart

/-- **Common-matching connectivity from a private position.**  This weakens
the isolated-image hypothesis to one possible position of one label in one
cube which occurs in no other cube's support. -/
theorem middleConnected_eval_add_evalList_of_private_posImage {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (r : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hprivate : ∃ d : ℕ, d ∈ posImage (F := F) C.edges C.base r ∧
      ∀ D ∈ Cs, d ∉ posImage (F := F) D.edges D.base r) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  have hP : P = cubePairs C.edges C.base :=
    (hmatch C List.mem_cons_self).symm
  subst P
  have hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected (eval C + evalList Cs) U → PairCover (cubePairs C.edges C.base) U := by
    intro U _hUcard hUdet
    apply pairCover_of_detected_evalList_of_common_matching
      (Cs := C :: Cs) hmatch hcoeff
    rwa [evalList_cons]
  apply Zpd.PaperM2.TwoCubeHub.middleConnected_of_pairCover_forcing_label
    (pairMatching_cubePairs C.disjoint C.base) hsub r
  intro U _hUcard hUcover hrU
  apply detected_eval_add_evalList_of_private_posImage
    C Cs (cubePairs C.edges C.base) r (hmatch C List.mem_cons_self)
    (hcoeff C List.mem_cons_self) hprivate hUcover hrU

/-- **Moved-free-label connectivity for arbitrarily many cubes.**  If `r` is
unpaired in every cube, its position image in each cube is a singleton.  A
different fixed position in the distinguished cube and every other term is
therefore a private position, so the preceding theorem applies. -/
theorem middleConnected_eval_add_evalList_of_free_label_position {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (r : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hfree : ∀ D ∈ C :: Cs, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ)
    (hposition : ∀ D ∈ Cs, C.base.symm r ≠ D.base.symm r) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply middleConnected_eval_add_evalList_of_private_posImage
    C Cs P r hmatch hcoeff
  refine ⟨(C.base.symm r).val, ?_, ?_⟩
  · rw [posImage_eq_of_unpaired C.disjoint C.base (hfree C List.mem_cons_self)]
    exact Finset.mem_singleton_self (C.base.symm r).val
  · intro D hD hd
    have hDfree := hfree D (List.mem_cons_of_mem C hD)
    rw [posImage_eq_of_unpaired D.disjoint D.base hDfree] at hd
    have hval : (C.base.symm r).val = (D.base.symm r).val :=
      Finset.mem_singleton.mp hd
    exact hposition D hD (Fin.ext hval)

end Zpd.PaperM2.RepeatedMatching
