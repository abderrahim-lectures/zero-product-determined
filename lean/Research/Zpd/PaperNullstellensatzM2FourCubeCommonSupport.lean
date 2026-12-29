import Research.Zpd.PaperNullstellensatzM2FourCubeGeometry
import Research.Zpd.PaperNullstellensatzM2MinimumTransversal
import Research.Zpd.PaperNullstellensatzM2ThreeCubePrivate
import Research.Zpd.PaperNullstellensatzM2ThreeCubeHigher

/-!
# Coefficient collapse for common-matching cubes with common position images

The four-cube matching classification leaves a common-matching branch.  This
module closes the further subbranch in which every cube has the same position
image as a fixed reference cube.  The existing three-cube privacy geometry
then makes every unsigned cube a nonzero scalar multiple of the reference
cube.  Aggregating those identities over a list permits arbitrary internal
cancellation and zero signed coefficients.

For depth-three cubes, higher detection gives a particularly strong
consequence.  An explicit minimum transversal of the common three-pair
matching would detect every nonzero scalar multiple of the reference cube, so
the aggregate scalar must vanish.  Thus the whole expansion is identically
zero in this subbranch.  No assertion is made when the position images differ,
and no minimum-transversal uniformity is used as a cross-matching cancellation
argument.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeCommonSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeGeometry

universe u
variable {F : Type u} [Field F]

/-- A finite common-matching expansion whose terms all have the reference
cube's position images collapses to one scalar cube.  The proof aggregates
the actual coefficient vectors, so zero terms and cancellation in the tail
require no separate hypotheses. -/
theorem exists_smul_evalList_of_commonMatching_of_posImage_eq {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    (hmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base)
    (himg : ∀ D ∈ Cs, ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    ∃ k : F, evalList Cs = k • cubeVec (F := F) C.edges C.base := by
  induction Cs with
  | nil =>
      refine ⟨0, ?_⟩
      rw [evalList_nil, zero_smul]
  | cons D Cs ih =>
      have hmatchTail : ∀ E ∈ Cs,
          cubePairs C.edges C.base = cubePairs E.edges E.base := by
        intro E hE
        exact hmatch E (List.mem_cons_of_mem D hE)
      have himgTail : ∀ E ∈ Cs, ∀ r, posImage (F := F) C.edges C.base r =
          posImage (F := F) E.edges E.base r := by
        intro E hE
        exact himg E (List.mem_cons_of_mem D hE)
      obtain ⟨k, hk⟩ := ih hmatchTail himgTail
      obtain ⟨s, _hs, hDs⟩ :=
        Zpd.PaperM2.ThreeCubePrivate.cubeVec_eq_smul_of_posImage_eq
          C.disjoint D.disjoint C.base D.base
          (hmatch D List.mem_cons_self) (himg D List.mem_cons_self)
      refine ⟨D.coeff * s + k, ?_⟩
      rw [evalList_cons, hk]
      unfold eval
      rw [hDs, smul_smul, add_smul]

/-- Four signed cubes with one common matching and common position images have
an exact one-cube coefficient expansion.  This is the four-cube specialization
of the arbitrary-list aggregation theorem. -/
theorem exists_smul_fourCube_of_commonMatching_of_posImage_eq {m t : ℕ}
    (C D E G : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base)
    (himgD : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r)
    (himgE : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r)
    (himgG : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) G.edges G.base r) :
    ∃ k : F, eval C + eval D + eval E + eval G =
      k • cubeVec (F := F) C.edges C.base := by
  have hmatch : ∀ X ∈ [C, D, E, G],
      cubePairs C.edges C.base = cubePairs X.edges X.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact hCD
    · exact hCE
    · exact hCG
  have himg : ∀ X ∈ [C, D, E, G], ∀ r,
      posImage (F := F) C.edges C.base r = posImage (F := F) X.edges X.base r := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · intro r
      rfl
    · exact himgD
    · exact himgE
    · exact himgG
  obtain ⟨k, hk⟩ := exists_smul_evalList_of_commonMatching_of_posImage_eq
    C [C, D, E, G] hmatch himg
  refine ⟨k, ?_⟩
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hk

/-- An arbitrary signed cube plus a common-position-image expansion is
middle-connected at every depth.  Collapsing the list leaves two signed cubes;
this remains valid when the aggregate scalar or any input coefficient is zero. -/
theorem middleConnected_eval_add_evalList_of_commonMatching_of_posImage_eq
    {q t : ℕ} (C D : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (hmatch : ∀ E ∈ Cs, cubePairs D.edges D.base = cubePairs E.edges E.base)
    (himg : ∀ E ∈ Cs, ∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) E.edges E.base r) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  obtain ⟨k, hk⟩ := exists_smul_evalList_of_commonMatching_of_posImage_eq
    D Cs hmatch himg
  let K : CubeTerm F (2 * q) t := { D with coeff := k }
  have hKeval : eval K = k • cubeVec (F := F) D.edges D.base := rfl
  rw [hk, ← hKeval]
  exact Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general C K

/-- Only three cubes in a four-cube sum need to share the reference matching
and position images for connectivity: the fourth cube is completely arbitrary.
The common three collapse to one signed cube, and the two-cube theorem finishes. -/
theorem middleConnected_fourCube_of_three_commonMatching_posImage_eq {q t : ℕ}
    (C D E G : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (himgD : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r)
    (himgE : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hmatch : ∀ X ∈ [C, D, E],
      cubePairs C.edges C.base = cubePairs X.edges X.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · rfl
    · exact hCD
    · exact hCE
  have himg : ∀ X ∈ [C, D, E], ∀ r,
      posImage (F := F) C.edges C.base r = posImage (F := F) X.edges X.base r := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · intro r
      rfl
    · exact himgD
    · exact himgE
  have hconn := middleConnected_eval_add_evalList_of_commonMatching_of_posImage_eq
    G C [C, D, E] hmatch himg
  have hsum : eval G + evalList [C, D, E] = eval C + eval D + eval E + eval G := by
    calc
      eval G + evalList [C, D, E] = eval G + (eval C + (eval D + (eval E + 0))) := rfl
      _ = eval C + eval D + eval E + eval G := by abel
  rwa [hsum] at hconn

/-- In depth three, higher detection forces a common-position-image expansion
to be the zero function.  The displayed binary choice of endpoints gives a
three-label cover of the common matching; a nonzero aggregate scalar would be
detected there and contradict higher detection. -/
theorem evalList_eq_zero_of_higherDetected_of_commonMatching_of_posImage_eq
    {q : ℕ} (C : CubeTerm F (2 * q) 3) (Cs : List (CubeTerm F (2 * q) 3))
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected (evalList Cs) T → 3 < T.card)
    (hmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base)
    (himg : ∀ D ∈ Cs, ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    evalList Cs = 0 := by
  obtain ⟨k, hk⟩ := exists_smul_evalList_of_commonMatching_of_posImage_eq
    C Cs hmatch himg
  let P : Finset (Finset (Fin (2 * q))) := cubePairs C.edges C.base
  have hP : PairMatching P := by
    dsimp only [P]
    exact pairMatching_cubePairs C.disjoint C.base
  have hPcard : P.card = 3 := by
    dsimp only [P]
    exact card_cubePairs_three C
  let x : Fin 3 → Bool := fun _ => false
  let T : Finset (Fin (2 * q)) := choiceSet (matchingEndpoints P hP hPcard) x
  have hTcard : T.card = 3 := by
    dsimp only [T]
    exact choiceSet_card P hP hPcard x
  have hTcover : PairCover P T := by
    dsimp only [T]
    exact pairCover_choiceSet_self P hP hPcard x
  have hCdet : Detected (cubeVec (F := F) C.edges C.base) T := by
    apply (matchingDetected_cubeVec C.disjoint C.base T).mpr
    exact hTcover
  by_cases hkzero : k = 0
  · rw [hk, hkzero, zero_smul]
  · have hdet : Detected (evalList Cs) T := by
      rw [hk]
      exact (detected_smul_iff_of_ne_zero hkzero T).mpr hCdet
    have hgt : 3 < T.card := hhigher T hdet
    have hfalse : False := by
      rw [hTcard] at hgt
      exact (Nat.lt_irrefl 3) hgt
    exact hfalse.elim

/-- The four-cube higher-detected common-support branch is not merely connected:
its entire signed coefficient vector cancels to zero. -/
theorem eval_fourCube_eq_zero_of_higherDetected_of_commonMatching_of_posImage_eq
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base)
    (himgD : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r)
    (himgE : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r)
    (himgG : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) G.edges G.base r) :
    eval C + eval D + eval E + eval G = 0 := by
  have hmatch : ∀ X ∈ [C, D, E, G],
      cubePairs C.edges C.base = cubePairs X.edges X.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact hCD
    · exact hCE
    · exact hCG
  have himg : ∀ X ∈ [C, D, E, G], ∀ r,
      posImage (F := F) C.edges C.base r = posImage (F := F) X.edges X.base r := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · intro r
      rfl
    · exact himgD
    · exact himgE
    · exact himgG
  have hsum : evalList [C, D, E, G] = eval C + eval D + eval E + eval G := by
    calc
      evalList [C, D, E, G] = eval C + (eval D + (eval E + (eval G + 0))) := rfl
      _ = eval C + eval D + eval E + eval G := by abel
  have hhigherList : ∀ T : Finset (Fin (2 * q)),
      Detected (evalList [C, D, E, G]) T → 3 < T.card := by
    intro T hdet
    apply hhigher T
    rwa [hsum] at hdet
  have hzero := evalList_eq_zero_of_higherDetected_of_commonMatching_of_posImage_eq
    C [C, D, E, G] hhigherList hmatch himg
  rw [← hsum]
  exact hzero

end Zpd.PaperM2.FourCubeCommonSupport
