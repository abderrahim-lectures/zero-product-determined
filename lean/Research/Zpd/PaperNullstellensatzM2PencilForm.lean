import Research.Zpd.PaperNullstellensatzM2PencilUnits
import Research.Zpd.PaperNullstellensatzM2MultilinearZeroLocus

/-!
# The multilinear staircase-pencil form

`pencilEvalMap` is matrix evaluation composed with the linear pencil matrices.
For positive word length it is always a scalar multiple of `E_{0,|U|}`.
`pencilForm` is the corresponding scalar entry.  At `rankPoint σ` it is
exactly `partSum h U σ`, so the scalar multilinear zero-locus theorem yields
the staircase block equations without any polynomial-coefficient argument.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.MultilinearZeroLocus

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The ordered word product as a multilinear map on matrix tuples. -/
noncomputable def wordMapPm (σ : Equiv.Perm (Fin m)) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => Matrix (Fin d) (Fin d) F)
      (Matrix (Fin d) (Fin d) F) :=
  MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin F m
    (Matrix (Fin d) (Fin d) F))

@[simp] lemma wordMapPm_apply (σ : Equiv.Perm (Fin m))
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    wordMapPm (F := F) (d := d) σ x = wordEvalPm F m d σ x := by
  simp only [wordMapPm, MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  exact listProd_eq_wordProd m (fun i => x (σ i))

/-- Evaluation of a coefficient vector as a matrix-valued multilinear map. -/
noncomputable def evalMapPm (h : Equiv.Perm (Fin m) → F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => Matrix (Fin d) (Fin d) F)
      (Matrix (Fin d) (Fin d) F) :=
  ∑ σ : Equiv.Perm (Fin m), h σ • wordMapPm (F := F) (d := d) σ

@[simp] lemma evalMapPm_apply (h : Equiv.Perm (Fin m) → F)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    evalMapPm (F := F) (d := d) h x = evalPm F m d h x := by
  simp only [evalMapPm, evalPm, MultilinearMap.sum_apply,
    MultilinearMap.smul_apply, wordMapPm_apply]

/-- Matrix evaluation restricted to the linear staircase-pencil family. -/
noncomputable def pencilEvalMap (U : Finset (Fin m)) (hs : U.card < d)
    (h : Equiv.Perm (Fin m) → F) :
    MultilinearMap (RingHom.id F)
      (fun _ : Fin m => (Fin (U.card + 1) → F)) (Matrix (Fin d) (Fin d) F) :=
  (evalMapPm (F := F) (d := d) h).compLinearMap (pencilMatrixLM U hs)

@[simp] lemma pencilEvalMap_apply (U : Finset (Fin m)) (hs : U.card < d)
    (h : Equiv.Perm (Fin m) → F)
    (v : Fin m → (Fin (U.card + 1) → F)) :
    pencilEvalMap U hs h v =
      evalPm F m d h (fun i => pencilMatrixLM U hs i (v i)) := by
  simp only [pencilEvalMap, MultilinearMap.compLinearMap_apply, evalMapPm_apply]

/-- The scalar `(0,|U|)` entry of staircase-pencil evaluation. -/
noncomputable def pencilForm (U : Finset (Fin m)) (hs : U.card < d)
    (h : Equiv.Perm (Fin m) → F) :
    MultilinearMap (RingHom.id F)
      (fun _ : Fin m => (Fin (U.card + 1) → F)) F :=
  (Matrix.entryLinearMap F F (zeroIdx U hs) (cardIdx U hs)).compMultilinearMap
    (pencilEvalMap U hs h)

@[simp] lemma pencilForm_apply (U : Finset (Fin m)) (hs : U.card < d)
    (h : Equiv.Perm (Fin m) → F)
    (v : Fin m → (Fin (U.card + 1) → F)) :
    pencilForm U hs h v =
      (evalPm F m d h (fun i => pencilMatrixLM U hs i (v i)))
        (zeroIdx U hs) (cardIdx U hs) := by
  simp only [pencilForm, LinearMap.compMultilinearMap_apply,
    Matrix.entryLinearMap_apply, pencilEvalMap_apply]

/-- Expansion of matrix evaluation over all coordinate choices. -/
lemma evalMapPm_pencil_expand (U : Finset (Fin m)) (hs : U.card < d)
    (h : Equiv.Perm (Fin m) → F) (v : Fin m → (Fin (U.card + 1) → F)) :
    evalMapPm (F := F) (d := d) h (fun i => pencilMatrixLM U hs i (v i)) =
      ∑ r : Fin m → Fin (U.card + 1), (∏ i, v i (r i)) •
        evalMapPm (F := F) (d := d) h (fun i => pencilUnit U hs i (r i)) := by
  classical
  simp only [pencilMatrixLM_apply]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]

/-- For positive word length, every pencil evaluation is supported on the
single matrix unit `E_{0,|U|}`. -/
lemma pencilEvalMap_eq_smul {m : ℕ} (U : Finset (Fin (m + 1))) (hs : U.card < d)
    (h : Equiv.Perm (Fin (m + 1)) → F)
    (v : Fin (m + 1) → (Fin (U.card + 1) → F)) :
    pencilEvalMap U hs h v = pencilForm U hs h v •
      mu F d (zeroIdx U hs) (cardIdx U hs) := by
  classical
  choose a ha using fun r : Fin (m + 1) → Fin (U.card + 1) =>
    evalPm_pencilUnit_exists_smul h U r hs
  let A : F := ∑ r : Fin (m + 1) → Fin (U.card + 1), (∏ i, v i (r i)) * a r
  have hA : pencilEvalMap U hs h v = A • mu F d (zeroIdx U hs) (cardIdx U hs) := by
    calc
      pencilEvalMap U hs h v =
          evalMapPm (F := F) (d := d) h (fun i => pencilMatrixLM U hs i (v i)) := by
        rw [pencilEvalMap_apply, evalMapPm_apply]
      _ = ∑ r : Fin (m + 1) → Fin (U.card + 1), (∏ i, v i (r i)) •
          evalMapPm (F := F) (d := d) h (fun i => pencilUnit U hs i (r i)) :=
        evalMapPm_pencil_expand U hs h v
      _ = ∑ r : Fin (m + 1) → Fin (U.card + 1), (∏ i, v i (r i)) •
          (a r • mu F d (zeroIdx U hs) (cardIdx U hs)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [evalMapPm_apply, ha r]
      _ = ∑ r : Fin (m + 1) → Fin (U.card + 1),
          ((∏ i, v i (r i)) * a r) • mu F d (zeroIdx U hs) (cardIdx U hs) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [smul_smul]
      _ = A • mu F d (zeroIdx U hs) (cardIdx U hs) := by
        dsimp only [A]
        rw [Finset.sum_smul]
  have hform : pencilForm U hs h v = A := by
    rw [pencilForm_apply, ← pencilEvalMap_apply, hA]
    simp only [Matrix.smul_apply, mu_apply_same, smul_eq_mul, mul_one]
  rw [hA, hform]

/-- The scalar pencil forms inherit zero-locus inclusion from matrix
 evaluation. -/
lemma pencilForm_zeroLocus {m : ℕ} (f g : Equiv.Perm (Fin (m + 1)) → F)
    (hZ : ZPm F (m + 1) d f ⊆ ZPm F (m + 1) d g)
    (U : Finset (Fin (m + 1))) (hs : U.card < d)
    (v : Fin (m + 1) → (Fin (U.card + 1) → F)) :
    pencilForm U hs f v = 0 → pencilForm U hs g v = 0 := by
  intro hv
  have hf : evalPm F (m + 1) d f (fun i => pencilMatrixLM U hs i (v i)) =
      (0 : Matrix (Fin d) (Fin d) F) := by
    rw [← pencilEvalMap_apply, pencilEvalMap_eq_smul, hv, zero_smul]
  have hg : evalPm F (m + 1) d g (fun i => pencilMatrixLM U hs i (v i)) =
      (0 : Matrix (Fin d) (Fin d) F) := hZ hf
  apply smul_mu_eq_zero F (a := zeroIdx U hs) (b := cardIdx U hs)
  rw [← pencilEvalMap_eq_smul, pencilEvalMap_apply]
  exact hg

/-- At the basis-vector point attached to `σ`, the scalar pencil form is
exactly the staircase block sum. -/
lemma pencilForm_rankPoint {m : ℕ} (U : Finset (Fin (m + 1)))
    (σ : Equiv.Perm (Fin (m + 1))) (hs : U.card < d)
    (h : Equiv.Perm (Fin (m + 1)) → F) :
    pencilForm U hs h (rankPoint U σ) = partSum h U σ := by
  rw [pencilForm_apply, evalPm_rankPoint]
  simp only [Matrix.smul_apply, mu_apply_same, smul_eq_mul, mul_one]

/-- Zero-locus inclusion gives one scalar for all blocks of a fixed `U`, in
positive word length. -/
lemma exists_partSum_eq_smul_of_zeroLocus {m : ℕ}
    (f g : Equiv.Perm (Fin (m + 1)) → F)
    (hZ : ZPm F (m + 1) d f ⊆ ZPm F (m + 1) d g)
    (U : Finset (Fin (m + 1))) (hs : U.card < d) :
    ∃ lam : F, ∀ σ : Equiv.Perm (Fin (m + 1)),
      partSum g U σ = lam * partSum f U σ := by
  obtain ⟨lam, hlam⟩ := multilinearMap_exists_smul_of_zeroLocus
    (pencilForm U hs f) (pencilForm U hs g) (pencilForm_zeroLocus f g hZ U hs)
  refine ⟨lam, ?_⟩
  intro σ
  have hh := congrArg (fun k => k (rankPoint U σ)) hlam
  simpa only [pencilForm_rankPoint, MultilinearMap.smul_apply, smul_eq_mul] using hh

end

end Zpd.PaperM2.StaircasePencil
