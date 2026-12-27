import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Coordinate derivatives for the regular-zero theorem

This module proves the entrywise Leibniz rules for quartic word evaluations.
-/
open scoped BigOperators

set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.RegularZero

/-- Entrywise partial derivative of a matrix of multivariate polynomials. -/
noncomputable def pderivMat {R : Type*} [CommRing R] (t : Fin 4)
    (X : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R)) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R) :=
  fun a b => MvPolynomial.pderiv t (X a b)

/-- The matrix Leibniz rule for entrywise partial differentiation. -/
lemma pderivMat_mul {R : Type*} [CommRing R] (t : Fin 4)
    (X Y : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R)) :
    pderivMat t (X * Y) = pderivMat t X * Y + X * pderivMat t Y := by
  apply Matrix.ext
  intro a b
  simp only [pderivMat, Matrix.mul_apply, map_sum, MvPolynomial.pderiv_mul,
    Matrix.add_apply]
  exact Finset.sum_add_distrib

/-- Entrywise partial differentiation of a degree-four matrix word, written
out as the four Leibniz summands. -/
lemma pderiv_word4R_expanded {R : Type*} [CommRing R]
    (t : Fin 4) (j : Fin 24)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R)) :
    pderivMat t (word4R j x) =
      pderivMat t (x (Zpd.M2Deg4.w4 j 0)) *
          x (Zpd.M2Deg4.w4 j 1) * x (Zpd.M2Deg4.w4 j 2) * x (Zpd.M2Deg4.w4 j 3) +
        x (Zpd.M2Deg4.w4 j 0) *
          pderivMat t (x (Zpd.M2Deg4.w4 j 1)) *
          x (Zpd.M2Deg4.w4 j 2) * x (Zpd.M2Deg4.w4 j 3) +
        x (Zpd.M2Deg4.w4 j 0) * x (Zpd.M2Deg4.w4 j 1) *
          pderivMat t (x (Zpd.M2Deg4.w4 j 2)) *
          x (Zpd.M2Deg4.w4 j 3) +
        x (Zpd.M2Deg4.w4 j 0) * x (Zpd.M2Deg4.w4 j 1) * x (Zpd.M2Deg4.w4 j 2) *
          pderivMat t (x (Zpd.M2Deg4.w4 j 3)) := by
  rw [word4R, pderivMat_mul, pderivMat_mul, pderivMat_mul]
  simp only [add_mul, mul_assoc]

/-- A multilinear word is the list product of the permuted input tuple. -/
lemma wordML4_list_prod {K : Type*} [Field K] (j : Fin 24) (x : Fin 4 → M2 K) :
    Zpd.FZPDM2.wordML4 j x =
      (List.ofFn fun i => x (Zpd.M2Deg4.w4 j i)).prod := by
  change wordMap (F := K) (Zpd.FZPDM2.w4perm j) x = _
  exact wordMap_apply (Zpd.FZPDM2.w4perm j) x

/-- Updating a multilinear word at one permuted slot updates the corresponding
factor of its list product. -/
lemma wordML4_update_list_prod {K : Type*} [Field K] (j : Fin 24)
    (a : Fin 4 → M2 K) (i : Fin 4) (v : M2 K) :
    Zpd.FZPDM2.wordML4 j (Function.update a (Zpd.M2Deg4.w4 j i) v) =
      (List.ofFn (Function.update (fun k => a (Zpd.M2Deg4.w4 j k)) i v)).prod := by
  rw [wordML4_list_prod]
  have h := Function.update_comp_eq_of_injective a
    (Zpd.FZPDM2.w4_bijective j).injective i v
  simpa only [Function.comp_def] using congrArg (fun z => (List.ofFn z).prod) h

/-- Evaluate the derivative of a matrix word. If differentiation is nonzero
only in slot `t`, the result is the word with that slot replaced by its
specified derivative. -/
lemma map_pderiv_word4R {K R : Type*} [Field K] [CommRing R]
    (g : MvPolynomial (Fin 4) R →+* K) (t : Fin 4) (j : Fin 24)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R))
    (a d : Fin 4 → M2 K)
    (hx : ∀ s, g.mapMatrix (x s) = a s)
    (hd : ∀ s, g.mapMatrix (pderivMat t (x s)) = if s = t then d s else 0) :
    g.mapMatrix (pderivMat t (word4R j x)) =
      Zpd.M2Deg4.word4 j (Function.update a t (d t)) := by
  let e := Zpd.FZPDM2.w4perm j
  obtain ⟨k, hkt⟩ := e.surjective t
  have hk (i : Fin 4) : Zpd.M2Deg4.w4 j i = t ↔ i = k := by
    change e i = t ↔ i = k
    rw [← hkt]
    exact e.injective.eq_iff
  have hd' (i : Fin 4) :
      g.mapMatrix (pderivMat t (x (Zpd.M2Deg4.w4 j i))) =
        if Zpd.M2Deg4.w4 j i = t then d t else 0 := by
    rw [hd]
    split_ifs with h
    · rw [h]
    · rfl
  let term (i : Fin 4) : M2 K :=
    Zpd.FZPDM2.wordML4 j (Function.update a (Zpd.M2Deg4.w4 j i)
      (if i = k then d t else 0))
  have hexpand : g.mapMatrix (pderivMat t (word4R j x)) = ∑ i, term i := by
    rw [pderiv_word4R_expanded, Fin.sum_univ_four]
    simp only [map_add, map_mul, hx, hd', hk, term, wordML4_update_list_prod,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      Function.update_apply, Fin.reduceEq, if_true, if_false]
    norm_num [Function.update_apply]
    split_ifs <;> simp only [mul_assoc]
  calc
    g.mapMatrix (pderivMat t (word4R j x)) = ∑ i, term i := hexpand
    _ = term k := by
      apply Finset.sum_eq_single k
      · intro b _ hbk
        have hb : b ≠ k := hbk
        simp only [term, if_neg hb]
        exact (Zpd.FZPDM2.wordML4 j).map_update_zero _ _
      · intro h
        exact (h (Finset.mem_univ k)).elim
    _ = Zpd.M2Deg4.word4 j (Function.update a t (d t)) := by
      dsimp only [term]
      rw [if_pos rfl]
      have hkt' : Zpd.M2Deg4.w4 j k = t := hkt
      rw [hkt']
      exact Zpd.FZPDM2.wordML4_apply j _

/-- The evaluated partial derivative of `eval4R` is the corresponding single
contraction. This is the coordinate form of differentiating in the scalar
identity direction. -/
lemma map_pderiv_eval4R {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (g : MvPolynomial (Fin 4) R →ₐ[K] K) (t : Fin 4) (α : P4c K)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R))
    (a d : Fin 4 → M2 K)
    (hx : ∀ s, g.toRingHom.mapMatrix (x s) = a s)
    (hd : ∀ s, g.toRingHom.mapMatrix (pderivMat t (x s)) =
      if s = t then d s else 0) (u v : Fin 2) :
    g (MvPolynomial.pderiv t ((eval4R α x) u v)) =
      (eval4 α (Function.update a t (d t))) u v := by
  -- Distribute differentiation and evaluation over the coefficient sum, then
  -- apply the single-word identity proved above.
  simp only [eval4R, eval4, Zpd.M2Deg4.evalP4, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change g (MvPolynomial.pderiv t
    (MvPolynomial.C (algebraMap K R (α j)) * word4R j x u v)) = _
  rw [MvPolynomial.pderiv_C_mul, map_mul]
  have hg : g (MvPolynomial.C (algebraMap K R (α j))) = α j := by
    change g (algebraMap K (MvPolynomial (Fin 4) R) (α j)) = α j
    exact g.commutes _
  rw [hg]
  have hw := congrArg (fun Z : M2 K => Z u v)
    (map_pderiv_word4R g.toRingHom t j x a d hx hd)
  have hw' : g (MvPolynomial.pderiv t (word4R j x u v)) =
      Zpd.M2Deg4.word4 j (Function.update a t (d t)) u v := by
    change g.toRingHom (MvPolynomial.pderiv t (word4R j x u v)) = _
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, pderivMat] using hw
  rw [hw']

#print axioms pderivMat
#print axioms pderivMat_mul
#print axioms pderiv_word4R_expanded
#print axioms wordML4_list_prod
#print axioms wordML4_update_list_prod
#print axioms map_pderiv_word4R
#print axioms map_pderiv_eval4R

end Zpd.FzpdM2.RegularZero
