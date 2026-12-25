import Research.Zpd.AffineRankMonomialLowerStatements
import Research.Zpd.AffineRankMonomialCodim2
import Research.Zpd.AffineRankMonomialF2
import Research.Zpd.AffineRankMonomialTransfer

/-!
# Upper bound `41` and assembly of the main theorem

This module formalizes the reduction from the codimension-two criterion
(`lem:codim2`) and the eleven-subspace covering statement (`lem:cover11`) to
the upper bound `m_K(A) ≤ 41` (`thm:upper41`), and assembles the main theorem
`thm:monomial-main` from the lower and upper bounds.

Axiom-clean: no placeholders, extra axioms, `unsafe`, or kernel-bypassing decision procedures are used.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-! ## Extracting an avoiding flat from `mValue` -/

/-- An affine subspace whose direction has finite rank `r + 1` is nonempty. -/
lemma nonempty_of_finrank_direction_eq_succ {m n : ℕ}
    (S : AffineSubspace K (Matrix (Fin m) (Fin n) K)) {r : ℕ}
    (hd : Module.finrank K S.direction = r + 1) :
    (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : (↑S : Set (Matrix (Fin m) (Fin n) K)).Subsingleton := by
    rw [hne]
    exact Set.subsingleton_empty
  have hdir : S.direction = ⊥ := (AffineSubspace.direction_eq_bot_iff).mpr hsub
  have hzero : Module.finrank K S.direction = 0 := by
    rw [hdir]
    exact finrank_bot K (Matrix (Fin m) (Fin n) K)
  rw [hzero] at hd
  exact Nat.succ_ne_zero r hd.symm

/-- If a positive integer `d` is at most `mValue V`, then `V` contains an
avoiding affine flat whose direction has dimension at least `d`. -/
lemma exists_avoiding_of_pos_le_mValue (V : Submodule K (Mat7 K)) {d : ℕ}
    (hd : 0 < d) (h : d ≤ ZpdAffineRank.mValue V) :
    ∃ S : AffineSubspace K (Mat7 K),
      (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
      (↑S : Set (Mat7 K)).Nonempty ∧ AvoidsRankLe2 S ∧
      d ≤ Module.finrank K S.direction := by
  classical
  let T : Set ℕ := {a : ℕ | ∃ S : AffineSubspace K (Mat7 K),
    (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) ∧
    (↑S : Set (Mat7 K)).Nonempty ∧ AvoidsRankLe2 S ∧
    Module.finrank K S.direction = a}
  have hbdd : ∃ n : ℕ, ∀ a ∈ T, a ≤ n := mValue_bddAbove_mat7 (K := K) V
  have hsup : ZpdAffineRank.mValue V = Nat.find hbdd := by
    unfold ZpdAffineRank.mValue
    exact Nat.sSup_def hbdd
  rw [hsup] at h
  by_contra hnone
  have hbound : ∀ a ∈ T, a ≤ d - 1 := by
    intro a ha
    rcases ha with ⟨S, hSV, hne, hav, hdim⟩
    have hnot : ¬ d ≤ a := by
      intro hle
      apply hnone
      refine ⟨S, hSV, hne, hav, ?_⟩
      rw [hdim]
      exact hle
    exact Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hnot)
  have hle : Nat.find hbdd ≤ d - 1 := Nat.find_le hbound
  have hdlt : d - 1 < d := Nat.sub_lt hd (by norm_num)
  exact (not_le.mpr hdlt) (le_trans h hle)

/-- An affine flat of dimension at least `42` in a `44`-dimensional matrix
space contains an affine flat of dimension exactly `42`. -/
lemma hasAvoidingDim42_iff_exists_dim42 :
    HasAvoidingDim42 K ↔
      ∃ S : AffineSubspace K (Mat7 K),
        (↑S : Set (Mat7 K)) ⊆ (↑(Vmon K) : Set (Mat7 K)) ∧
        (↑S : Set (Mat7 K)).Nonempty ∧
        Module.finrank K S.direction = 42 ∧ AvoidsRankLe2 S := by
  constructor
  · rintro ⟨S, hSV, hne, hdim, hav⟩
    obtain ⟨S', hS'V, hS'dim, hav'⟩ :=
      exists_affine_dim42_of_dim_ge (K := K) (Vmon K) (finrank_Vmon (K := K))
        S hSV hne hav hdim
    refine ⟨S', hS'V, ?_, hS'dim, hav'⟩
    exact nonempty_of_finrank_direction_eq_succ S' (by simpa using hS'dim)
  · rintro ⟨S, hSV, hne, hdim, hav⟩
    exact ⟨S, hSV, hne, by rw [hdim], hav⟩

/-- A `44`-dimensional space has `mValue ≤ 41` if and only if it contains no
avoiding affine flat of dimension `42`. -/
theorem mValue_le_41_iff_no_dim42 (V : Submodule K (Mat7 K))
    (hV : Module.finrank K V = 44) :
    ZpdAffineRank.mValue V ≤ 41 ↔
      ∀ S : AffineSubspace K (Mat7 K),
        (↑S : Set (Mat7 K)) ⊆ (↑V : Set (Mat7 K)) →
        Module.finrank K S.direction = 42 → ¬ AvoidsRankLe2 S := by
  constructor
  · intro hle S hSV hdim hav
    have hne : (↑S : Set (Mat7 K)).Nonempty :=
      nonempty_of_finrank_direction_eq_succ S (by simpa using hdim)
    have h42 : 42 ≤ ZpdAffineRank.mValue V := by
      have h := le_mValue_of_avoiding (K := K) V S hSV hne hav
      rw [hdim] at h
      exact h
    exact (by norm_num : ¬ (42 : ℕ) ≤ 41) (le_trans h42 hle)
  · exact mValue_le_of_no_dim42 (K := K) V hV

/-- `m_K(A) ≤ 41` if and only if `V_K` contains no avoiding affine flat of
dimension at least `42`. -/
theorem mMonomial_le_41_iff_no_HasAvoidingDim42 :
    mMonomial K ≤ 41 ↔ ¬ HasAvoidingDim42 K := by
  constructor
  · intro hle hA
    rcases hA with ⟨S, hSV, hne, hdim, hav⟩
    have hle_m : Module.finrank K S.direction ≤ ZpdAffineRank.mValue (Vmon K) :=
      le_mValue_of_avoiding (K := K) (Vmon K) S hSV hne hav
    have h42 : 42 ≤ mMonomial K := by
      dsimp only [mMonomial]
      exact le_trans hdim hle_m
    exact (by norm_num : ¬ (42 : ℕ) ≤ 41) (le_trans h42 hle)
  · intro hno
    rw [mMonomial]
    rw [mValue_le_41_iff_no_dim42 (K := K) (Vmon K) (finrank_Vmon (K := K))]
    intro S hSV hdim hav
    apply hno
    refine ⟨S, hSV, ?_, ?_, hav⟩
    · exact nonempty_of_finrank_direction_eq_succ S (by simpa using hdim)
    · rw [hdim]

/-! ## The upper bound from codimension two and the covering statement -/

/-- Theorem `thm:upper41` using only the forward implication of `lem:codim2`
and the dimension-`43` half of the covering statement. -/
theorem thm_upper41_of_forward_codim2_dim43
    (K : Type*) [Field K] [CharP K 2]
    (hcodim : HasAvoidingDim42 K → ExistsGoodSigma K)
    (hdim43 : ∀ σ : Module.Dual K (KSpace K),
      σ ≠ 0 → KillsKOne σ → Module.finrank K (D1 σ) = 43) :
    mMonomial K ≤ 41 := by
  rw [mMonomial_le_41_iff_no_HasAvoidingDim42]
  intro hA
  rcases hcodim hA with ⟨σ, hσne, hkill, hDle⟩
  have h43 := hdim43 σ hσne hkill
  rw [h43] at hDle
  exact (by norm_num : ¬ (43 : ℕ) ≤ 42) hDle

/-- Theorem `thm:upper41`, with the codimension-two equivalence and the
dimension-`43` half of the covering statement passed as hypotheses. -/
theorem thm_upper41_of_codim2_dim43
    (K : Type*) [Field K] [CharP K 2]
    (hcodim : HasAvoidingDim42 K ↔ ExistsGoodSigma K)
    (hdim43 : ∀ σ : Module.Dual K (KSpace K),
      σ ≠ 0 → KillsKOne σ → Module.finrank K (D1 σ) = 43) :
    mMonomial K ≤ 41 :=
  thm_upper41_of_forward_codim2_dim43 K (fun hA => hcodim.mp hA) hdim43

/-- Theorem `thm:upper41` from the forward implication of `lem:codim2` and
`lem:cover11`. -/
theorem thm_upper41_of_forward_codim2_cover11
    (K : Type*) [Field K] [CharP K 2]
    (hcodim : HasAvoidingDim42 K → ExistsGoodSigma K)
    (hcover : Cover11Statement K) :
    mMonomial K ≤ 41 :=
  thm_upper41_of_forward_codim2_dim43 K hcodim
    (fun σ hσne hkill => (hcover σ hσne hkill).2)

/-- Theorem `thm:upper41` from `lem:codim2` and `lem:cover11`. -/
theorem thm_upper41_of_codim2_cover11
    (K : Type*) [Field K] [CharP K 2]
    (hcodim : HasAvoidingDim42 K ↔ ExistsGoodSigma K)
    (hcover : Cover11Statement K) :
    mMonomial K ≤ 41 :=
  thm_upper41_of_forward_codim2_cover11 K (fun hA => hcodim.mp hA) hcover

/-! ## Assembly of the main theorem -/

/-- A characteristic-two field not isomorphic to `F₂` contains an element
different from `0` and `1`. -/
lemma exists_ne_zero_one_of_not_ringEquiv_f2 (K : Type*) [Field K] [CharP K 2]
    (h : ¬ Nonempty (K ≃+* F2)) :
    ∃ e : K, e ≠ 0 ∧ e ≠ 1 := by
  classical
  by_contra hcon
  have hcon' : ∀ x : K, x ≠ 0 → x = 1 := by
    intro x hx
    by_contra hx1
    exact hcon ⟨x, hx, hx1⟩
  let φ : F2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hinj : Function.Injective φ := ZMod.castHom_injective K
  have hsurj : Function.Surjective φ := by
    intro x
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩
      rw [map_zero, hx]
    · refine ⟨1, ?_⟩
      rw [map_one, hcon' x hx]
  let e : F2 ≃+* K := RingEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact h ⟨e.symm⟩

/-- Theorem `thm:monomial-main`, assembled from the lower bounds and the two
upper bounds.  The hypothesis `hUpper40` is the `F₂`-upper-bound specialized to
fields isomorphic to `F₂`; `hUpper41` is Theorem `thm:upper41`. -/
theorem thm_monomial_main
    (K : Type*) [Field K] [CharP K 2]
    (hUpper41 : mMonomial K ≤ 41)
    (hUpper40 : Nonempty (K ≃+* F2) → mMonomial K ≤ 40) :
    (Nonempty (K ≃+* F2) → mMonomial K = 40) ∧
    (¬ Nonempty (K ≃+* F2) → mMonomial K = 41) := by
  constructor
  · intro hF2
    have hle : mMonomial K ≤ 40 := hUpper40 hF2
    have hge : 40 ≤ mMonomial K := lem_lower_40 (K := K)
    exact le_antisymm hle hge
  · intro hnot
    have hle : mMonomial K ≤ 41 := hUpper41
    obtain ⟨e, he0, he1⟩ :=
      exists_ne_zero_one_of_not_ringEquiv_f2 K hnot
    have hge : 41 ≤ mMonomial K := lem_lower_41 (K := K) he0 he1
    exact le_antisymm hle hge

/-- Over `F₂` itself, the lower bound `40` and an upper bound `m ≤ 40` give
`m = 40`. -/
theorem mMonomial_F2_eq_40 (hUpper40 : mMonomial F2 ≤ 40) :
    mMonomial F2 = 40 := by
  have hge : 40 ≤ mMonomial F2 := lem_lower_40 (K := F2)
  exact le_antisymm hUpper40 hge

/-! ## Field-isomorphism invariance of `mMonomial` -/

/-- `mMonomial` depends only on the isomorphism class of the base field. -/
theorem mMonomial_eq_of_ringEquiv {A B : Type*} [Field A] [Field B]
    (e : A ≃+* B) : mMonomial A = mMonomial B := by
  dsimp only [mMonomial]
  exact mValue_Vmon_eq_of_ringEquiv e

/-- The `F₂`-upper bound transfers to any field isomorphic to `F₂`. -/
theorem mMonomial_le_40_of_ringEquiv_f2 {A : Type*} [Field A]
    (hF2 : mMonomial F2 ≤ 40) (h : Nonempty (A ≃+* F2)) :
    mMonomial A ≤ 40 := by
  rcases h with ⟨e⟩
  rw [mMonomial_eq_of_ringEquiv e]
  exact hF2

/-- Theorem `thm:monomial-main`, taking only the two upper bounds:
the `F₂` upper bound `m_{F₂}(A) ≤ 40` and the general upper bound
`m_K(A) ≤ 41` for the given field `K`. -/
theorem thm_monomial_main_of_F2_upper
    (K : Type*) [Field K] [CharP K 2]
    (hUpper41 : mMonomial K ≤ 41)
    (hF2Upper : mMonomial F2 ≤ 40) :
    (Nonempty (K ≃+* F2) → mMonomial K = 40) ∧
    (¬ Nonempty (K ≃+* F2) → mMonomial K = 41) :=
  thm_monomial_main K hUpper41
    (fun hK => mMonomial_le_40_of_ringEquiv_f2 hF2Upper hK)
/-- Final assembly of `thm:monomial-main` from the three remaining
ingredients: `lem:codim2` for `K`, the full `Cover11Statement` for `K`, and
the `F₂` upper bound `m_{F₂}(A) ≤ 40`. -/
theorem thm_monomial_main_from_codim2_cover11_f2upper
    (K : Type*) [Field K] [CharP K 2]
    (hcodim : HasAvoidingDim42 K ↔ ExistsGoodSigma K)
    (hcover : Cover11Statement K)
    (hF2Upper : mMonomial F2 ≤ 40) :
    (Nonempty (K ≃+* F2) → mMonomial K = 40) ∧
    (¬ Nonempty (K ≃+* F2) → mMonomial K = 41) :=
  thm_monomial_main_of_F2_upper K
    (thm_upper41_of_codim2_cover11 K hcodim hcover) hF2Upper

end Monomial
end ZpdAffineRank
