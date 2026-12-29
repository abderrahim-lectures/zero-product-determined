import Research.Zpd.PaperNullstellensatzM2JointPositionCancellation

/-!
# Recursive joint privacy at unpaired labels

If `r` is unpaired in a cube, every support word puts `r` at its base
position.  Consequently a competitor with a different base position of `r`
is already excluded by the retained label `r`.  Competitors with the same
base position cannot be excluded by `r`, so joint privacy on `U` is exactly
joint privacy on `U.erase r` after filtering to that base-position class.

This gives a recursion on the retained set and on the competitor list.  A
finite base-position separation condition supplies a convenient terminal
criterion which does not require inspecting arbitrary support words.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.RecursiveJointPrivacy

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.JointPositionCancellation

universe u

variable {F : Type u} [Field F]

/-- The joint retained-position privacy predicate used by P138.  The source
cube is not needed in the predicate: `τ` records its proposed support word. -/
def JointPositionPrivate {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ D ∈ Cs, ∀ ρ : Equiv.Perm (Fin m),
    cubeVec (F := F) D.edges D.base ρ ≠ 0 →
      ∃ s ∈ U, ρ.symm s ≠ τ.symm s

/-- Competitors having the same base position of `r` as the distinguished
cube.  Only this class survives the unpaired-label erasure step. -/
noncomputable def SameBasePositionTerms {m t : ℕ} (C : CubeTerm F m t)
    (r : Fin m) (Cs : List (CubeTerm F m t)) : List (CubeTerm F m t) :=
  Cs.filter (fun D => D.base.symm r = C.base.symm r)

lemma mem_sameBasePositionTerms {m t : ℕ} {C D : CubeTerm F m t}
    {r : Fin m} {Cs : List (CubeTerm F m t)} :
    D ∈ SameBasePositionTerms C r Cs ↔
      D ∈ Cs ∧ D.base.symm r = C.base.symm r := by
  unfold SameBasePositionTerms
  exact by simp only [List.mem_filter, decide_eq_true_eq]

/-- **Unpaired-label recursion for joint privacy.**  If `r` is unpaired in
the distinguished cube and every competitor, then joint privacy on `U` is
equivalent to joint privacy on `U.erase r` for just the competitors sharing
the distinguished cube's base position of `r`.

Both directions are proved.  The forward direction uses that a mismatch at
`r` is impossible inside the filtered class; the reverse direction uses `r`
itself to eliminate every term outside that class. -/
theorem jointPositionPrivate_sameBasePositionTerms_erase_unpaired_iff
    {m t : ℕ} (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)} {r : Fin m}
    (hrU : r ∈ U) (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ)
    (hfree : ∀ D ∈ Cs, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ) :
    JointPositionPrivate Cs U τ ↔
      JointPositionPrivate (SameBasePositionTerms C r Cs) (U.erase r) τ := by
  constructor
  · intro hprivate D hD ρ hρ
    have hDdata := mem_sameBasePositionTerms.mp hD
    obtain ⟨s, hsU, hsne⟩ := hprivate D hDdata.1 ρ hρ
    have hτpos := support_pos_of_unpaired C.disjoint C.base τ hτ hfreeC
    have hρpos := support_pos_of_unpaired D.disjoint D.base ρ hρ
      (hfree D hDdata.1)
    have hsr : s ≠ r := by
      intro hsr
      subst s
      apply hsne
      rw [hρpos, hτpos, hDdata.2]
    exact ⟨s, Finset.mem_erase.mpr ⟨hsr, hsU⟩, hsne⟩
  · intro hrecursive D hD ρ hρ
    by_cases hpos : D.base.symm r = C.base.symm r
    · have hDfiltered : D ∈ SameBasePositionTerms C r Cs :=
        mem_sameBasePositionTerms.mpr ⟨hD, hpos⟩
      obtain ⟨s, hs, hsne⟩ := hrecursive D hDfiltered ρ hρ
      exact ⟨s, Finset.mem_of_mem_erase hs, hsne⟩
    · refine ⟨r, hrU, ?_⟩
      have hτpos := support_pos_of_unpaired C.disjoint C.base τ hτ hfreeC
      have hρpos := support_pos_of_unpaired D.disjoint D.base ρ hρ
        (hfree D hD)
      rw [hρpos, hτpos]
      exact hpos

/-- Detection after one unpaired-label erasure.  Compared with P138's
`detected_eval_add_evalList_of_jointPrivate`, the privacy premise has moved
to a strictly smaller retained set and a filtered competitor list. -/
theorem detected_eval_add_evalList_of_unpairedErasePrivate {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)} (r : Fin m)
    (hCcoeff : C.coeff ≠ 0) (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0) (hrU : r ∈ U)
    (hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ)
    (hfree : ∀ D ∈ Cs, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ)
    (hrecursive : JointPositionPrivate
      (SameBasePositionTerms C r Cs) (U.erase r) τ) :
    Detected (eval C + evalList Cs) U := by
  apply detected_eval_add_evalList_of_jointPrivate C Cs hCcoeff hCcover hτ
  exact (jointPositionPrivate_sameBasePositionTerms_erase_unpaired_iff
    C Cs hrU hτ hfreeC hfree).mpr hrecursive

/-- A finite base-position tuple can certify joint privacy at the base word.
For every competitor, some label in `R` has a different base position.  Since
that label is unpaired in the competitor, every one of its support words
misses the corresponding position of the distinguished base word. -/
theorem jointPositionPrivate_base_of_unpaired_separation {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} (R : Finset (Fin m)) (hRU : R ⊆ U)
    (hfree : ∀ D ∈ Cs, ∀ r ∈ R, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ)
    (hseparate : ∀ D ∈ Cs, ∃ r ∈ R,
      D.base.symm r ≠ C.base.symm r) :
    JointPositionPrivate Cs U C.base := by
  intro D hD ρ hρ
  obtain ⟨r, hrR, hrne⟩ := hseparate D hD
  refine ⟨r, hRU hrR, ?_⟩
  have hρpos := support_pos_of_unpaired D.disjoint D.base ρ hρ
    (hfree D hD r hrR)
  rw [hρpos]
  exact hrne

/-- Detection from a finite unpaired base-position separator.  This is a
support-word-free way to generate the joint-private premise. -/
theorem detected_eval_add_evalList_of_unpaired_base_separation {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} (R : Finset (Fin m)) (hRU : R ⊆ U)
    (hCcoeff : C.coeff ≠ 0) (hCcover : EdgeCover C.edges C.base U)
    (hfree : ∀ D ∈ Cs, ∀ r ∈ R, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ)
    (hseparate : ∀ D ∈ Cs, ∃ r ∈ R,
      D.base.symm r ≠ C.base.symm r) :
    Detected (eval C + evalList Cs) U := by
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  apply detected_eval_add_evalList_of_jointPrivate C Cs hCcoeff hCcover hCbase
  exact jointPositionPrivate_base_of_unpaired_separation
    C Cs R hRU hfree hseparate

/-- **Common-matching connectivity after recursive unpaired erasure.**  For
each middle cover containing the forcing label `r`, it suffices to exhibit a
source support word which is joint-private only after erasing `r` and
filtering competitors to its source base-position class. -/
theorem middleConnected_eval_add_evalList_of_unpairedErasePrivate {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (r : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hfree : ∀ D ∈ C :: Cs, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ)
    (hrecursive : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → r ∈ U →
        ∃ τ : Equiv.Perm (Fin (2 * q)),
          cubeVec (F := F) C.edges C.base τ ≠ 0 ∧
          JointPositionPrivate (SameBasePositionTerms C r Cs) (U.erase r) τ) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply middleConnected_eval_add_evalList_of_jointPrivate C Cs P r hmatch hcoeff
  intro U hUcard hUcover hrU
  obtain ⟨τ, hτ, hτprivate⟩ := hrecursive U hUcard hUcover hrU
  refine ⟨τ, hτ, ?_⟩
  have hfreeTail : ∀ D ∈ Cs, ∀ e ∈ D.edges,
      r ≠ D.base e.pos ∧ r ≠ D.base e.succ := by
    intro D hD
    exact hfree D (List.mem_cons_of_mem C hD)
  exact (jointPositionPrivate_sameBasePositionTerms_erase_unpaired_iff
    C Cs hrU hτ (hfree C List.mem_cons_self) hfreeTail).mpr hτprivate

/-- **Common-matching connectivity from finite base-position separators.**
For each middle cover containing the forcing label `a`, the required source
word is just `C.base`, and a finite tuple `R ⊆ U` of labels unpaired in every
competitor must separate every competitor's base from `C.base`.  No
universally quantified competitor support word appears in this premise. -/
theorem middleConnected_eval_add_evalList_of_unpaired_base_separation {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (a : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hseparate : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → a ∈ U →
        ∃ R : Finset (Fin (2 * q)), R ⊆ U ∧
          (∀ D ∈ Cs, ∀ r ∈ R, ∀ e ∈ D.edges,
            r ≠ D.base e.pos ∧ r ≠ D.base e.succ) ∧
          (∀ D ∈ Cs, ∃ r ∈ R, D.base.symm r ≠ C.base.symm r)) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply middleConnected_eval_add_evalList_of_jointPrivate C Cs P a hmatch hcoeff
  intro U hUcard hUcover haU
  obtain ⟨R, hRU, hfree, hsep⟩ := hseparate U hUcard hUcover haU
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  refine ⟨C.base, hCbase, ?_⟩
  exact jointPositionPrivate_base_of_unpaired_separation
    C Cs R hRU hfree hsep

end Zpd.PaperM2.RecursiveJointPrivacy
