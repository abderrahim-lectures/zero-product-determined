import Research.Zpd.PaperNullstellensatzM2ThreeCubePrivate
import Research.Zpd.PaperNullstellensatzM2CubeTermCoherence
import Research.Zpd.PaperNullstellensatzM2SupportEquality
import Research.Zpd.PaperNullstellensatzM2SparseSupport

/-!
# Rigidity of a disjoint-edge cube determined by its support

The support of a cube records the position image of every label. Paired labels
have two-point images and unpaired labels have singleton images. Consequently
equal supports determine the same adjacent-position matching. The canonical
flip-word reconstruction then shows that the two coefficient vectors are
scalar multiples. This is coefficient-level information which is not visible
from support cardinality alone.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeSupportRigidity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.ThreeCubePrivate

universe u
variable {m : ℕ} {F : Type u} [Field F]

/-- Equal position images transport the paired status of a label. -/
lemma pairedAt_of_posImage_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r)
    {r : Fin m} (hr : PairedAt l₁ w₁ r) : PairedAt l₂ w₂ r := by
  obtain ⟨e, he, hr⟩ := hr
  by_contra hno
  have hfree : ∀ f ∈ l₂, r ≠ w₂ f.pos ∧ r ≠ w₂ f.succ := by
    intro f hf
    constructor
    · intro h
      exact hno ⟨f, hf, Or.inl h⟩
    · intro h
      exact hno ⟨f, hf, Or.inr h⟩
  have hone : (posImage (F := F) l₂ w₂ r).card = 1 := by
    rw [posImage_eq_of_unpaired hl₂ w₂ hfree]
    exact Finset.card_singleton _
  have htwo : (posImage (F := F) l₁ w₁ r).card = 2 := by
    rw [posImage_eq_of_paired hl₁ w₁ he hr]
    apply Finset.card_pair
    intro hv
    have hs : e.succ.val = e.pos.val + 1 := rfl
    have hne : e.pos.val ≠ e.succ.val := by
      rw [hs]
      exact Nat.ne_of_lt (Nat.lt_succ_self _)
    exact hne hv
  rw [himg r, hone] at htwo
  exact (of_decide_eq_false rfl : (1 : ℕ) ≠ 2) htwo

/-- Equal position images identify the edge carrying a paired label. -/
lemma exists_edge_eq_of_posImage_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r)
    {e : Edge m} (he : e ∈ l₁) {r : Fin m}
    (hr : r = w₁ e.pos ∨ r = w₁ e.succ) :
    ∃ f ∈ l₂, f = e ∧ (r = w₂ f.pos ∨ r = w₂ f.succ) := by
  obtain ⟨f, hf, hr₂⟩ := pairedAt_of_posImage_eq hl₁ hl₂ w₁ w₂ himg ⟨e, he, hr⟩
  have hvals : ({e.pos.val, e.succ.val} : Finset ℕ) =
      {f.pos.val, f.succ.val} := by
    rw [← posImage_eq_of_paired (F := F) hl₁ w₁ he hr, himg r,
      posImage_eq_of_paired (F := F) hl₂ w₂ hf hr₂]
  exact ⟨f, hf, (edge_eq_of_val_pair_eq hvals).symm, hr₂⟩

/-- Equal position images determine both the edge and its label pair. -/
lemma edge_mem_and_pair_eq_of_posImage_eq_support {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r)
    {e : Edge m} (he : e ∈ l₁) :
    e ∈ l₂ ∧ edgeLabelPair w₁ e = edgeLabelPair w₂ e := by
  obtain ⟨f, hf, hfe, hpos⟩ := exists_edge_eq_of_posImage_eq
    hl₁ hl₂ w₁ w₂ himg he (r := w₁ e.pos) (Or.inl rfl)
  obtain ⟨g, hg, hgeq, hsucc⟩ := exists_edge_eq_of_posImage_eq
    hl₁ hl₂ w₁ w₂ himg he (r := w₁ e.succ) (Or.inr rfl)
  have hfinal : f = g := hfe.trans hgeq.symm
  subst f
  subst g
  refine ⟨hf, ?_⟩
  rw [edgeLabelPair_eq_pair, edgeLabelPair_eq_pair]
  have hne : w₁ e.pos ≠ w₁ e.succ := by
    intro h
    exact Edge.pos_ne_succ e (w₁.injective h)
  rcases hpos with hp | hp <;> rcases hsucc with hs | hs
  · exact (hne (hp.trans hs.symm)).elim
  · rw [hp, hs]
  · rw [hp, hs, Finset.pair_comm]
  · exact (hne (hp.trans hs.symm)).elim

/-- Equal supports give equal label matchings. -/
theorem cubePairs_eq_of_wordSupport_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (hsupp : wordSupport (cubeVec (F := F) l₁ w₁) =
      wordSupport (cubeVec (F := F) l₂ w₂)) :
    cubePairs l₁ w₁ = cubePairs l₂ w₂ := by
  have himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r := by
    intro r
    unfold posImage
    rw [hsupp]
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
    have h := edge_mem_and_pair_eq_of_posImage_eq_support
      (F := F) hl₁ hl₂ w₁ w₂ himg he
    rw [h.2]
    exact mem_cubePairs.mpr ⟨e, h.1, rfl⟩
  · intro hp
    obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
    have h := edge_mem_and_pair_eq_of_posImage_eq_support
      (F := F) hl₂ hl₁ w₂ w₁ (fun r => (himg r).symm) he
    rw [h.2]
    exact mem_cubePairs.mpr ⟨e, h.1, rfl⟩

/-- **Cube-support rigidity.** Two disjoint-edge cubes with exactly the same
support are nonzero scalar multiples of one another. -/
theorem exists_smul_cubeVec_of_wordSupport_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (hsupp : wordSupport (cubeVec (F := F) l₁ w₁) =
      wordSupport (cubeVec (F := F) l₂ w₂)) :
    ∃ s : F, s ≠ 0 ∧ cubeVec (F := F) l₂ w₂ = s • cubeVec (F := F) l₁ w₁ := by
  have himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r := by
    intro r
    unfold posImage
    rw [hsupp]
  exact cubeVec_eq_smul_of_posImage_eq hl₁ hl₂ w₁ w₂
    (cubePairs_eq_of_wordSupport_eq hl₁ hl₂ w₁ w₂ hsupp) himg

end Zpd.PaperM2.CubeSupportRigidity


namespace Zpd.PaperM2.CubeSupportRigidity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign

variable {m : ℕ} {F : Type u} [Field F]

/-- **Finite-expansion support rigidity.** If every signed term has the same
support as a reference cube, their total evaluation is a scalar multiple of
that cube. The proof sums the individual rigidity scalars; no noncancellation
hypothesis is needed. -/
theorem exists_smul_evalList_of_wordSupport_eq {t : ℕ}
    (C₀ : CubeTerm F m t) :
    ∀ (Cs : List (CubeTerm F m t)),
      (∀ D ∈ Cs, wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₀.edges C₀.base)) →
      ∃ a : F, evalList Cs = a • cubeVec (F := F) C₀.edges C₀.base
  | [], _ => by
      refine ⟨0, ?_⟩
      rw [evalList_nil, zero_smul]
  | D :: Cs, h => by
      have hD : wordSupport (cubeVec (F := F) D.edges D.base) =
          wordSupport (cubeVec (F := F) C₀.edges C₀.base) :=
        h D (List.mem_cons_self : D ∈ D :: Cs)
      obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
        C₀.disjoint D.disjoint C₀.base D.base hD.symm
      have htail : ∀ E ∈ Cs, wordSupport (cubeVec (F := F) E.edges E.base) =
          wordSupport (cubeVec (F := F) C₀.edges C₀.base) := by
        intro E hE
        exact h E (List.mem_cons_of_mem D hE)
      obtain ⟨a, ha⟩ := exists_smul_evalList_of_wordSupport_eq C₀ Cs htail
      refine ⟨D.coeff * s + a, ?_⟩
      calc
        evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
        _ = D.coeff • cubeVec (F := F) D.edges D.base + evalList Cs := rfl
        _ = D.coeff • (s • cubeVec (F := F) C₀.edges C₀.base) +
            a • cubeVec (F := F) C₀.edges C₀.base := by rw [hDs, ha]
        _ = (D.coeff * s + a) • cubeVec (F := F) C₀.edges C₀.base := by
          rw [smul_smul, add_smul]

end Zpd.PaperM2.CubeSupportRigidity


namespace Zpd.PaperM2.CubeSupportRigidity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeTermCoherence

variable {m t : ℕ} {F : Type u} [Field F]

/-- Evaluation of a signed-cube list is invariant under list permutations. -/
lemma evalList_eq_of_perm_support {Cs Ds : List (CubeTerm F m t)}
    (h : Cs.Perm Ds) : evalList Cs = evalList Ds := by
  unfold evalList
  exact (h.map eval).sum_eq

/-- Every signed-cube expansion lies in the low-margin kernel of its depth. -/
theorem lowMarginKernel_evalList (Cs : List (CubeTerm F m t)) :
    LowMarginKernel (evalList Cs) t := by
  intro U hU σ
  rw [partSum_evalList]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
  rw [partSum_cubeVec_eq_zero_of_card_lt D.disjoint D.length_eq D.base hU σ,
    mul_zero]

/-- **On/off-support expansion decomposition.** Terms with the reference
support collapse to one scalar cube. The remaining terms form a low-margin
vector which vanishes at every word of the reference support. -/
theorem exists_offSupport_decomposition (C₀ : CubeTerm F m t)
    (S : Finset (Equiv.Perm (Fin m)))
    (hS : wordSupport (cubeVec (F := F) C₀.edges C₀.base) = S)
    (Cs : List (CubeTerm F m t))
    (hclass : ∀ D ∈ Cs,
      wordSupport (cubeVec (F := F) D.edges D.base) = S ∨
        ∀ σ ∈ S, cubeVec (F := F) D.edges D.base σ = 0) :
    ∃ (a : F) (γ : Equiv.Perm (Fin m) → F),
      evalList Cs = a • cubeVec (F := F) C₀.edges C₀.base + γ ∧
      LowMarginKernel γ t ∧ ∀ σ ∈ S, γ σ = 0 := by
  let p : CubeTerm F m t → Bool := fun D =>
    decide (wordSupport (cubeVec (F := F) D.edges D.base) = S)
  let inside := Cs.filter p
  let outside := Cs.filter (fun D => !p D)
  have hin : ∀ D ∈ inside, wordSupport (cubeVec (F := F) D.edges D.base) =
      wordSupport (cubeVec (F := F) C₀.edges C₀.base) := by
    intro D hD
    have hp : p D = true := (List.mem_filter.mp hD).2
    have heq : wordSupport (cubeVec (F := F) D.edges D.base) = S :=
      of_decide_eq_true hp
    exact heq.trans hS.symm
  obtain ⟨a, ha⟩ := exists_smul_evalList_of_wordSupport_eq C₀ inside hin
  have hout : ∀ σ ∈ S, evalList outside σ = 0 := by
    intro σ hσ
    rw [evalList_apply]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
    have hp : (!p D) = true := (List.mem_filter.mp hD).2
    have hpfalse : p D = false := (Bool.not_eq_true' (p D)).mp hp
    have hne : wordSupport (cubeVec (F := F) D.edges D.base) ≠ S :=
      of_decide_eq_false hpfalse
    have hDclass := hclass D (List.mem_of_mem_filter hD)
    have hzero : cubeVec (F := F) D.edges D.base σ = 0 :=
      hDclass.resolve_left hne σ hσ
    rw [hzero, mul_zero]
  have hperm : (inside ++ outside).Perm Cs := List.filter_append_perm p Cs
  have heval : evalList inside + evalList outside = evalList Cs := by
    rw [← evalList_append]
    exact evalList_eq_of_perm_support hperm
  refine ⟨a, evalList outside, ?_, lowMarginKernel_evalList outside, hout⟩
  calc
    evalList Cs = evalList inside + evalList outside := heval.symm
    _ = a • cubeVec (F := F) C₀.edges C₀.base + evalList outside := by rw [ha]

end Zpd.PaperM2.CubeSupportRigidity


namespace Zpd.PaperM2.CubeSupportRigidity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeTermCoherence
open Zpd.PaperM2.SupportEquality

variable {m t : ℕ} {F : Type u} [Field F]

/-- **Sharp ambient-pool collapse.** Suppose the reference cube has `2 ^ t`
support words, every term is either on that support or zero on it, and every
term is supported in an ambient pool of fewer than `2 ^ (t + 1)` words. The
off-support vector then has fewer than `2 ^ t` available words and vanishes,
so the whole expansion is a scalar cube. -/
theorem exists_smul_evalList_of_offSupport_pool (C₀ : CubeTerm F m t)
    (S T : Finset (Equiv.Perm (Fin m)))
    (hS : wordSupport (cubeVec (F := F) C₀.edges C₀.base) = S)
    (hST : S ⊆ T) (hpool : T.card < 2 ^ (t + 1))
    (Cs : List (CubeTerm F m t))
    (hclass : ∀ D ∈ Cs,
      wordSupport (cubeVec (F := F) D.edges D.base) = S ∨
        ∀ σ ∈ S, cubeVec (F := F) D.edges D.base σ = 0)
    (hT : ∀ D ∈ Cs, ∀ σ, cubeVec (F := F) D.edges D.base σ ≠ 0 → σ ∈ T) :
    ∃ a : F, evalList Cs = a • cubeVec (F := F) C₀.edges C₀.base := by
  obtain ⟨a, γ, hdecomp, hγK, hout⟩ := exists_offSupport_decomposition
    C₀ S hS Cs hclass
  have hγsub : wordSupport γ ⊆ T \ S := by
    intro σ hσ
    have hγne : γ σ ≠ 0 := mem_wordSupport.mp hσ
    have hσT : σ ∈ T := by
      by_contra hn
      have hCszero : evalList Cs σ = 0 := by
        rw [evalList_apply]
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
        have hzero : cubeVec (F := F) D.edges D.base σ = 0 := by
          by_contra hc
          exact hn (hT D hD σ hc)
        rw [hzero, mul_zero]
      have hCzero : cubeVec (F := F) C₀.edges C₀.base σ = 0 := by
        by_contra hc
        have hmem : σ ∈ S := by
          rw [← hS]
          exact mem_wordSupport.mpr hc
        exact hn (hST hmem)
      have heq := congrFun hdecomp σ
      rw [hCszero] at heq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCzero, mul_zero,
        zero_add] at heq
      exact hγne heq.symm
    have hσS : σ ∉ S := by
      intro hmem
      exact hγne (hout σ hmem)
    exact Finset.mem_sdiff.mpr ⟨hσT, hσS⟩
  have hScard : S.card = 2 ^ t := by
    rw [← hS, card_wordSupport_cubeVec C₀.edges C₀.disjoint C₀.base,
      C₀.length_eq]
  have hdiffcard : (T \ S).card + 2 ^ t = T.card := by
    calc
      (T \ S).card + 2 ^ t = (T \ S).card + S.card := by rw [hScard]
      _ = T.card := Finset.card_sdiff_add_card_eq_card hST
  have hpool' : T.card < 2 ^ t + 2 ^ t := by
    calc
      T.card < 2 ^ (t + 1) := hpool
      _ = 2 ^ t + 2 ^ t := by rw [pow_succ, Nat.mul_two]
  have hsum : (T \ S).card + 2 ^ t < 2 ^ t + 2 ^ t := hdiffcard.trans_lt hpool'
  have hdiff : (T \ S).card < 2 ^ t := (Nat.add_lt_add_iff_right).mp hsum
  have hγzero : γ = 0 := by
    by_contra hne
    have hge := two_pow_le_support_card_of_partSum_eq_zero hne t hγK
    have hle : (wordSupport γ).card ≤ (T \ S).card :=
      Finset.card_le_card hγsub
    have hlt : (wordSupport γ).card < 2 ^ t := lt_of_le_of_lt hle hdiff
    exact (Nat.not_le_of_gt hlt) hge
  refine ⟨a, ?_⟩
  rw [hγzero, add_zero] at hdecomp
  exact hdecomp

end Zpd.PaperM2.CubeSupportRigidity


namespace Zpd.PaperM2.CubeSupportRigidity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign

variable {m t : ℕ} {F : Type u} [Field F]

/-- **Scalar-cube or mixed-term dichotomy.** With the same `2 ^ (t + 1)`
ambient-pool bound, no on/off classification is assumed. Either the expansion
collapses, or a displayed term both differs from the reference support and
has a nonzero value on it. -/
theorem smul_or_exists_mixedTerm_of_offSupport_pool (C₀ : CubeTerm F m t)
    (S T : Finset (Equiv.Perm (Fin m)))
    (hS : wordSupport (cubeVec (F := F) C₀.edges C₀.base) = S)
    (hST : S ⊆ T) (hpool : T.card < 2 ^ (t + 1))
    (Cs : List (CubeTerm F m t))
    (hT : ∀ D ∈ Cs, ∀ σ, cubeVec (F := F) D.edges D.base σ ≠ 0 → σ ∈ T) :
    (∃ a : F, evalList Cs = a • cubeVec (F := F) C₀.edges C₀.base) ∨
      ∃ D ∈ Cs,
        wordSupport (cubeVec (F := F) D.edges D.base) ≠ S ∧
        ∃ σ ∈ S, cubeVec (F := F) D.edges D.base σ ≠ 0 := by
  by_cases hclass : ∀ D ∈ Cs,
      wordSupport (cubeVec (F := F) D.edges D.base) = S ∨
        ∀ σ ∈ S, cubeVec (F := F) D.edges D.base σ = 0
  · exact Or.inl (exists_smul_evalList_of_offSupport_pool
      C₀ S T hS hST hpool Cs hclass hT)
  · right
    push Not at hclass
    obtain ⟨D, hD, hne, hpartial⟩ := hclass
    exact ⟨D, hD, hne, hpartial⟩

end Zpd.PaperM2.CubeSupportRigidity
