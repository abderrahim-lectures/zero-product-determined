import Research.Zpd.PaperNullstellensatzM2RepeatedMatching

/-!
# Joint retained-position cancellation in arbitrary cube expansions

A distinguished nonzero cube block in an undetected expansion must have a
competitor in the same staircase block.  The competitor consequently realizes
all retained-label positions of the distinguished support word at once.  This
extends the two-cube same-block cancellation lemma to an arbitrary list.

The contrapositive is a survival criterion for a joint-private position tuple.
It applies when every individual position occurs in some competitor, provided
no single competitor realizes the whole tuple.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.JointPositionCancellation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.RepeatedMatching

universe u

variable {F : Type u} [Field F]

/-- **Exact residual-block equation.**  If a covered distinguished cube has a
support word `τ` but the full expansion is undetected at `U`, then the tail's
block sum is exactly the negative of the distinguished signed coefficient.
No hypothesis on the tail's matchings or coefficients is needed. -/
theorem partSum_evalList_eq_neg_of_not_detected {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hnot : ¬ Detected (eval C + evalList Cs) U) :
    partSum (evalList Cs) U τ =
      -(C.coeff * cubeVec (F := F) C.edges C.base τ) := by
  have hzero : partSum (eval C + evalList Cs) U τ = 0 := by
    by_contra hne
    exact hnot ⟨τ, hne⟩
  rw [partSum_add] at hzero
  have hCblock : partSum (cubeVec (F := F) C.edges C.base) U τ =
      cubeVec (F := F) C.edges C.base τ :=
    partSum_cubeVec_eq_apply_of_support C.disjoint C.base τ U hCcover hτ
  have hCvalue : partSum (eval C) U τ =
      C.coeff * cubeVec (F := F) C.edges C.base τ := by
    unfold eval
    rw [partSum_smul, hCblock]
  rw [hCvalue] at hzero
  linear_combination hzero

/-- **Joint-position competitor.**  Let `C` be covered at `U`, with nonzero
signed coefficient and a support word `τ`.  If `eval C + evalList Cs` is not
detected at `U`, then some listed term `D` has nonzero coefficient and a
support word `ρ` in the same `U`-block as `τ`.  In particular, `ρ` realizes
the entire tuple of positions occupied by the retained labels in `τ`.

The term `D` comes from the tail list, so even an occurrence with the same
cube data as `C` is a genuinely separate contribution to the expansion. -/
theorem exists_jointPosition_competitor_of_not_detected {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hCcoeff : C.coeff ≠ 0) (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hnot : ¬ Detected (eval C + evalList Cs) U) :
    ∃ D ∈ Cs, ∃ ρ : Equiv.Perm (Fin m),
      D.coeff ≠ 0 ∧ cubeVec (F := F) D.edges D.base ρ ≠ 0 ∧
      SameBlock U τ ρ ∧ (∀ r ∈ U, ρ.symm r = τ.symm r) ∧
      partSum (cubeVec (F := F) D.edges D.base) U τ =
        cubeVec (F := F) D.edges D.base ρ := by
  have hzero : partSum (eval C + evalList Cs) U τ = 0 := by
    by_contra hne
    exact hnot ⟨τ, hne⟩
  rw [partSum_add] at hzero
  have hCpart : partSum (eval C) U τ ≠ 0 := by
    unfold eval
    rw [partSum_smul]
    have hCblock : partSum (cubeVec (F := F) C.edges C.base) U τ =
        cubeVec (F := F) C.edges C.base τ :=
      partSum_cubeVec_eq_apply_of_support C.disjoint C.base τ U hCcover hτ
    rw [hCblock]
    exact mul_ne_zero hCcoeff hτ
  have htail : partSum (evalList Cs) U τ ≠ 0 := by
    intro htailzero
    rw [htailzero, add_zero] at hzero
    exact hCpart hzero
  rw [partSum_evalList] at htail
  obtain ⟨x, hxmem, hx⟩ := exists_mem_of_list_sum_ne_zero htail
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hxmem
  have hDcoeff : D.coeff ≠ 0 := by
    intro hcoeff
    rw [hcoeff, zero_mul] at hx
    exact hx rfl
  have hDpart : partSum (cubeVec (F := F) D.edges D.base) U τ ≠ 0 := by
    intro hpart
    rw [hpart, mul_zero] at hx
    exact hx rfl
  obtain ⟨ρ, hτρ, hρ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hDpart
  have hDcover : EdgeCover D.edges D.base U :=
    (detected_cubeVec_iff_edgeCover (F := F) D.edges D.disjoint D.base U).mp
      ⟨τ, hDpart⟩
  have hDblock : partSum (cubeVec (F := F) D.edges D.base) U ρ =
      cubeVec (F := F) D.edges D.base ρ :=
    partSum_cubeVec_eq_apply_of_support D.disjoint D.base ρ U hDcover hρ
  have hDvalue : partSum (cubeVec (F := F) D.edges D.base) U τ =
      cubeVec (F := F) D.edges D.base ρ := by
    calc
      partSum (cubeVec (F := F) D.edges D.base) U τ =
          partSum (cubeVec (F := F) D.edges D.base) U ρ :=
        partSum_congr _ hτρ
      _ = cubeVec (F := F) D.edges D.base ρ := hDblock
  refine ⟨D, hD, ρ, hDcoeff, hρ, hτρ, ?_, hDvalue⟩
  intro r hrU
  have hpos : τ.symm r = ρ.symm r :=
    Zpd.PaperM2.PartitionKernel.symm_eq_of_sameBlock_of_mem hτρ hrU
  exact hpos.symm

/-- **Joint-private survival.**  A nonzero support block of `C` survives the
whole expansion when every support word of every competing cube misses at
least one retained-label position of `τ`.  The missing label may depend on
both the competing cube and its support word.

This weakens one-private-position isolation: all positions of `τ` may occur
separately in competitors, as long as no competitor realizes their joint
pattern on `U`. -/
theorem detected_eval_add_evalList_of_jointPrivate {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hCcoeff : C.coeff ≠ 0) (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hprivate : ∀ D ∈ Cs, ∀ ρ : Equiv.Perm (Fin m),
      cubeVec (F := F) D.edges D.base ρ ≠ 0 →
        ∃ r ∈ U, ρ.symm r ≠ τ.symm r) :
    Detected (eval C + evalList Cs) U := by
  by_contra hnot
  obtain ⟨D, hD, ρ, _hDcoeff, hρ, _hτρ, hpos, _hDvalue⟩ :=
    exists_jointPosition_competitor_of_not_detected
      C Cs hCcoeff hCcover hτ hnot
  obtain ⟨r, hrU, hne⟩ := hprivate D hD ρ hρ
  exact hne (hpos r hrU)

/-- **Common-matching connectivity from joint-private blocks.**  Suppose all
signed cubes have one matching and every middle cover containing `r` has a
support word of `C` whose joint retained-position pattern occurs in no other
listed cube.  Then every such cover is detected, and the canonical
forcing-label hub gives middle connectivity.

The private word may depend on the middle cover, and no individual position
is required to be private. -/
theorem middleConnected_eval_add_evalList_of_jointPrivate {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (r : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hprivate : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → r ∈ U →
        ∃ τ : Equiv.Perm (Fin (2 * q)),
          cubeVec (F := F) C.edges C.base τ ≠ 0 ∧
          ∀ D ∈ Cs, ∀ ρ : Equiv.Perm (Fin (2 * q)),
            cubeVec (F := F) D.edges D.base ρ ≠ 0 →
              ∃ s ∈ U, ρ.symm s ≠ τ.symm s) :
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
  intro U hUcard hUcover hrU
  obtain ⟨τ, hτ, hτprivate⟩ := hprivate U hUcard hUcover hrU
  have hCcover : EdgeCover C.edges C.base U :=
    Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs hUcover
  exact detected_eval_add_evalList_of_jointPrivate
    C Cs (hcoeff C List.mem_cons_self) hCcover hτ hτprivate

/-- **Higher-detected depth-three cancellation data.**  If every detected set
of a signed depth-three expansion has more than three labels, then every
nonzero covered cube block on a triple has a competitor realizing its full
position tuple on that triple.  Thus a joint-private triple block would
produce exactly the small detection excluded by the higher long lower route. -/
theorem exists_depthThree_jointPosition_competitor_of_higherDetected {q : ℕ}
    (C : CubeTerm F (2 * q) 3) (Cs : List (CubeTerm F (2 * q) 3))
    {U : Finset (Fin (2 * q))} {τ : Equiv.Perm (Fin (2 * q))}
    (hUcard : U.card = 3) (hCcoeff : C.coeff ≠ 0)
    (hCcover : EdgeCover C.edges C.base U)
    (hτ : cubeVec (F := F) C.edges C.base τ ≠ 0)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + evalList Cs) T → 3 < T.card) :
    ∃ D ∈ Cs, ∃ ρ : Equiv.Perm (Fin (2 * q)),
      D.coeff ≠ 0 ∧ cubeVec (F := F) D.edges D.base ρ ≠ 0 ∧
      SameBlock U τ ρ ∧ (∀ r ∈ U, ρ.symm r = τ.symm r) ∧
      partSum (cubeVec (F := F) D.edges D.base) U τ =
        cubeVec (F := F) D.edges D.base ρ := by
  apply exists_jointPosition_competitor_of_not_detected
    C Cs hCcoeff hCcover hτ
  intro hdet
  have hgt := hhigher U hdet
  rw [hUcard] at hgt
  exact (Nat.lt_irrefl 3 hgt).elim

end Zpd.PaperM2.JointPositionCancellation
