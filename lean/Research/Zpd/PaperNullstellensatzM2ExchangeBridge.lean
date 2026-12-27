import Research.Zpd.PaperNullstellensatzM2MiddleLevel
import Research.Zpd.PaperNullstellensatzM2EvenExchange

/-!
# Exchange-neighborhood and scalar-bridge lemmas at the even boundary

This file records two consequences of the canonical detected-exchange and
staircase-partition machinery.

* Every detected `q`-set `T` and every label `b` outside `T` have a
  `MiddleStep` to a detected `q`-set obtained by adding `b` and deleting one
  element of `T` (`middleStep_of_exists_exchange_even`).
* If two detected sets carry unequal local partition scalars, then the union
  of the two sets has cardinality at least `d`, and no third detected set can
  simultaneously form a `< d` union with both
  (`not_detected_of_scalars_ne_of_union_lt`).  At the even boundary this rules
  out any detected common one-exchange neighbour of a pair of detected
  `q`-sets with unequal scalars, which is the exact local obstruction recorded
  in the first open stratum.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d q : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- Adding an outside label and deleting an element of a `q`-set preserves the
cardinality `q`. -/
lemma card_exchange_eq {T : Finset (Fin m)} {a b : Fin m}
    (hTcard : T.card = q) (ha : a ∈ T) (hb : b ∉ T) :
    (insert b (T.erase a)).card = q := by
  have hbErase : b ∉ T.erase a := by
    intro hb'
    exact hb (Finset.mem_of_mem_erase hb')
  rw [Finset.card_insert_of_notMem hbErase, Finset.card_erase_of_mem ha, hTcard]
  have hqpos : 0 < q := by
    rw [← hTcard]
    exact Finset.card_pos.mpr ⟨a, ha⟩
  exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hqpos)

/-- The union of `T` with an exchange `insert b (T.erase a)` is `insert b T`,
hence has cardinality `q + 1`. -/
lemma card_union_exchange_eq {T : Finset (Fin m)} {a b : Fin m}
    (hTcard : T.card = q) (_ha : a ∈ T) (hb : b ∉ T) :
    (T ∪ insert b (T.erase a)).card = q + 1 := by
  have hunion : T ∪ insert b (T.erase a) = insert b T := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxT | hxS
      · by_cases hxb : x = b
        · subst x
          exact Finset.mem_insert_self b T
        · exact Finset.mem_insert_of_mem hxT
      · rcases Finset.mem_insert.mp hxS with hxb | hxErase
        · subst x
          exact Finset.mem_insert_self b T
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hxErase)
    · intro hx
      rcases Finset.mem_insert.mp hx with hxb | hxT
      · subst x
        exact Finset.mem_union_right T (Finset.mem_insert_self b (T.erase a))
      · exact Finset.mem_union_left _ hxT
  rw [hunion, Finset.card_insert_of_notMem hb, hTcard]

/-- The detected-exchange theorem yields a concrete `MiddleStep` from `T` to a
detected exchange neighbour. -/
theorem middleStep_of_exists_exchange_even
    {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F)
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q) (hTdet : Detected α T)
    (b : Fin (2 * q)) (hb : b ∉ T) :
    ∃ a ∈ T, MiddleStep α q (q + 1) T (insert b (T.erase a)) := by
  obtain ⟨a, haT, hdet⟩ :=
    Zpd.PaperM2.EvenBoundary.exists_detected_exchange_even α T hTcard hTdet b hb
  exact ⟨a, haT, hTcard, card_exchange_eq hTcard haT hb, hTdet, hdet,
    le_of_eq (card_union_exchange_eq hTcard haT hb)⟩

/-- Two detected sets with a common detected set whose unions with both have
cardinality `< d` carry the same local partition scalar.  This is the basic
"common bridge" synchronization lemma. -/
theorem scalars_eq_of_detected_union_lt
    (hP : PartitionProp α β d)
    (hUVcard : (T ∪ V).card < d)
    (hTdet : Detected α T) (hVdet : Detected α V)
    {lamT lamV : F}
    (hTlam : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hVlam : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  obtain ⟨lamU, hUlam⟩ := hP (T ∪ V) hUVcard
  obtain ⟨σT, hσT⟩ := hTdet
  obtain ⟨σV, hσV⟩ := hVdet
  have hTU : lamT = lamU :=
    lam_eq_of_subset (Finset.subset_union_left) hTlam hUlam σT hσT
  have hTV : lamV = lamU :=
    lam_eq_of_subset (Finset.subset_union_right) hVlam hUlam σV hσV
  exact hTU.trans hTV.symm

/-- **No detected common bridge across unequal scalars.**  Suppose `T` and `V`
are detected and carry unequal local scalars.  Then any `W` whose union with
`T` and with `V` both has cardinality `< d` cannot be detected. -/
theorem not_detected_of_scalars_ne_of_union_lt
    (hP : PartitionProp α β d)
    (hWcard : W.card < d)
    (hTdet : Detected α T) (hVdet : Detected α V)
    {lamT lamV : F}
    (hTlam : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hVlam : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV)
    (hTWcard : (T ∪ W).card < d) (hVWcard : (V ∪ W).card < d) :
    ¬ Detected α W := by
  intro hWdet
  obtain ⟨lamW, hWlam⟩ := hP W hWcard
  obtain ⟨lamTW, hTWlam⟩ := hP (T ∪ W) hTWcard
  obtain ⟨lamVW, hVWlam⟩ := hP (V ∪ W) hVWcard
  obtain ⟨σT, hσT⟩ := hTdet
  obtain ⟨σV, hσV⟩ := hVdet
  obtain ⟨σW, hσW⟩ := hWdet
  have hT_TW : lamT = lamTW :=
    lam_eq_of_subset Finset.subset_union_left hTlam hTWlam σT hσT
  have hW_TW : lamW = lamTW :=
    lam_eq_of_subset Finset.subset_union_right hWlam hTWlam σW hσW
  have hV_VW : lamV = lamVW :=
    lam_eq_of_subset Finset.subset_union_left hVlam hVWlam σV hσV
  have hW_VW : lamW = lamVW :=
    lam_eq_of_subset Finset.subset_union_right hWlam hVWlam σW hσW
  exact hne (hT_TW.trans (hW_TW.symm.trans (hW_VW.trans hV_VW.symm)))

/-- **Even-boundary common-neighbour obstruction.**  Let `d = q + 2` and let
`T`, `V`, `W` be `q`-sets.  If `T` and `V` are detected with unequal local
scalars, and if `W` is one exchange away from each (`|T ∪ W| ≤ q + 1` and
`|V ∪ W| ≤ q + 1`), then `W` is undetected.  In particular, for the first
open stratum `(m,q,t) = (10,5,4)`, a hypothetical pair of differently-scaled
detected `q`-sets cannot have a detected common neighbour. -/
theorem evenBoundary_commonNeighbor_not_detected
    (hP : PartitionProp α β (q + 2))
    (_hTcard : T.card = q) (_hVcard : V.card = q) (hWcard : W.card = q)
    (hTdet : Detected α T) (hVdet : Detected α V)
    {lamT lamV : F}
    (hTlam : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hVlam : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV)
    (hTW : (T ∪ W).card ≤ q + 1) (hVW : (V ∪ W).card ≤ q + 1) :
    ¬ Detected α W := by
  have hWlt : W.card < q + 2 := by
    rw [hWcard]
    exact Nat.lt_add_of_pos_right (by norm_num)
  have hTWlt : (T ∪ W).card < q + 2 := Nat.lt_succ_of_le hTW
  have hVWlt : (V ∪ W).card < q + 2 := Nat.lt_succ_of_le hVW
  exact not_detected_of_scalars_ne_of_union_lt hP hWlt hTdet hVdet
    hTlam hVlam hne hTWlt hVWlt

/-- Two detected `q`-sets sharing a detected `q`-set with one-exchange unions
are joined by a two-step `MiddleStep` path. -/
theorem middleConnected_of_common_detected_qset
    (hTcard : T.card = q) (hVcard : V.card = q) (hWcard : W.card = q)
    (hTdet : Detected α T) (hVdet : Detected α V) (hWdet : Detected α W)
    (hTW : (T ∪ W).card ≤ q + 1) (hWV : (W ∪ V).card ≤ q + 1) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) T V := by
  have h1 : MiddleStep α q (q + 1) T W :=
    ⟨hTcard, hWcard, hTdet, hWdet, hTW⟩
  have h2 : MiddleStep α q (q + 1) W V :=
    ⟨hWcard, hVcard, hWdet, hVdet, hWV⟩
  exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)

end Zpd.PaperM2.PartitionKernel
