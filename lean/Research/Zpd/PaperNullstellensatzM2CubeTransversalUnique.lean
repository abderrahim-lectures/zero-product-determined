import Research.Zpd.PaperNullstellensatzM2GlobalCubeSign

/-!
# Unique minimum transversals under complementary isolation

If a pair matching is covered by both `T` and its complement, every pair has
exactly one label in `T`. Consequently all minimum transversals contained in
`T` coincide. A nonzero cube word isolated by both sets therefore determines
its minimum cancelling transversal uniquely.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeTransversalUnique

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.GlobalCubeSign

variable {F : Type*} [Field F]

/-- Two members of `p ∩ T` coincide when the two-element set `p` meets both
`T` and its complement. -/
lemma eq_of_mem_inter_of_card_two_of_cover_compl {m : ℕ}
    {p T : Finset (Fin m)} (hp : p.card = 2)
    (hT : (p ∩ T).Nonempty) (hC : (p ∩ Tᶜ).Nonempty)
    {x y : Fin m} (hx : x ∈ p ∩ T) (hy : y ∈ p ∩ T) : x = y := by
  obtain ⟨a, b, hab, hpEq⟩ := Finset.card_eq_two.mp hp
  have hsomeT : a ∈ T ∨ b ∈ T := by
    obtain ⟨z, hz⟩ := hT
    have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
    have hzp : z ∈ p := (Finset.mem_inter.mp hz).1
    rw [hpEq] at hzp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzp
    rcases hzp with rfl | rfl
    · exact Or.inl hzT
    · exact Or.inr hzT
  have hsomeC : a ∉ T ∨ b ∉ T := by
    obtain ⟨z, hz⟩ := hC
    have hzC : z ∉ T := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
    have hzp : z ∈ p := (Finset.mem_inter.mp hz).1
    rw [hpEq] at hzp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzp
    rcases hzp with rfl | rfl
    · exact Or.inl hzC
    · exact Or.inr hzC
  have hone : (a ∈ T ∧ b ∉ T) ∨ (a ∉ T ∧ b ∈ T) := by
    rcases hsomeT with haT | hbT
    · rcases hsomeC with haC | hbC
      · exact (haC haT).elim
      · exact Or.inl ⟨haT, hbC⟩
    · rcases hsomeC with haC | hbC
      · exact Or.inr ⟨haC, hbT⟩
      · exact (hbC hbT).elim
  have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
  have hyT : y ∈ T := (Finset.mem_inter.mp hy).2
  have hxp : x ∈ p := (Finset.mem_inter.mp hx).1
  have hyp : y ∈ p := (Finset.mem_inter.mp hy).1
  rw [hpEq] at hxp hyp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxp hyp
  rcases hone with ⟨haT, hbC⟩ | ⟨haC, hbT⟩
  · have hxa : x = a := by
      rcases hxp with hxa | hxb
      · exact hxa
      · exact (hbC (hxb ▸ hxT)).elim
    have hya : y = a := by
      rcases hyp with hya | hyb
      · exact hya
      · exact (hbC (hyb ▸ hyT)).elim
    exact hxa.trans hya.symm
  · have hxb : x = b := by
      rcases hxp with hxa | hxb
      · exact (haC (hxa ▸ hxT)).elim
      · exact hxb
    have hyb : y = b := by
      rcases hyp with hya | hyb
      · exact (haC (hya ▸ hyT)).elim
      · exact hyb
    exact hxb.trans hyb.symm

/-- Minimum transversals contained in `T` are unique when the matching is
also covered by `Tᶜ`. -/
theorem pairCover_subset_card_unique_of_cover_compl {m : ℕ}
    {P : Finset (Finset (Fin m))} (hP : PairMatching P)
    {T : Finset (Fin m)} (hT : PairCover P T) (hC : PairCover P Tᶜ)
    {S R : Finset (Fin m)}
    (hST : S ⊆ T) (hScard : S.card = P.card) (hS : PairCover P S)
    (hRT : R ⊆ T) (hRcard : R.card = P.card) (hR : PairCover P R) :
    S = R := by
  have hinter : PairCover P (S ∩ R) := by
    intro p hp
    obtain ⟨x, hx⟩ := hS p hp
    obtain ⟨y, hy⟩ := hR p hp
    have hxT : x ∈ p ∩ T := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, hST (Finset.mem_inter.mp hx).2⟩
    have hyT : y ∈ p ∩ T := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hy).1, hRT (Finset.mem_inter.mp hy).2⟩
    have hxy : x = y := eq_of_mem_inter_of_card_two_of_cover_compl
      (hP.1 p hp) (hT p hp) (hC p hp) hxT hyT
    refine ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, ?_⟩⟩
    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, ?_⟩
    rw [hxy]
    exact (Finset.mem_inter.mp hy).2
  obtain ⟨Q, hQinter, hQcard, _hQcover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hP hinter
  have hQS : Q ⊆ S := hQinter.trans Finset.inter_subset_left
  have hQR : Q ⊆ R := hQinter.trans Finset.inter_subset_right
  have hQeqS : Q = S := by
    apply Finset.eq_of_subset_of_card_le hQS
    rw [hQcard, hScard]
  have hQeqR : Q = R := by
    apply Finset.eq_of_subset_of_card_le hQR
    rw [hQcard, hRcard]
  exact hQeqS.symm.trans hQeqR

/-- A nonzero cube coefficient at an isolated word forces edge coverage. -/
lemma edgeCover_of_isolates_of_cubeVec_ne_zero {m : ℕ}
    {l : List (Edge m)} (hl : DisjointEdges l) (w : Equiv.Perm (Fin m))
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hisol : Isolates U σ) (hσ : cubeVec (F := F) l w σ ≠ 0) :
    EdgeCover l w U := by
  apply (detected_cubeVec_iff_edgeCover (F := F) l hl w U).mp
  refine ⟨σ, ?_⟩
  rw [partSum_of_singleton _ hisol]
  exact hσ

/-- **Cube-transversal uniqueness.** Two minimum transversals contained in
`T` for one nonzero cube word agree when both `T` and `Tᶜ` isolate that word. -/
theorem minimum_transversal_unique_of_isolates_compl {m t : ℕ}
    (C : CubeTerm F m t) {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ)
    (hσ : cubeVec (F := F) C.edges C.base σ ≠ 0)
    {S R : Finset (Fin m)}
    (hST : S ⊆ T) (hScard : S.card = C.edges.length)
    (hScover : EdgeCover C.edges C.base S)
    (hRT : R ⊆ T) (hRcard : R.card = C.edges.length)
    (hRcover : EdgeCover C.edges C.base R) : S = R := by
  have hcoverT : EdgeCover C.edges C.base T :=
    edgeCover_of_isolates_of_cubeVec_ne_zero C.disjoint C.base hTisol hσ
  have hcoverC : EdgeCover C.edges C.base Tᶜ :=
    edgeCover_of_isolates_of_cubeVec_ne_zero C.disjoint C.base hTCisol hσ
  have hpairT : PairCover (cubePairs C.edges C.base) T :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base T).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base T hcoverT)
  have hpairC : PairCover (cubePairs C.edges C.base) Tᶜ :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base Tᶜ).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base Tᶜ hcoverC)
  have hpairS : PairCover (cubePairs C.edges C.base) S :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base S).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base S hScover)
  have hpairR : PairCover (cubePairs C.edges C.base) R :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base R).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base R hRcover)
  apply pairCover_subset_card_unique_of_cover_compl
    (pairMatching_cubePairs C.disjoint C.base) hpairT hpairC hST
  · exact hScard.trans (card_cubePairs C.disjoint C.base).symm
  · exact hpairS
  · exact hRT
  · exact hRcard.trans (card_cubePairs C.disjoint C.base).symm
  · exact hpairR

/-- Each pair of a cube supported at a complementary-isolated word has exactly
one label in the isolating set. -/
lemma card_edgeLabelPair_inter_eq_one_of_isolates_compl {m t : ℕ}
    (C : CubeTerm F m t) {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ)
    (hσ : cubeVec (F := F) C.edges C.base σ ≠ 0)
    {e : Edge m} (he : e ∈ C.edges) :
    (edgeLabelPair C.base e ∩ T).card = 1 := by
  have hcoverT : EdgeCover C.edges C.base T :=
    edgeCover_of_isolates_of_cubeVec_ne_zero C.disjoint C.base hTisol hσ
  have hcoverC : EdgeCover C.edges C.base Tᶜ :=
    edgeCover_of_isolates_of_cubeVec_ne_zero C.disjoint C.base hTCisol hσ
  have hpairT : PairCover (cubePairs C.edges C.base) T :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base T).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base T hcoverT)
  have hpairC : PairCover (cubePairs C.edges C.base) Tᶜ :=
    (matchingDetected_cubeVec (F := F) C.disjoint C.base Tᶜ).mp
      (detected_cubeVec_of_edgeCover (F := F) C.edges C.disjoint C.base Tᶜ hcoverC)
  have hp : edgeLabelPair C.base e ∈ cubePairs C.edges C.base :=
    mem_cubePairs.mpr ⟨e, he, rfl⟩
  rw [Finset.card_eq_one_iff_existsUnique]
  obtain ⟨x, hx⟩ := hpairT (edgeLabelPair C.base e) hp
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact eq_of_mem_inter_of_card_two_of_cover_compl
    ((pairMatching_cubePairs C.disjoint C.base).1 _ hp)
    (hpairT _ hp) (hpairC _ hp) hy hx

/-- Away from its unique minimum transversal, a complementary-isolated cube
has zero block sums. This eliminates that cube as a cancelling contributor on
every other same-cardinality subset of `T`. -/
theorem partSum_cubeVec_eq_zero_of_ne_minimum_transversal {m t : ℕ}
    (D : CubeTerm F m t) {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ)
    (hσ : cubeVec (F := F) D.edges D.base σ ≠ 0)
    {S R : Finset (Fin m)}
    (hST : S ⊆ T) (hScard : S.card = D.edges.length)
    (hRT : R ⊆ T) (hRcard : R.card = D.edges.length)
    (hRcover : EdgeCover D.edges D.base R) (hne : S ≠ R)
    (ρ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) D.edges D.base) S ρ = 0 := by
  have hnotcover : ¬ EdgeCover D.edges D.base S := by
    intro hScover
    apply hne
    exact minimum_transversal_unique_of_isolates_compl D hTisol hTCisol hσ
      hST hScard hScover hRT hRcard hRcover
  unfold EdgeCover at hnotcover
  push Not at hnotcover
  obtain ⟨e, he, hmiss⟩ := hnotcover
  exact partSum_cubeVec_eq_zero_of_missing D.edges D.disjoint D.base S e he hmiss ρ

end Zpd.PaperM2.CubeTransversalUnique
