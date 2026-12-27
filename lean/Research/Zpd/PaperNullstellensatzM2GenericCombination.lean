import Research.Zpd.PaperNullstellensatzM2TopStratum

/-!
# Generic scalar combinations of middle-connected coefficient vectors

For two coefficient vectors `α` and `β`, all staircase block sums of
`α + c • β` avoid cancellation outside an explicit finite set of scalars.
Consequently, over an infinite field, if both detected middle graphs are
connected and share a detected middle vertex, some scalar combination has
connected detected middle graph.  This is a generic-combination result; it
makes no assertion about a prescribed scalar combination.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

open Zpd.PaperM2.CubeFiltration

variable {m q u : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- The only scalars that can cancel a block sum which is nonzero in one of
`α` and `β`.  Including the ratio also when the denominator is zero only
enlarges this finite exceptional set. -/
noncomputable def cancellationScalars (α β : Equiv.Perm (Fin m) → F) : Finset F :=
  Finset.univ.image (fun z : Finset (Fin m) × Equiv.Perm (Fin m) =>
    -partSum α z.1 z.2 / partSum β z.1 z.2)

/-- Outside `cancellationScalars`, every block sum which is nonzero for one
summand remains nonzero for the scalar combination. -/
lemma partSum_add_smul_ne_zero_of_notMem_cancellationScalars
    (α β : Equiv.Perm (Fin m) → F) {c : F}
    (hc : c ∉ cancellationScalars α β) {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (h : partSum α U σ ≠ 0 ∨ partSum β U σ ≠ 0) :
    partSum (α + c • β) U σ ≠ 0 := by
  rw [partSum_add, partSum_smul]
  by_cases hβσ : partSum β U σ = 0
  · have hασ : partSum α U σ ≠ 0 := by
      rcases h with hασ | hβσ'
      · exact hασ
      · exact (hβσ' hβσ).elim
    rw [hβσ, mul_zero, add_zero]
    exact hασ
  · intro hzero
    have hceq : c = -partSum α U σ / partSum β U σ := by
      apply (eq_div_iff hβσ).mpr
      linear_combination hzero
    apply hc
    apply Finset.mem_image.mpr
    exact ⟨(U, σ), Finset.mem_univ (U, σ), hceq.symm⟩

/-- Exact detection description for every nonexceptional scalar. -/
theorem detected_add_smul_iff_of_notMem_cancellationScalars
    (α β : Equiv.Perm (Fin m) → F) {c : F}
    (hc : c ∉ cancellationScalars α β) (U : Finset (Fin m)) :
    Detected (α + c • β) U ↔ Detected α U ∨ Detected β U := by
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases hασ : partSum α U σ = 0
    · right
      refine ⟨σ, ?_⟩
      intro hβσ
      apply hσ
      rw [partSum_add, partSum_smul, hασ, hβσ, mul_zero, add_zero]
    · left
      exact ⟨σ, hασ⟩
  · intro h
    rcases h with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
    · exact ⟨σ, partSum_add_smul_ne_zero_of_notMem_cancellationScalars
        α β hc (Or.inl hσ)⟩
    · exact ⟨σ, partSum_add_smul_ne_zero_of_notMem_cancellationScalars
        α β hc (Or.inr hσ)⟩

/-- Transport a middle path along monotonicity of detection. -/
lemma middlePath_of_detected_mono {γ : Equiv.Perm (Fin m) → F}
    (hmono : ∀ U : Finset (Fin m), Detected α U → Detected γ U)
    {T V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (MiddleStep α q u) T V) :
    Relation.ReflTransGen (MiddleStep γ q u) T V := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A B hAB hBV ih =>
      rcases hAB with ⟨hAcard, hBcard, hAdet, hBdet, hunion⟩
      have hstep : MiddleStep γ q u A B :=
        ⟨hAcard, hBcard, hmono A hAdet, hmono B hBdet, hunion⟩
      exact (Relation.ReflTransGen.single hstep).trans ih

/-- A nonexceptional scalar combination of two middle-connected vectors is
middle-connected when the two vectors share a detected middle vertex. -/
theorem middleConnected_add_smul_of_notMem_cancellationScalars
    {c : F} (hc : c ∉ cancellationScalars α β)
    (hα : MiddleConnected α q u) (hβ : MiddleConnected β q u)
    (H : Finset (Fin m)) (hHcard : H.card = q)
    (hHα : Detected α H) (hHβ : Detected β H) :
    MiddleConnected (α + c • β) q u := by
  have hdet : ∀ U : Finset (Fin m),
      Detected (α + c • β) U ↔ Detected α U ∨ Detected β U :=
    detected_add_smul_iff_of_notMem_cancellationScalars α β hc
  have hαmono : ∀ U : Finset (Fin m),
      Detected α U → Detected (α + c • β) U := by
    intro U hU
    exact (hdet U).mpr (Or.inl hU)
  have hβmono : ∀ U : Finset (Fin m),
      Detected β U → Detected (α + c • β) U := by
    intro U hU
    exact (hdet U).mpr (Or.inr hU)
  intro T V hTcard hVcard hTdet hVdet
  have hT : Detected α T ∨ Detected β T := (hdet T).mp hTdet
  have hV : Detected α V ∨ Detected β V := (hdet V).mp hVdet
  have pathα : ∀ A B : Finset (Fin m), A.card = q → B.card = q →
      Detected α A → Detected α B →
      Relation.ReflTransGen (MiddleStep (α + c • β) q u) A B := by
    intro A B hAcard hBcard hA hB
    exact middlePath_of_detected_mono hαmono (hα A B hAcard hBcard hA hB)
  have pathβ : ∀ A B : Finset (Fin m), A.card = q → B.card = q →
      Detected β A → Detected β B →
      Relation.ReflTransGen (MiddleStep (α + c • β) q u) A B := by
    intro A B hAcard hBcard hA hB
    exact middlePath_of_detected_mono hβmono (hβ A B hAcard hBcard hA hB)
  rcases hT with hTα | hTβ <;> rcases hV with hVα | hVβ
  · exact pathα T V hTcard hVcard hTα hVα
  · exact (pathα T H hTcard hHcard hTα hHα).trans
      (pathβ H V hHcard hVcard hHβ hVβ)
  · exact (pathβ T H hTcard hHcard hTβ hHβ).trans
      (pathα H V hHcard hVcard hHα hVα)
  · exact pathβ T V hTcard hVcard hTβ hVβ

/-- Over an infinite field, two middle-connected vectors with a common
 detected middle vertex have a middle-connected scalar combination. -/
theorem exists_middleConnected_add_smul [Infinite F]
    (hα : MiddleConnected α q u) (hβ : MiddleConnected β q u)
    (H : Finset (Fin m)) (hHcard : H.card = q)
    (hHα : Detected α H) (hHβ : Detected β H) :
    ∃ c : F, MiddleConnected (α + c • β) q u := by
  obtain ⟨c, _hcuniv, hc⟩ :=
    Set.infinite_univ.exists_notMem_finset (cancellationScalars α β)
  exact ⟨c, middleConnected_add_smul_of_notMem_cancellationScalars
    hc hα hβ H hHcard hHα hHβ⟩

/-- The two labels occurring at a cube edge. -/
def edgeLabelPair {m : ℕ} (w : Equiv.Perm (Fin m)) (e : Edge m) :
    Finset (Fin m) := ({e.pos, e.succ} : Finset (Fin m)).map w.toEmbedding

lemma edgeLabelPair_eq_pair {m : ℕ} (w : Equiv.Perm (Fin m)) (e : Edge m) :
    edgeLabelPair w e = {w e.pos, w e.succ} := by
  ext x
  simp only [edgeLabelPair, Finset.mem_map, Finset.mem_insert,
    Finset.mem_singleton, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hx
    rcases hx with rfl | rfl
    · exact ⟨e.pos, Or.inl rfl, rfl⟩
    · exact ⟨e.succ, Or.inr rfl, rfl⟩

/-- The label matching associated with a cube. -/
noncomputable def cubePairs {m : ℕ} (l : List (Edge m))
    (w : Equiv.Perm (Fin m)) : Finset (Finset (Fin m)) :=
  l.toFinset.image (edgeLabelPair w)

lemma mem_cubePairs {m : ℕ} {l : List (Edge m)} {w : Equiv.Perm (Fin m)}
    {p : Finset (Fin m)} :
    p ∈ cubePairs l w ↔ ∃ e ∈ l, p = edgeLabelPair w e := by
  unfold cubePairs
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩

lemma edgeDisjoint_of_disjointEdges_of_mem {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) {e f : Edge m} (he : e ∈ l) (hf : f ∈ l)
    (hef : e ≠ f) : EdgeDisjoint e f := by
  induction l with
  | nil => exact (List.not_mem_nil he).elim
  | cons a l ih =>
      have htail : DisjointEdges l := disjointEdges_tail hl
      have hhead : ∀ g ∈ l, EdgeDisjoint a g := disjointEdges_head hl
      simp only [List.mem_cons] at he hf
      rcases he with rfl | he
      · rcases hf with rfl | hf
        · exact (hef rfl).elim
        · exact hhead f hf
      · rcases hf with rfl | hf
        · exact edgeDisjoint_symm (hhead e he)
        · exact ih htail he hf

lemma disjoint_positionPairs_of_edgeDisjoint {m : ℕ} {e f : Edge m}
    (h : EdgeDisjoint e f) :
    Disjoint ({e.pos, e.succ} : Finset (Fin m)) {f.pos, f.succ} := by
  have hpp : e.pos ≠ f.pos := edgeDisjoint_pos_ne h
  have hps : e.pos ≠ f.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Edge.succ] at hv
    unfold EdgeDisjoint at h
    exact by omega
  have hsp : e.succ ≠ f.pos := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Edge.succ] at hv
    unfold EdgeDisjoint at h
    exact by omega
  have hss : e.succ ≠ f.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Edge.succ] at hv
    unfold EdgeDisjoint at h
    exact by omega
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · rcases hy with heq | heq
    · exact hpp heq
    · exact hps heq
  · rcases hy with heq | heq
    · exact hsp heq
    · exact hss heq

lemma pairMatching_cubePairs {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) :
    PairMatching (cubePairs l w) := by
  constructor
  · intro p hp
    obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
    rw [edgeLabelPair_eq_pair]
    exact Finset.card_pair (w.injective.ne (Edge.pos_ne_succ e))
  · intro p hp r hr hpr
    obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
    obtain ⟨f, hf, rfl⟩ := mem_cubePairs.mp hr
    have hef : e ≠ f := by
      intro hef
      apply hpr
      rw [hef]
    have hd : EdgeDisjoint e f :=
      edgeDisjoint_of_disjointEdges_of_mem hl he hf hef
    exact (Finset.disjoint_map w.toEmbedding).mpr
      (disjoint_positionPairs_of_edgeDisjoint hd)

/-- Detection of an arbitrary cube is exactly cover by its label matching. -/
theorem matchingDetected_cubeVec {m : ℕ} {F : Type*} [Field F]
    {l : List (Edge m)} (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) :
    MatchingDetected (cubeVec (F := F) l w) (cubePairs l w) := by
  intro U
  rw [detected_cubeVec_iff_edgeCover l hl w U]
  constructor
  · intro hc p hp
    obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
    rcases hc e he with hpos | hsucc
    · refine ⟨w e.pos, Finset.mem_inter.mpr ⟨?_, hpos⟩⟩
      rw [edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self (w e.pos) {w e.succ}
    · refine ⟨w e.succ, Finset.mem_inter.mpr ⟨?_, hsucc⟩⟩
      rw [edgeLabelPair_eq_pair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (w e.succ))
  · intro hc e he
    have hcover := hc (edgeLabelPair w e) (mem_cubePairs.mpr ⟨e, he, rfl⟩)
    obtain ⟨x, hx⟩ := hcover
    have hxpair : x ∈ edgeLabelPair w e := (Finset.mem_inter.mp hx).1
    have hxU : x ∈ U := (Finset.mem_inter.mp hx).2
    have hx : x = w e.pos ∨ x = w e.succ := by
      rw [edgeLabelPair_eq_pair] at hxpair
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxpair
    rcases hx with rfl | rfl
    · exact Or.inl hxU
    · exact Or.inr hxU

/-- Every arbitrary cube has connected detected middle graph. -/
theorem middleConnected_cubeVec {m q u : ℕ} {F : Type*} [Field F]
    (hu : q + 1 ≤ u) {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) :
    MiddleConnected (cubeVec (F := F) l w) q u := by
  exact middleConnected_of_matchingDetected hu (pairMatching_cubePairs hl w)
    (matchingDetected_cubeVec hl w)

/-- Two cubes with a common middle cover have a middle-connected generic
scalar combination over every infinite field. -/
theorem exists_middleConnected_add_smul_cubeVec {m q u : ℕ} {F : Type*}
    [Field F] [Infinite F] (hu : q + 1 ≤ u)
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (H : Finset (Fin m)) (hHcard : H.card = q)
    (hcover₁ : EdgeCover l₁ w₁ H) (hcover₂ : EdgeCover l₂ w₂ H) :
    ∃ c : F, MiddleConnected
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) q u := by
  exact exists_middleConnected_add_smul
    (middleConnected_cubeVec hu hl₁ w₁) (middleConnected_cubeVec hu hl₂ w₂)
    H hHcard (detected_cubeVec_of_edgeCover l₁ hl₁ w₁ H hcover₁)
    (detected_cubeVec_of_edgeCover l₂ hl₂ w₂ H hcover₂)

end Zpd.PaperM2.PartitionKernel
