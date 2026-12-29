import Research.Zpd.PaperNullstellensatzM2DepthFourMultiCube

/-!
# Uniform detection on minimum transversals of one matching

A finite signed-cube expansion with one common label matching has the same
detected status at every minimum transversal of that matching.  The proof uses
coefficient signs, not merely cube supports.  If a matching pair occupies an
adjacent edge `e` in a word, right multiplication by `edgePerm e` negates the
whole expansion at that word.  The same multiplication reindexes a block at a
minimum transversal to the block at the transversal with the other endpoint of
the pair selected.

This is a common-matching result.  It does not assert detection-union for sums
of different matching classes, and it does not by itself close the `q = 6`
tripartite branch.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MinimumTransversal

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubePosition
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.StaircasePencil
open Zpd.PaperM2.CubeSurvival

universe u
variable {F : Type u} [Field F]

/-- Swapping adjacent positions has the same effect on inverse positions as
swapping the two labels in the opposite direction.  The pair may occur in
either orientation. -/
lemma symm_mul_edgePerm_swap_apply {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {e : Edge m} {a b x : Fin m}
    (hpair : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a)) :
    (σ * edgePerm e).symm (Equiv.swap a b x) = σ.symm x := by
  apply (σ * edgePerm e).injective
  simp only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
  rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · by_cases hxa : x = a
    · subst x
      have hpos : σ.symm a = e.pos := by rw [← ha, Equiv.symm_apply_apply]
      rw [hpos, edgePerm_apply_pos, hb, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst x
        have hpos : σ.symm b = e.succ := by rw [← hb, Equiv.symm_apply_apply]
        rw [hpos, edgePerm_apply_succ, ha, Equiv.swap_apply_right]
      · have hpos : σ.symm x ≠ e.pos := by
          intro h
          apply hxa
          rw [← ha, ← h, Equiv.apply_symm_apply]
        have hsucc : σ.symm x ≠ e.succ := by
          intro h
          apply hxb
          rw [← hb, ← h, Equiv.apply_symm_apply]
        rw [edgePerm_apply_of_ne e hpos hsucc, Equiv.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · by_cases hxa : x = a
    · subst x
      have hpos : σ.symm a = e.succ := by rw [← ha, Equiv.symm_apply_apply]
      rw [hpos, edgePerm_apply_succ, hb, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst x
        have hpos : σ.symm b = e.pos := by rw [← hb, Equiv.symm_apply_apply]
        rw [hpos, edgePerm_apply_pos, ha, Equiv.swap_apply_right]
      · have hpos : σ.symm x ≠ e.pos := by
          intro h
          apply hxb
          rw [← hb, ← h, Equiv.apply_symm_apply]
        have hsucc : σ.symm x ≠ e.succ := by
          intro h
          apply hxa
          rw [← ha, ← h, Equiv.apply_symm_apply]
        rw [edgePerm_apply_of_ne e hpos hsucc, Equiv.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- The retained-label swap and adjacent-position swap cancel exactly in the
`before` key. -/
lemma before_map_swap_mul_edgePerm {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {e : Edge m} {a b : Fin m}
    (hpair : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a))
    (T : Finset (Fin m)) (j : Fin m) :
    before (T.map (Equiv.swap a b).toEmbedding) (σ * edgePerm e) j =
      before T σ (Equiv.swap a b j) := by
  have hsymm (x : Fin m) :
      (σ * edgePerm e).symm x = σ.symm (Equiv.swap a b x) := by
    have h := symm_mul_edgePerm_swap_apply (σ := σ) (e := e)
      (a := a) (b := b) (x := Equiv.swap a b x) hpair
    simpa only [Equiv.swap_apply_self] using h
  unfold before
  apply Finset.card_bijective (fun x => Equiv.swap a b x) (Equiv.swap a b).bijective
  intro x
  constructor
  · intro hx
    obtain ⟨hxmap, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp hxmap
    subst x
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · change (Equiv.swap a b) ((Equiv.swap a b) y) ∈ T
      simpa only [Equiv.swap_apply_self] using hyT
    · simpa only [hsymm, Equiv.swap_apply_self] using hxlt
  · intro hx
    obtain ⟨hxT, hxlt⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    have hxmap : x ∈ T.map (Equiv.swap a b).toEmbedding := by
      apply Finset.mem_map.mpr
      refine ⟨Equiv.swap a b x, ?_, ?_⟩
      · exact hxT
      · exact Equiv.swap_apply_self a b x
    refine ⟨hxmap, ?_⟩
    simpa only [hsymm] using hxlt

/-- Adjacent-position multiplication transports `SameBlock` to the retained
set obtained by swapping the two labels on that edge. -/
lemma sameBlock_map_swap_mul_edgePerm {m : ℕ} {σ τ : Equiv.Perm (Fin m)}
    {e : Edge m} {a b : Fin m} {T : Finset (Fin m)}
    (hσ : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a))
    (hτ : (τ e.pos = a ∧ τ e.succ = b) ∨ (τ e.pos = b ∧ τ e.succ = a))
    (hblock : SameBlock T σ τ) :
    SameBlock (T.map (Equiv.swap a b).toEmbedding)
      (σ * edgePerm e) (τ * edgePerm e) := by
  rw [sameBlock_iff_blockKey] at hblock ⊢
  funext j
  rw [before_map_swap_mul_edgePerm hσ, before_map_swap_mul_edgePerm hτ]
  exact congrFun hblock (Equiv.swap a b j)

/-- Swapping the retained labels twice restores the original retained set. -/
lemma map_swap_map_swap {m : ℕ} (T : Finset (Fin m)) (a b : Fin m) :
    (T.map (Equiv.swap a b).toEmbedding).map (Equiv.swap b a).toEmbedding = T := by
  rw [Finset.map_map]
  have he : (Equiv.swap a b).toEmbedding.trans (Equiv.swap b a).toEmbedding =
      Function.Embedding.refl (Fin m) := by
    ext x
    simp [Function.Embedding.trans, Equiv.swap_comm, Equiv.swap_apply_self]
  rw [he, Finset.map_refl]

/-- The mapped transversal is the usual erase-and-insert exchange. -/
lemma map_swap_eq_insert_erase {m : ℕ} {T : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ T) (hb : b ∉ T) :
    T.map (Equiv.swap a b).toEmbedding = insert b (T.erase a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp hx
    subst x
    change (Equiv.swap a b) y ∈ insert b (T.erase a)
    by_cases hya : y = a
    · subst y
      rw [Equiv.swap_apply_left]
      exact Finset.mem_insert_self b (T.erase a)
    · by_cases hyb : y = b
      · subst y
        exact (hb hyT).elim
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hya, hyT⟩)
  · intro hx
    rcases Finset.mem_insert.mp hx with hxb | hxerase
    · subst x
      apply Finset.mem_map.mpr
      exact ⟨a, ha, Equiv.swap_apply_left a b⟩
    · obtain ⟨hxa, hxT⟩ := Finset.mem_erase.mp hxerase
      have hxb : x ≠ b := by
        intro hxb
        subst x
        exact hb hxT
      apply Finset.mem_map.mpr
      refine ⟨x, hxT, ?_⟩
      exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- If a cube supports a word, an edge carrying a prescribed label pair is
uniquely determined by the positions of that pair in the word. -/
lemma edge_eq_of_cubeVec_ne_zero_of_pair {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w σ : Equiv.Perm (Fin m))
    (hσ : cubeVec (F := F) l w σ ≠ 0) {f e : Edge m} (hf : f ∈ l)
    {a b : Fin m} (hpair : edgeLabelPair w f = {a, b}) (hab : a ≠ b)
    (hse : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a)) :
    f = e := by
  have hinv : ({σ.symm a, σ.symm b} : Finset (Fin m)) = {e.pos, e.succ} := by
    rcases hse with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hsa : σ.symm a = e.pos := by rw [← ha, Equiv.symm_apply_apply]
      have hsb : σ.symm b = e.succ := by rw [← hb, Equiv.symm_apply_apply]
      rw [hsa, hsb]
    · have hsa : σ.symm a = e.succ := by rw [← ha, Equiv.symm_apply_apply]
      have hsb : σ.symm b = e.pos := by rw [← hb, Equiv.symm_apply_apply]
      rw [hsa, hsb, Finset.pair_comm]
  have hsub : ({σ.symm a, σ.symm b} : Finset (Fin m)) ⊆ {f.pos, f.succ} := by
    obtain ⟨hwa, hwb⟩ | ⟨hwb, hwa⟩ := base_orientation_of_edgeLabelPair_eq hpair hab
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using
          support_pos_of_paired hl w σ hσ hf (r := a) (Or.inl hwa.symm)
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using
          support_pos_of_paired hl w σ hσ hf (r := b) (Or.inr hwb.symm)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using
          support_pos_of_paired hl w σ hσ hf (r := a) (Or.inr hwa.symm)
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using
          support_pos_of_paired hl w σ hσ hf (r := b) (Or.inl hwb.symm)
  have hleft : ({σ.symm a, σ.symm b} : Finset (Fin m)).card = 2 := by
    apply Finset.card_pair
    intro heq
    have hab' := congrArg σ heq
    exact hab (by simpa only [Equiv.apply_symm_apply] using hab')
  have hposeq : ({σ.symm a, σ.symm b} : Finset (Fin m)) = {f.pos, f.succ} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_pair (Edge.pos_ne_succ f), hleft]
  have hef : ({e.pos, e.succ} : Finset (Fin m)) = {f.pos, f.succ} :=
    hinv.symm.trans hposeq
  apply edge_eq_of_val_pair_eq
  have himg := congrArg (fun s : Finset (Fin m) => s.image Fin.val) hef
  simpa only [Finset.image_insert, Finset.image_singleton] using himg.symm


/-- A nonzero coefficient of a common-matching expansion places every pair of
that matching at an adjacent edge. -/
lemma exists_edge_pair_of_evalList_apply_ne_zero {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b) {τ : Equiv.Perm (Fin m)}
    (hτ : evalList Cs τ ≠ 0) :
    ∃ e : Edge m, (τ e.pos = a ∧ τ e.succ = b) ∨ (τ e.pos = b ∧ τ e.succ = a) := by
  obtain ⟨C, hCmem, hC⟩ :=
    Zpd.PaperM2.DepthFourMultiCube.exists_cubeTerm_apply_ne_zero_of_evalList_apply_ne_zero
      Cs τ hτ
  have hcube : cubeVec (F := F) C.edges C.base τ ≠ 0 := by
    intro hzero
    exact hC (by rw [hzero, mul_zero])
  have hpC : ({a, b} : Finset (Fin m)) ∈ cubePairs C.edges C.base := by
    rw [hmatch C hCmem]
    exact hp
  obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hpC
  have hor := cubeVec_support_pairOrientation C.edges C.disjoint C.base τ hcube e he
  exact ⟨e, pairOrientation_of_edgeLabelPair_eq hor hpair.symm hab⟩

/-- Right multiplication by an edge carrying a matching pair negates one
signed cube, or leaves it zero on both words. -/
lemma eval_mul_edgePerm_eq_neg_of_common_matching {m t : ℕ}
    (C : CubeTerm F m t) {P : Finset (Finset (Fin m))}
    (hmatch : cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {σ : Equiv.Perm (Fin m)} {e : Edge m}
    (hse : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a)) :
    eval C (σ * edgePerm e) = -eval C σ := by
  have hpC : ({a, b} : Finset (Fin m)) ∈ cubePairs C.edges C.base := by
    rw [hmatch]
    exact hp
  obtain ⟨f, hf, hpair⟩ := mem_cubePairs.mp hpC
  by_cases hef : e = f
  · subst f
    simp only [eval, Pi.smul_apply, smul_eq_mul]
    rw [cubeVec_mul_edge_eq_neg C.edges C.disjoint C.base σ e hf]
    ring
  · have hseflip : ((σ * edgePerm e) e.pos = a ∧ (σ * edgePerm e) e.succ = b) ∨
        ((σ * edgePerm e) e.pos = b ∧ (σ * edgePerm e) e.succ = a) := by
      rcases hse with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · right
        simp only [Equiv.Perm.mul_apply, edgePerm_apply_pos, edgePerm_apply_succ]
        exact ⟨hb, ha⟩
      · left
        simp only [Equiv.Perm.mul_apply, edgePerm_apply_pos, edgePerm_apply_succ]
        exact ⟨ha, hb⟩
    have hzero (η : Equiv.Perm (Fin m))
        (hη : (η e.pos = a ∧ η e.succ = b) ∨ (η e.pos = b ∧ η e.succ = a)) :
        cubeVec (F := F) C.edges C.base η = 0 := by
      by_contra hne
      have hfe := edge_eq_of_cubeVec_ne_zero_of_pair C.disjoint C.base η hne hf hpair.symm hab hη
      exact hef hfe.symm
    simp only [eval, Pi.smul_apply, smul_eq_mul, hzero σ hse,
      hzero (σ * edgePerm e) hseflip, mul_zero, neg_zero]

/-- Every common-matching finite expansion is antisymmetric under flipping a
matching pair at an adjacent edge. -/
lemma evalList_mul_edgePerm_eq_neg_of_common_matching {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {σ : Equiv.Perm (Fin m)} {e : Edge m}
    (hse : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a)) :
    evalList Cs (σ * edgePerm e) = -evalList Cs σ := by
  induction Cs with
  | nil => simp only [evalList_nil, Pi.zero_apply, neg_zero]
  | cons C Cs ih =>
      have hC := eval_mul_edgePerm_eq_neg_of_common_matching C
        (hmatch C List.mem_cons_self) hp hab hse
      have htail := ih (fun D hD => hmatch D (List.mem_cons_of_mem C hD))
      rw [evalList_cons]
      simp only [Pi.add_apply, hC, htail]
      abel

/-- Applying the same retained-label swap twice is the identity. -/
lemma map_swap_map_same {m : ℕ} (T : Finset (Fin m)) (a b : Fin m) :
    (T.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding = T := by
  simpa only [Equiv.swap_comm] using map_swap_map_swap T a b

/-- A nonzero word in a transversal block has the distinguished matching pair
at exactly the same adjacent edge as the block representative. -/
lemma pair_at_edge_of_sameBlock_of_evalList_ne_zero {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)} {e : Edge m}
    (hblock : SameBlock T σ τ) (haT : a ∈ T) (hbT : b ∉ T)
    (hse : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a))
    (hτ : evalList Cs τ ≠ 0) :
    (τ e.pos = a ∧ τ e.succ = b) ∨ (τ e.pos = b ∧ τ e.succ = a) := by
  obtain ⟨f, hfpair⟩ := exists_edge_pair_of_evalList_apply_ne_zero Cs hmatch hp hab hτ
  have hpos : σ.symm a = τ.symm a := symm_eq_of_sameBlock_of_mem hblock haT
  rcases hse with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have hτa : τ e.pos = a := by
      have hpos' : τ.symm a = e.pos := hpos.symm.trans (by rw [← ha, Equiv.symm_apply_apply])
      rw [← hpos', Equiv.apply_symm_apply]
    have hbBefore : before T τ b = before T τ a + 1 := by
      have hnext := before_next T σ e.pos e.lt
      change before T σ (σ e.succ) = before T σ (σ e.pos) + step T (σ e.pos) at hnext
      rw [ha, hb] at hnext
      calc
        before T τ b = before T σ b := (hblock.2 b hbT).symm
        _ = before T σ a + step T a := hnext
        _ = before T σ a + 1 := by rw [show step T a = 1 from if_pos haT]
        _ = before T τ a + 1 := by rw [before_eq_of_mem hblock haT]
    rcases hfpair with ⟨hfa, hfb⟩ | ⟨hfb, hfa⟩
    · have hfe : f = e := Edge.ext (τ.injective (hfa.trans hτa.symm))
      subst f
      exact Or.inl ⟨hfa, hfb⟩
    · have hnext := before_next T τ f.pos f.lt
      change before T τ (τ f.succ) = before T τ (τ f.pos) + step T (τ f.pos) at hnext
      rw [hfb, hfa, show step T b = 0 from if_neg hbT, add_zero] at hnext
      have hcontra : False := by omega; done
      exact hcontra.elim
  · have hτa : τ e.succ = a := by
      have hpos' : τ.symm a = e.succ := hpos.symm.trans (by rw [← ha, Equiv.symm_apply_apply])
      rw [← hpos', Equiv.apply_symm_apply]
    have haBefore : before T τ a = before T τ b := by
      have hnext := before_next T σ e.pos e.lt
      change before T σ (σ e.succ) = before T σ (σ e.pos) + step T (σ e.pos) at hnext
      rw [hb, ha] at hnext
      calc
        before T τ a = before T σ a := (before_eq_of_mem hblock haT).symm
        _ = before T σ b + step T b := hnext
        _ = before T σ b := by rw [show step T b = 0 from if_neg hbT, add_zero]
        _ = before T τ b := hblock.2 b hbT
    rcases hfpair with ⟨hfa, hfb⟩ | ⟨hfb, hfa⟩
    · have hnext := before_next T τ f.pos f.lt
      change before T τ (τ f.succ) = before T τ (τ f.pos) + step T (τ f.pos) at hnext
      rw [hfa, hfb, show step T a = 1 from if_pos haT] at hnext
      have hcontra : False := by omega; done
      exact hcontra.elim
    · have hfe : f = e := by
        apply Edge.ext
        apply Fin.ext
        have hv := congrArg Fin.val (τ.injective (hfa.trans hτa.symm))
        exact Nat.add_right_cancel hv
      subst f
      exact Or.inr ⟨hfb, hfa⟩

/-- Signed block sums are transported to the transversal with the other
endpoint of the displayed pair selected. -/
lemma partSum_evalList_map_swap_mul_edgePerm {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)} {e : Edge m}
    (haT : a ∈ T) (hbT : b ∉ T)
    (hse : (σ e.pos = a ∧ σ e.succ = b) ∨ (σ e.pos = b ∧ σ e.succ = a)) :
    partSum (evalList Cs) T σ =
      -partSum (evalList Cs) (T.map (Equiv.swap a b).toEmbedding) (σ * edgePerm e) := by
  have hseflip : ((σ * edgePerm e) e.pos = a ∧ (σ * edgePerm e) e.succ = b) ∨
      ((σ * edgePerm e) e.pos = b ∧ (σ * edgePerm e) e.succ = a) := by
    rcases hse with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · right
      simp only [Equiv.Perm.mul_apply, edgePerm_apply_pos, edgePerm_apply_succ]
      exact ⟨hb, ha⟩
    · left
      simp only [Equiv.Perm.mul_apply, edgePerm_apply_pos, edgePerm_apply_succ]
      exact ⟨ha, hb⟩
  have hbMap : b ∈ T.map (Equiv.swap a b).toEmbedding := by
    rw [map_swap_eq_insert_erase haT hbT]
    exact Finset.mem_insert_self b (T.erase a)
  have haMap : a ∉ T.map (Equiv.swap a b).toEmbedding := by
    intro ha
    rw [map_swap_eq_insert_erase haT hbT] at ha
    rcases Finset.mem_insert.mp ha with hba | haerase
    · exact hab hba
    · exact (Finset.mem_erase.mp haerase).1 rfl
  unfold partSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_bij_ne_zero (fun τ _ _ => τ * edgePerm e)
  · intro τ hτ hτ0
    have hblock := (Finset.mem_filter.mp hτ).2
    have hτpair := pair_at_edge_of_sameBlock_of_evalList_ne_zero
      Cs hmatch hp hab hblock haT hbT hse hτ0
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, sameBlock_map_swap_mul_edgePerm hse hτpair hblock⟩
  · intro τ₁ _hτ₁ _hτ₁0 τ₂ _hτ₂ _hτ₂0 heq
    have htwo := congrArg (fun ρ : Equiv.Perm (Fin m) => ρ * edgePerm e) heq
    simpa only [mul_assoc, edgePerm_mul_self, mul_one] using htwo
  · intro τ hτ hτ0
    have hblock := (Finset.mem_filter.mp hτ).2
    have hτne : evalList Cs τ ≠ 0 := neg_ne_zero.mp hτ0
    have hseflipBA : ((σ * edgePerm e) e.pos = b ∧ (σ * edgePerm e) e.succ = a) ∨
        ((σ * edgePerm e) e.pos = a ∧ (σ * edgePerm e) e.succ = b) := by
      rcases hseflip with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hpBA : ({b, a} : Finset (Fin m)) ∈ P := by
      rw [Finset.pair_comm]
      exact hp
    have hτpairBA := pair_at_edge_of_sameBlock_of_evalList_ne_zero
      (a := b) (b := a) Cs hmatch hpBA hab.symm hblock hbMap haMap hseflipBA hτne
    have hτpair : (τ e.pos = a ∧ τ e.succ = b) ∨ (τ e.pos = b ∧ τ e.succ = a) := by
      rcases hτpairBA with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine ⟨τ * edgePerm e, ?_, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hs := sameBlock_map_swap_mul_edgePerm (T := T.map (Equiv.swap a b).toEmbedding)
        (a := b) (b := a) hseflipBA hτpairBA hblock
      rw [map_swap_map_swap, mul_assoc, edgePerm_mul_self, mul_one] at hs
      exact hs
    · rw [evalList_mul_edgePerm_eq_neg_of_common_matching Cs hmatch hp hab hτpair]
      exact hτ0
    · rw [mul_assoc, edgePerm_mul_self, mul_one]
  · intro τ hτ hτ0
    have hblock := (Finset.mem_filter.mp hτ).2
    have hτpair := pair_at_edge_of_sameBlock_of_evalList_ne_zero
      Cs hmatch hp hab hblock haT hbT hse hτ0
    rw [evalList_mul_edgePerm_eq_neg_of_common_matching Cs hmatch hp hab hτpair]
    exact (neg_neg (evalList Cs τ)).symm



/-- Detection moves from a transversal to the transversal obtained by swapping
one matching endpoint. -/
lemma detected_map_swap_of_common_matching {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} (haT : a ∈ T) (hbT : b ∉ T)
    (hdet : Detected (evalList Cs) T) :
    Detected (evalList Cs) (T.map (Equiv.swap a b).toEmbedding) := by
  obtain ⟨σ, hσ⟩ := hdet
  obtain ⟨τ, hστ, hτ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hσ
  have hne : partSum (evalList Cs) T τ ≠ 0 := by
    rwa [← partSum_congr (evalList Cs) hστ]
  obtain ⟨e, hτpair⟩ := exists_edge_pair_of_evalList_apply_ne_zero Cs hmatch hp hab hτ
  refine ⟨τ * edgePerm e, ?_⟩
  rw [partSum_evalList_map_swap_mul_edgePerm Cs hmatch hp hab haT hbT hτpair] at hne
  exact neg_ne_zero.mp hne

/-- The exchanged transversal has exactly the same detected status. -/
lemma detected_map_swap_iff_of_common_matching {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} (haT : a ∈ T) (hbT : b ∉ T) :
    Detected (evalList Cs) T ↔
      Detected (evalList Cs) (T.map (Equiv.swap a b).toEmbedding) := by
  constructor
  · exact detected_map_swap_of_common_matching Cs hmatch hp hab haT hbT
  · intro hdet
    have hbMap : b ∈ T.map (Equiv.swap a b).toEmbedding := by
      rw [map_swap_eq_insert_erase haT hbT]
      exact Finset.mem_insert_self b (T.erase a)
    have haMap : a ∉ T.map (Equiv.swap a b).toEmbedding := by
      intro ha
      rw [map_swap_eq_insert_erase haT hbT] at ha
      rcases Finset.mem_insert.mp ha with hba | haerase
      · exact hab hba
      · exact (Finset.mem_erase.mp haerase).1 rfl
    have hpBA : ({b, a} : Finset (Fin m)) ∈ P := by
      rw [Finset.pair_comm]
      exact hp
    have h := detected_map_swap_of_common_matching (a := b) (b := a)
      Cs hmatch hpBA hab.symm hbMap haMap hdet
    rw [map_swap_map_swap] at h
    exact h

/-- Targeted exchange between minimum covers always inserts the mate of the
removed label. -/
lemma exists_mate_exchange_of_minimalCover {m : ℕ} {P : Finset (Finset (Fin m))}
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) {a : Fin m}
    (haT : a ∈ T) (haV : a ∉ V) :
    ∃ b, b ∈ V ∧ b ∉ T ∧ {a, b} ∈ P ∧ PairCover P (insert b (T.erase a)) := by
  obtain ⟨b, hbV, hbT, hcover⟩ :=
    pairCover_targetedExchange hP hTcard hVcard hT hV haT haV
  have hdel : ¬ PairCover P (T.erase a) := by
    intro hdel
    obtain ⟨S, hSsub, hScard, _hScover⟩ := exists_pairCover_subset_card hP hdel
    have hST : S ⊆ T := hSsub.trans (Finset.erase_subset a T)
    have hcard : T.card ≤ S.card := by rw [hTcard, hScard]
    have heq : S = T := Finset.eq_of_subset_of_card_le hST hcard
    have haS : a ∈ S := by rw [heq]; exact haT
    exact (Finset.mem_erase.mp (hSsub haS)).1 rfl
  unfold PairCover at hdel
  push Not at hdel
  obtain ⟨p, hpP, hpEmpty⟩ := hdel
  have haP : a ∈ p := by
    obtain ⟨c, hc⟩ := hT p hpP
    have hcP := (Finset.mem_inter.mp hc).1
    have hcT := (Finset.mem_inter.mp hc).2
    by_cases hca : c = a
    · subst c
      exact hcP
    · have hcErase : c ∈ T.erase a := Finset.mem_erase.mpr ⟨hca, hcT⟩
      have hcEmpty : c ∈ p ∩ T.erase a := Finset.mem_inter.mpr ⟨hcP, hcErase⟩
      rw [hpEmpty] at hcEmpty
      exact (Finset.notMem_empty c hcEmpty).elim
  obtain ⟨z, hz⟩ := hcover p hpP
  have hzP := (Finset.mem_inter.mp hz).1
  have hzIns := (Finset.mem_inter.mp hz).2
  have hzNotErase : z ∉ T.erase a := by
    intro hzE
    have hzEmpty : z ∈ p ∩ T.erase a := Finset.mem_inter.mpr ⟨hzP, hzE⟩
    rw [hpEmpty] at hzEmpty
    exact Finset.notMem_empty z hzEmpty
  have hzb : z = b := by
    rcases Finset.mem_insert.mp hzIns with hzb | hzE
    · exact hzb
    · exact (hzNotErase hzE).elim
  have hbP : b ∈ p := by rw [← hzb]; exact hzP
  have hab : a ≠ b := by
    intro hab
    exact hbT (hab ▸ haT)
  have hpSub : ({a, b} : Finset (Fin m)) ⊆ p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haP
    · exact hbP
  have hpCard : p.card ≤ ({a, b} : Finset (Fin m)).card := by
    rw [hP.1 p hpP, Finset.card_pair hab]
  have hpEq : ({a, b} : Finset (Fin m)) = p :=
    Finset.eq_of_subset_of_card_le hpSub hpCard
  refine ⟨b, hbV, hbT, ?_, hcover⟩
  rw [hpEq]
  exact hpP

/-- **Uniform minimum-transversal detection.**  Any two minimum transversals
of the common matching have the same detected status, for every field and for
an arbitrary finite list of signed cubes. -/
theorem detected_evalList_iff_of_common_matching_of_minimalCover {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P) (hP : PairMatching P)
    {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V) :
    Detected (evalList Cs) T ↔ Detected (evalList Cs) V := by
  suffices Main : ∀ n : ℕ, ∀ A B : Finset (Fin m), (A \ B).card = n →
      A.card = P.card → B.card = P.card → PairCover P A → PairCover P B →
      (Detected (evalList Cs) A ↔ Detected (evalList Cs) B) by
    exact Main (T \ V).card T V rfl hTcard hVcard hT hV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A B hdist hAcard hBcard hA hB
      by_cases hEq : A = B
      · subst B
        exact Iff.rfl
      have hnotSub : ¬ A ⊆ B := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hAcard, hBcard])
      obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨b, hbB, hbA, hp, hAcover⟩ :=
        exists_mate_exchange_of_minimalCover hP hAcard hBcard hA hB haA haB
      let A' := insert b (A.erase a)
      have hab : a ≠ b := by
        intro hab
        subst b
        exact hbA haA
      have hswap : Detected (evalList Cs) A ↔ Detected (evalList Cs) A' := by
        have h := detected_map_swap_iff_of_common_matching Cs hmatch hp hab haA hbA
        rw [map_swap_eq_insert_erase haA hbA] at h
        exact h
      have hstepCard : CardStep P.card (P.card + 1) A A' :=
        cardStep_erase_insert haA hbA hAcard (Nat.le_refl (P.card + 1))
      have hA'card : A'.card = P.card := hstepCard.2.1
      have hcloseSub : A' \ B ⊆ A \ B := by
        intro x hx
        have hxA' := (Finset.mem_sdiff.mp hx).1
        have hxNotB := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxA' with rfl | hxErase
        · exact (hxNotB hbB).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotB⟩
      have haA' : a ∉ A' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbA
          rw [← hba]
          exact haA
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ A \ B := Finset.mem_sdiff.mpr ⟨haA, haB⟩
      have haNotDiff : a ∉ A' \ B := fun h => haA' (Finset.mem_sdiff.mp h).1
      have hstrict : A' \ B ⊂ A \ B :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (A' \ B).card < (A \ B).card :=
        Finset.card_lt_card hstrict
      have hrec : Detected (evalList Cs) A' ↔ Detected (evalList Cs) B := by
        apply ih (A' \ B).card ?_ A' B rfl hA'card hBcard hAcover hB
        rw [← hdist]
        exact hcloser
      exact hswap.trans hrec

/-- One detected minimum transversal makes every minimum transversal of the
same matching detected. -/
theorem detected_evalList_of_detected_of_common_matching_of_minimalCover {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hmatch : ∀ C ∈ Cs, cubePairs C.edges C.base = P) (hP : PairMatching P)
    {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hdet : Detected (evalList Cs) T) :
    Detected (evalList Cs) V :=
  (detected_evalList_iff_of_common_matching_of_minimalCover
    Cs hmatch hP hTcard hVcard hT hV).mp hdet


end Zpd.PaperM2.MinimumTransversal
