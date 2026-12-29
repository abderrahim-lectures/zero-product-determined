import Research.Zpd.PaperNullstellensatzM2CommonMatchingTripleFree

/-!
# Three-cube connectivity from private positions

For three signed cubes with one common label matching, either some cube has a
private retained-label position, or all three unsigned cubes agree up to sign.
The first alternative gives survival by the canonical repeated-matching hub;
the second makes the whole sum a scalar cube.  Paired position images are
adjacent dominoes and unpaired images are singletons, so the geometric
alternative is independent of the coefficient field.

As a consequence, every higher-detected sum of three signed depth-three cubes
is middle-connected.  This closes the three-cube common-matching case left by
P134; it does not assert connectivity for expansions of length four or more.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubePrivate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.ThreeCubeCombination

lemma card_edgeValPair {m : ℕ} (e : Edge m) :
    ({e.pos.val, e.succ.val} : Finset ℕ).card = 2 := by
  apply Finset.card_pair
  intro h
  exact Edge.pos_ne_succ e (Fin.ext h)

lemma disjoint_edgeValPair_of_edgeDisjoint {m : ℕ} {e f : Edge m}
    (h : EdgeDisjoint e f) :
    Disjoint ({e.pos.val, e.succ.val} : Finset ℕ) {f.pos.val, f.succ.val} := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · rcases hy with heq | heq
    · exact edgeDisjoint_pos_ne h (Fin.ext heq)
    · exact edgeDisjoint_pos_ne_succ h (Fin.ext heq)
  · rcases hy with heq | heq
    · exact edgeDisjoint_succ_ne_pos h (Fin.ext heq)
    · exact edgeDisjoint_succ_ne_succ h (Fin.ext heq)

lemma edge_eq_of_valPair_subset {m : ℕ} {e f : Edge m}
    (hsub : ({e.pos.val, e.succ.val} : Finset ℕ) ⊆ {f.pos.val, f.succ.val}) :
    e = f := by
  apply edge_eq_of_val_pair_eq
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_edgeValPair, card_edgeValPair]

lemma not_edgeDisjoint_of_mutual_cover {m : ℕ} {e f g : Edge m}
    (he : ∀ d ∈ ({e.pos.val, e.succ.val} : Finset ℕ),
      d ∈ ({f.pos.val, f.succ.val} : Finset ℕ) ∨
      d ∈ ({g.pos.val, g.succ.val} : Finset ℕ))
    (hf : ∀ d ∈ ({f.pos.val, f.succ.val} : Finset ℕ),
      d ∈ ({e.pos.val, e.succ.val} : Finset ℕ) ∨
      d ∈ ({g.pos.val, g.succ.val} : Finset ℕ)) :
    ¬ EdgeDisjoint e f := by
  intro hdis
  have hsubE : ({e.pos.val, e.succ.val} : Finset ℕ) ⊆
      {g.pos.val, g.succ.val} := by
    intro d hd
    rcases he d hd with hdf | hdg
    · exact (Finset.disjoint_left.mp (disjoint_edgeValPair_of_edgeDisjoint hdis)
        hd hdf).elim
    · exact hdg
  have hsubF : ({f.pos.val, f.succ.val} : Finset ℕ) ⊆
      {g.pos.val, g.succ.val} := by
    intro d hd
    rcases hf d hd with hde | hdg
    · exact (Finset.disjoint_left.mp (disjoint_edgeValPair_of_edgeDisjoint hdis)
        hde hd).elim
    · exact hdg
  have heg : e = g := edge_eq_of_valPair_subset hsubE
  have hfg : f = g := edge_eq_of_valPair_subset hsubF
  exact edgeDisjoint_ne hdis (heg.trans hfg.symm)

lemma pos_succ_of_not_edgeDisjoint_of_le_of_ne {m : ℕ} {a b : Edge m}
    (hle : a.pos.val ≤ b.pos.val) (hdis : ¬ EdgeDisjoint a b) (hne : a ≠ b) :
    b.pos.val = a.pos.val + 1 := by
  have hub : b.pos.val ≤ a.pos.val + 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    exact hdis (Or.inl hgt)
  have hposne : a.pos.val ≠ b.pos.val := by
    intro h
    exact hne (Edge.ext (Fin.ext h))
  have hlt : a.pos.val < b.pos.val := Nat.lt_of_le_of_ne hle hposne
  have hsucc : a.pos.val + 1 ≤ b.pos.val := Nat.succ_le_of_lt hlt
  exact Nat.le_antisymm hub hsucc

lemma false_of_minimal_of_pairwise_ne {m : ℕ} {a b c : Edge m}
    (habpos : a.pos.val ≤ b.pos.val) (hacpos : a.pos.val ≤ c.pos.val)
    (habdis : ¬ EdgeDisjoint a b) (hacdis : ¬ EdgeDisjoint a c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hb := pos_succ_of_not_edgeDisjoint_of_le_of_ne habpos habdis hab
  have hc := pos_succ_of_not_edgeDisjoint_of_le_of_ne hacpos hacdis hac
  have hbcpos : b.pos.val = c.pos.val := hb.trans hc.symm
  exact hbc (Edge.ext (Fin.ext hbcpos))

lemma edge_eq_of_three_cover {m : ℕ} (e f g : Edge m)
    (he : ∀ d ∈ ({e.pos.val, e.succ.val} : Finset ℕ),
      d ∈ ({f.pos.val, f.succ.val} : Finset ℕ) ∨
      d ∈ ({g.pos.val, g.succ.val} : Finset ℕ))
    (hf : ∀ d ∈ ({f.pos.val, f.succ.val} : Finset ℕ),
      d ∈ ({e.pos.val, e.succ.val} : Finset ℕ) ∨
      d ∈ ({g.pos.val, g.succ.val} : Finset ℕ))
    (hg : ∀ d ∈ ({g.pos.val, g.succ.val} : Finset ℕ),
      d ∈ ({e.pos.val, e.succ.val} : Finset ℕ) ∨
      d ∈ ({f.pos.val, f.succ.val} : Finset ℕ)) :
    e = f ∧ f = g := by
  by_cases hef : e = f
  · subst f
    have hsub : ({g.pos.val, g.succ.val} : Finset ℕ) ⊆
        {e.pos.val, e.succ.val} := by
      intro d hd
      rcases hg d hd with hde | hdf
      · exact hde
      · exact hdf
    have hge : g = e := edge_eq_of_valPair_subset hsub
    subst g
    exact ⟨rfl, rfl⟩
  by_cases heg : e = g
  · subst g
    have hsub : ({f.pos.val, f.succ.val} : Finset ℕ) ⊆
        {e.pos.val, e.succ.val} := by
      intro d hd
      rcases hf d hd with hde | hdg
      · exact hde
      · exact hdg
    have hfe : f = e := edge_eq_of_valPair_subset hsub
    subst f
    exact ⟨rfl, rfl⟩
  by_cases hfg : f = g
  · subst g
    have hsub : ({e.pos.val, e.succ.val} : Finset ℕ) ⊆
        {f.pos.val, f.succ.val} := by
      intro d hd
      rcases he d hd with hdf | hdg
      · exact hdf
      · exact hdg
    have hef' : e = f := edge_eq_of_valPair_subset hsub
    exact (hef hef').elim
  have hdisEF : ¬ EdgeDisjoint e f := not_edgeDisjoint_of_mutual_cover he hf
  have hdisEG : ¬ EdgeDisjoint e g := by
    apply not_edgeDisjoint_of_mutual_cover (g := f)
    · intro d hd
      rcases he d hd with hdf | hdg
      · exact Or.inr hdf
      · exact Or.inl hdg
    · intro d hd
      exact hg d hd
  have hdisFG : ¬ EdgeDisjoint f g := by
    apply not_edgeDisjoint_of_mutual_cover (g := e)
    · intro d hd
      rcases hf d hd with hde | hdg
      · exact Or.inr hde
      · exact Or.inl hdg
    · intro d hd
      rcases hg d hd with hde | hdf
      · exact Or.inr hde
      · exact Or.inl hdf
  have hdisFE : ¬ EdgeDisjoint f e := fun h => hdisEF (edgeDisjoint_symm h)
  have hdisGE : ¬ EdgeDisjoint g e := fun h => hdisEG (edgeDisjoint_symm h)
  have hdisGF : ¬ EdgeDisjoint g f := fun h => hdisFG (edgeDisjoint_symm h)
  rcases le_total e.pos.val f.pos.val with hefpos | hfepos
  · rcases le_total e.pos.val g.pos.val with hegpos | hgepos
    · exact (false_of_minimal_of_pairwise_ne hefpos hegpos hdisEF hdisEG
        hef heg hfg).elim
    · have hgfpos : g.pos.val ≤ f.pos.val := hgepos.trans hefpos
      exact (false_of_minimal_of_pairwise_ne hgepos hgfpos hdisGE hdisGF
        (Ne.symm heg) (Ne.symm hfg) hef).elim
  · rcases le_total f.pos.val g.pos.val with hfgpos | hgfpos
    · exact (false_of_minimal_of_pairwise_ne hfepos hfgpos hdisFE hdisFG
        (Ne.symm hef) hfg heg).elim
    · have hgepos : g.pos.val ≤ e.pos.val := hgfpos.trans hfepos
      exact (false_of_minimal_of_pairwise_ne hgepos hgfpos hdisGE hdisGF
        (Ne.symm heg) (Ne.symm hfg) hef).elim

lemma paired_right_of_cubePairs_eq {m : ℕ} {l₁ l₂ : List (Edge m)}
    {w₁ w₂ : Equiv.Perm (Fin m)} {r : Fin m}
    (hP : cubePairs l₁ w₁ = cubePairs l₂ w₂) (hp : PairedAt l₁ w₁ r) :
    PairedAt l₂ w₂ r := by
  obtain ⟨e, he, hr⟩ := hp
  have hmem : edgeLabelPair w₁ e ∈ cubePairs l₂ w₂ := by
    rw [← hP]
    exact mem_cubePairs.mpr ⟨e, he, rfl⟩
  obtain ⟨f, hf, hpf⟩ := mem_cubePairs.mp hmem
  refine ⟨f, hf, ?_⟩
  have hrmem : r ∈ edgeLabelPair w₂ f := by
    rw [← hpf, edgeLabelPair_eq_pair]
    rcases hr with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [edgeLabelPair_eq_pair] at hrmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem

lemma edge_mem_and_pair_eq_of_posImage_eq {m : ℕ} {F : Type*} [Field F]
    {l₁ l₂ : List (Edge m)} {w₁ w₂ : Equiv.Perm (Fin m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (hP : cubePairs l₁ w₁ = cubePairs l₂ w₂)
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r)
    {e : Edge m} (he : e ∈ l₁) :
    e ∈ l₂ ∧ edgeLabelPair w₁ e = edgeLabelPair w₂ e := by
  let r : Fin m := w₁ e.pos
  have hmem : edgeLabelPair w₁ e ∈ cubePairs l₂ w₂ := by
    rw [← hP]
    exact mem_cubePairs.mpr ⟨e, he, rfl⟩
  obtain ⟨f, hf, hpf⟩ := mem_cubePairs.mp hmem
  have hr₂ : r = w₂ f.pos ∨ r = w₂ f.succ := by
    have hrmem : r ∈ edgeLabelPair w₂ f := by
      rw [← hpf, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self _ _
    rw [edgeLabelPair_eq_pair] at hrmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
  have himg₁ := posImage_eq_of_paired (F := F) hl₁ w₁ he (Or.inl rfl)
  have himg₂ := posImage_eq_of_paired (F := F) hl₂ w₂ hf hr₂
  have hvals : ({e.pos.val, e.succ.val} : Finset ℕ) =
      {f.pos.val, f.succ.val} := by
    rw [← himg₁, himg r, himg₂]
  have hef : e = f := edge_eq_of_val_pair_eq hvals
  subst f
  exact ⟨hf, hpf⟩

lemma base_eq_outside_of_posImage_eq {m : ℕ} {F : Type*} [Field F]
    {l₁ l₂ : List (Edge m)} {w₁ w₂ : Equiv.Perm (Fin m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (hP : cubePairs l₁ w₁ = cubePairs l₂ w₂)
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r)
    (i : Fin m) (hi : ∀ e ∈ l₁, i ≠ e.pos ∧ i ≠ e.succ) : w₁ i = w₂ i := by
  let r : Fin m := w₁ i
  have hfree₁ : ∀ e ∈ l₁, r ≠ w₁ e.pos ∧ r ≠ w₁ e.succ := by
    intro e he
    constructor
    · intro h
      apply (hi e he).1
      apply w₁.injective
      exact h
    · intro h
      apply (hi e he).2
      apply w₁.injective
      exact h
  have hfree₂ : ∀ e ∈ l₂, r ≠ w₂ e.pos ∧ r ≠ w₂ e.succ :=
    free_right_of_cubePairs_eq hP hfree₁
  have himg₁ := posImage_eq_of_unpaired (F := F) hl₁ w₁ hfree₁
  have himg₂ := posImage_eq_of_unpaired (F := F) hl₂ w₂ hfree₂
  have hvals : ({(w₁.symm r).val} : Finset ℕ) = {(w₂.symm r).val} := by
    rw [← himg₁, himg r, himg₂]
  have hpos : w₁.symm r = w₂.symm r := Fin.ext (Finset.singleton_inj.mp hvals)
  have hpos₁ : w₁.symm r = i := Equiv.symm_apply_apply w₁ i
  have hpos₂ : w₂.symm r = i := by rw [← hpos, hpos₁]
  calc
    w₁ i = r := by rw [← hpos₁, Equiv.apply_symm_apply]
    _ = w₂ (w₂.symm r) := (Equiv.apply_symm_apply w₂ r).symm
    _ = w₂ i := by rw [hpos₂]

lemma cubeVec_eq_smul_of_posImage_eq {m : ℕ} {F : Type*} [Field F]
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (hP : cubePairs l₁ w₁ = cubePairs l₂ w₂)
    (himg : ∀ r, posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r) :
    ∃ s : F, s ≠ 0 ∧ cubeVec (F := F) l₂ w₂ = s • cubeVec (F := F) l₁ w₁ := by
  have hleft : ∀ e ∈ l₁, e ∈ l₂ ∧ edgeLabelPair w₁ e = edgeLabelPair w₂ e := by
    intro e he
    exact edge_mem_and_pair_eq_of_posImage_eq hl₁ hl₂ hP himg he
  have hright : ∀ e ∈ l₂, e ∈ l₁ := by
    intro e he
    exact (edge_mem_and_pair_eq_of_posImage_eq hl₂ hl₁ hP.symm
      (fun r => (himg r).symm) he).1
  have hEset : l₁.toFinset = l₂.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    exact ⟨fun he => (hleft e he).1, fun he => hright e he⟩
  have hfree : ∀ i : Fin m, (∀ e ∈ l₁, i ≠ e.pos ∧ i ≠ e.succ) → w₁ i = w₂ i := by
    intro i hi
    exact base_eq_outside_of_posImage_eq hl₁ hl₂ hP himg i hi
  have hfree₂ : ∀ i : Fin m, (∀ e ∈ l₂, i ≠ e.pos ∧ i ≠ e.succ) → w₁ i = w₂ i := by
    intro i hi
    apply hfree i
    intro e he₁
    exact hi e (hleft e he₁).1
  have hpair₂ : ∀ e ∈ l₂,
      ({w₁ e.pos, w₁ e.succ} : Finset (Fin m)) = {w₂ e.pos, w₂ e.succ} := by
    intro e he₂
    have he₁ : e ∈ l₁ := hright e he₂
    have hpair := (hleft e he₁).2
    rw [edgeLabelPair_eq_pair, edgeLabelPair_eq_pair] at hpair
    exact hpair
  have hrec := flipWord_reconstruct hl₂ w₁ w₂ hfree₂ hpair₂
  let S : List (Edge m) := l₂.filter (fun e => decide (w₂ e.pos ≠ w₁ e.pos))
  have hSsub : ∀ e ∈ S, e ∈ l₂ := by
    intro e he
    exact (List.mem_filter.mp he).1
  obtain ⟨s, hs, hcube₂⟩ := flipWord_cubeVec_eq_smul (F := F) hl₂ w₁ S hSsub
  have hs₀ : s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hcube₂' : cubeVec (F := F) l₂ w₂ = s • cubeVec (F := F) l₂ w₁ := by
    rw [← hrec]
    exact hcube₂
  have hperm : List.Perm l₁ l₂ :=
    List.perm_of_nodup_nodup_toFinset_eq
      (nodup_of_disjointEdges hl₁) (nodup_of_disjointEdges hl₂) hEset
  have hcube₁₂ : cubeVec (F := F) l₂ w₁ = cubeVec (F := F) l₁ w₁ :=
    (cubeVec_eq_of_perm hperm hl₁ hl₂ w₁).symm
  refine ⟨s, hs₀, ?_⟩
  rw [hcube₂', hcube₁₂]


lemma posImage_eq_and_eq_of_three_cover {m : ℕ} {F : Type*} [Field F]
    {l₁ l₂ l₃ : List (Edge m)} {w₁ w₂ w₃ : Equiv.Perm (Fin m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂) (hl₃ : DisjointEdges l₃)
    (hP₁₂ : cubePairs l₁ w₁ = cubePairs l₂ w₂)
    (hP₁₃ : cubePairs l₁ w₁ = cubePairs l₃ w₃)
    (hcover₁ : ∀ r d, d ∈ posImage (F := F) l₁ w₁ r →
      d ∈ posImage (F := F) l₂ w₂ r ∨ d ∈ posImage (F := F) l₃ w₃ r)
    (hcover₂ : ∀ r d, d ∈ posImage (F := F) l₂ w₂ r →
      d ∈ posImage (F := F) l₁ w₁ r ∨ d ∈ posImage (F := F) l₃ w₃ r)
    (hcover₃ : ∀ r d, d ∈ posImage (F := F) l₃ w₃ r →
      d ∈ posImage (F := F) l₁ w₁ r ∨ d ∈ posImage (F := F) l₂ w₂ r)
    (r : Fin m) :
    posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r ∧
      posImage (F := F) l₂ w₂ r = posImage (F := F) l₃ w₃ r := by
  by_cases hp : PairedAt l₁ w₁ r
  · obtain ⟨e, he, hr⟩ := hp
    obtain ⟨f, hf, hr₂⟩ := paired_right_of_cubePairs_eq hP₁₂ ⟨e, he, hr⟩
    obtain ⟨g, hg, hr₃⟩ := paired_right_of_cubePairs_eq hP₁₃ ⟨e, he, hr⟩
    have himg₁ := posImage_eq_of_paired (F := F) hl₁ w₁ he hr
    have himg₂ := posImage_eq_of_paired (F := F) hl₂ w₂ hf hr₂
    have himg₃ := posImage_eq_of_paired (F := F) hl₃ w₃ hg hr₃
    have hedge : e = f ∧ f = g := by
      apply edge_eq_of_three_cover e f g
      · intro d hd
        have hd₁ : d ∈ posImage (F := F) l₁ w₁ r := by
          rw [himg₁]
          exact hd
        have hout := hcover₁ r d hd₁
        rwa [himg₂, himg₃] at hout
      · intro d hd
        have hd₂ : d ∈ posImage (F := F) l₂ w₂ r := by
          rw [himg₂]
          exact hd
        have hout := hcover₂ r d hd₂
        rwa [himg₁, himg₃] at hout
      · intro d hd
        have hd₃ : d ∈ posImage (F := F) l₃ w₃ r := by
          rw [himg₃]
          exact hd
        have hout := hcover₃ r d hd₃
        rwa [himg₁, himg₂] at hout
    obtain ⟨hef, hfg⟩ := hedge
    constructor
    · rw [himg₁, himg₂, hef]
    · rw [himg₂, himg₃, hfg]
  · have hfree₁ : ∀ e ∈ l₁, r ≠ w₁ e.pos ∧ r ≠ w₁ e.succ := by
      intro e he
      constructor
      · intro h
        exact hp ⟨e, he, Or.inl h⟩
      · intro h
        exact hp ⟨e, he, Or.inr h⟩
    have hfree₂ := free_right_of_cubePairs_eq hP₁₂ hfree₁
    have hfree₃ := free_right_of_cubePairs_eq hP₁₃ hfree₁
    have himg₁ := posImage_eq_of_unpaired (F := F) hl₁ w₁ hfree₁
    have himg₂ := posImage_eq_of_unpaired (F := F) hl₂ w₂ hfree₂
    have himg₃ := posImage_eq_of_unpaired (F := F) hl₃ w₃ hfree₃
    let a := (w₁.symm r).val
    let b := (w₂.symm r).val
    let c := (w₃.symm r).val
    have hab_ac : a = b ∨ a = c := by
      have hd : a ∈ posImage (F := F) l₁ w₁ r := by
        rw [himg₁]
        exact Finset.mem_singleton_self a
      have hout := hcover₁ r a hd
      rw [himg₂, himg₃] at hout
      simpa only [Finset.mem_singleton] using hout
    have hba_bc : b = a ∨ b = c := by
      have hd : b ∈ posImage (F := F) l₂ w₂ r := by
        rw [himg₂]
        exact Finset.mem_singleton_self b
      have hout := hcover₂ r b hd
      rw [himg₁, himg₃] at hout
      simpa only [Finset.mem_singleton] using hout
    have hca_cb : c = a ∨ c = b := by
      have hd : c ∈ posImage (F := F) l₃ w₃ r := by
        rw [himg₃]
        exact Finset.mem_singleton_self c
      have hout := hcover₃ r c hd
      rw [himg₁, himg₂] at hout
      simpa only [Finset.mem_singleton] using hout
    have hab : a = b := by
      rcases hab_ac with h | h
      · exact h
      · rcases hba_bc with h' | h'
        · exact h'.symm
        · exact h.trans h'.symm
    have hbc : b = c := by
      rcases hba_bc with h | h
      · rcases hca_cb with h' | h'
        · exact h.trans h'.symm
        · exact h'.symm
      · exact h
    constructor
    · rw [himg₁, himg₂]
      exact congrArg (fun x : ℕ => ({x} : Finset ℕ)) hab
    · rw [himg₂, himg₃]
      exact congrArg (fun x : ℕ => ({x} : Finset ℕ)) hbc


lemma threeCube_eq_smul_of_no_private {m t : ℕ} {F : Type*} [Field F]
    (C D E : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hcoverC : ∀ r d, d ∈ posImage (F := F) C.edges C.base r →
      d ∈ posImage (F := F) D.edges D.base r ∨
        d ∈ posImage (F := F) E.edges E.base r)
    (hcoverD : ∀ r d, d ∈ posImage (F := F) D.edges D.base r →
      d ∈ posImage (F := F) C.edges C.base r ∨
        d ∈ posImage (F := F) E.edges E.base r)
    (hcoverE : ∀ r d, d ∈ posImage (F := F) E.edges E.base r →
      d ∈ posImage (F := F) C.edges C.base r ∨
        d ∈ posImage (F := F) D.edges D.base r) :
    ∃ k : F, eval C + eval D + eval E = k • cubeVec (F := F) C.edges C.base := by
  have himg := posImage_eq_and_eq_of_three_cover C.disjoint D.disjoint E.disjoint
    hCD hCE hcoverC hcoverD hcoverE
  obtain ⟨s, _hs, hD⟩ := cubeVec_eq_smul_of_posImage_eq C.disjoint D.disjoint
    C.base D.base hCD (fun r => (himg r).1)
  obtain ⟨t, _ht, hE⟩ := cubeVec_eq_smul_of_posImage_eq C.disjoint E.disjoint
    C.base E.base hCE (fun r => (himg r).1.trans (himg r).2)
  let k : F := C.coeff + D.coeff * s + E.coeff * t
  refine ⟨k, ?_⟩
  unfold eval
  rw [hD, hE, smul_smul, smul_smul]
  change C.coeff • cubeVec (F := F) C.edges C.base +
      (D.coeff * s) • cubeVec (F := F) C.edges C.base +
      (E.coeff * t) • cubeVec (F := F) C.edges C.base = k • _
  dsimp only [k]
  rw [add_smul, add_smul]

lemma middleConnected_threeCube_of_private_first {q t : ℕ} {F : Type*} [Field F]
    (C D E : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    {r : Fin (2 * q)} {d : ℕ}
    (hdC : d ∈ posImage (F := F) C.edges C.base r)
    (hdD : d ∉ posImage (F := F) D.edges D.base r)
    (hdE : d ∉ posImage (F := F) E.edges E.base r) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  have hconn := Zpd.PaperM2.RepeatedMatching.middleConnected_eval_add_evalList_of_private_posImage
    C [D, E] (cubePairs C.edges C.base) r (by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · rfl
      · exact hCD.symm
      · exact hCE.symm) (by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact hC
      · exact hD
      · exact hE) (by
      refine ⟨d, hdC, ?_⟩
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hdD
      · exact hdE)
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hconn

/-- Three signed cubes with the same label matching are middle-connected over
every field.  If no cube has a private retained-label position, all three
unsigned cubes agree up to sign and the sum is a scalar cube. -/
theorem middleConnected_threeCube_of_commonMatching {q t : ℕ} {F : Type*} [Field F]
    (C D E : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  by_cases hprivC : ∃ r d, d ∈ posImage (F := F) C.edges C.base r ∧
      d ∉ posImage (F := F) D.edges D.base r ∧
      d ∉ posImage (F := F) E.edges E.base r
  · obtain ⟨r, d, hdC, hdD, hdE⟩ := hprivC
    exact middleConnected_threeCube_of_private_first C D E hCD hCE hC hD hE hdC hdD hdE
  by_cases hprivD : ∃ r d, d ∈ posImage (F := F) D.edges D.base r ∧
      d ∉ posImage (F := F) C.edges C.base r ∧
      d ∉ posImage (F := F) E.edges E.base r
  · obtain ⟨r, d, hdD, hdC, hdE⟩ := hprivD
    have hconn := middleConnected_threeCube_of_private_first D C E hCD.symm
      (hCD.symm.trans hCE) hD hC hE hdD hdC hdE
    have heq : eval D + eval C + eval E = eval C + eval D + eval E := by abel
    rwa [heq] at hconn
  by_cases hprivE : ∃ r d, d ∈ posImage (F := F) E.edges E.base r ∧
      d ∉ posImage (F := F) C.edges C.base r ∧
      d ∉ posImage (F := F) D.edges D.base r
  · obtain ⟨r, d, hdE, hdC, hdD⟩ := hprivE
    have hconn := middleConnected_threeCube_of_private_first E C D hCE.symm
      (hCE.symm.trans hCD) hE hC hD hdE hdC hdD
    have heq : eval E + eval C + eval D = eval C + eval D + eval E := by abel
    rwa [heq] at hconn
  have hcoverC : ∀ r d, d ∈ posImage (F := F) C.edges C.base r →
      d ∈ posImage (F := F) D.edges D.base r ∨
        d ∈ posImage (F := F) E.edges E.base r := by
    intro r d hd
    by_contra hn
    push Not at hn
    exact hprivC ⟨r, d, hd, hn.1, hn.2⟩
  have hcoverD : ∀ r d, d ∈ posImage (F := F) D.edges D.base r →
      d ∈ posImage (F := F) C.edges C.base r ∨
        d ∈ posImage (F := F) E.edges E.base r := by
    intro r d hd
    by_contra hn
    push Not at hn
    exact hprivD ⟨r, d, hd, hn.1, hn.2⟩
  have hcoverE : ∀ r d, d ∈ posImage (F := F) E.edges E.base r →
      d ∈ posImage (F := F) C.edges C.base r ∨
        d ∈ posImage (F := F) D.edges D.base r := by
    intro r d hd
    by_contra hn
    push Not at hn
    exact hprivE ⟨r, d, hd, hn.1, hn.2⟩
  obtain ⟨k, hsum⟩ := threeCube_eq_smul_of_no_private C D E hCD hCE
    hcoverC hcoverD hcoverE
  by_cases hk : k = 0
  · rw [hsum, hk, zero_smul]
    exact Zpd.PaperM2.SupportSurgery.middleConnected_zero
  · rw [hsum]
    exact middleConnected_smul_cubeVec_of_ne_zero C.disjoint C.base hk


/-- The higher-detected three-cube case is closed: absence of detected sets of
cardinality at most three forces a common matching, to which the preceding
all-field theorem applies. -/
theorem middleConnected_threeCube_of_higherDetected {q : ℕ} {F : Type*} [Field F]
    (C D E : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E) T → 3 < T.card) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  by_cases hC : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hC, zero_smul]
    rw [hzero, zero_add]
    exact middleConnected_eval_pair D E
  by_cases hD : D.coeff = 0
  · have hzero : eval D = 0 := by
      unfold eval
      rw [hD, zero_smul]
    rw [hzero, add_zero]
    exact middleConnected_eval_pair C E
  by_cases hE : E.coeff = 0
  · have hzero : eval E = 0 := by
      unfold eval
      rw [hE, zero_smul]
    rw [hzero, add_zero]
    exact middleConnected_eval_pair C D
  obtain ⟨hCD, hCE⟩ := cubePairs_eq_and_eq_of_higherDetected_threeCube
    C D E hhigher hC hD hE
  exact middleConnected_threeCube_of_commonMatching C D E hCD hCE hC hD hE

/-- List form of the higher-detected three-cube closure. -/
theorem middleConnected_evalList_of_length_eq_three_of_higherDetected
    {q : ℕ} {F : Type*} [Field F] (Cs : List (CubeTerm F (2 * q) 3))
    (hlen : Cs.length = 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected (evalList Cs) T → 3 < T.card) :
    MiddleConnected (evalList Cs) q (q + 1) := by
  cases Cs with
  | nil =>
    simp only [List.length_nil] at hlen
    have hne : (0 : ℕ) ≠ 3 := of_decide_eq_false rfl
    exact (hne hlen).elim
  | cons C Cs =>
    cases Cs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hne : (0 + 1 : ℕ) ≠ 3 := of_decide_eq_false rfl
      exact (hne hlen).elim
    | cons D Cs =>
      cases Cs with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        have hne : (0 + 1 + 1 : ℕ) ≠ 3 := of_decide_eq_false rfl
        exact (hne hlen).elim
      | cons E Cs =>
        cases Cs with
        | nil =>
          simp only [evalList_cons, evalList_nil, add_zero] at hhigher ⊢
          have hhigher' : ∀ T : Finset (Fin (2 * q)),
              Detected (eval C + eval D + eval E) T → 3 < T.card := by
            simpa only [← add_assoc] using hhigher
          have hconn := middleConnected_threeCube_of_higherDetected C D E hhigher'
          simpa only [add_assoc] using hconn
        | cons X Cs =>
          simp only [List.length_cons] at hlen
          have hge : 4 ≤ Cs.length + 1 + 1 + 1 + 1 := Nat.le_add_left 4 Cs.length
          have hbad : 4 ≤ 3 := hlen ▸ hge
          have hnot : ¬ 4 ≤ 3 := Nat.not_le_of_gt (Nat.lt_succ_self 3)
          exact (hnot hbad).elim

end Zpd.PaperM2.ThreeCubePrivate
