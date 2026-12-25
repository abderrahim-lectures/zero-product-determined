import Research.Zpd.AffineRankA4Statements

/-!
# Rank-one plane lemma for the model algebras A_3 and A_4

This module proves the statement `Statement_lem_rank_one_plane`
(`statement_lem_rank_one_plane_proof`) used in the A_3/A_4 affine rank
argument. Over an algebraically closed field it combines an eigenvector cover
of a three-dimensional space with the rank-one-plane calculation for matrices.
-/


namespace RankOnePlane

open Module

variable {L : Type*} [Field L]

section EigenCover

variable [IsAlgClosed L]
variable {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

lemma eigenspace_disjoint (f : Module.End L V) {μ ν : L} (hμν : μ ≠ ν) :
    Disjoint (f.eigenspace μ) (f.eigenspace ν) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [Submodule.mem_inf] at hx
  have hxμ : f x = μ • x := (Module.End.mem_eigenspace_iff).mp hx.1
  have hxν : f x = ν • x := (Module.End.mem_eigenspace_iff).mp hx.2
  have h : (μ - ν) • x = 0 := by
    rw [sub_smul, ← hxμ, ← hxν, sub_self]
  have hne : μ - ν ≠ 0 := sub_ne_zero.mpr hμν
  have hx0 : x = 0 := (smul_eq_zero.mp h).resolve_left hne
  rw [Submodule.mem_bot]
  exact hx0

lemma eigenspace_finrank_eq_one_of_ne
    (f : Module.End L V) (hdim : Module.finrank L V = 3)
    {μ ν : L} (hμν : μ ≠ ν)
    (hμ : Module.finrank L (f.eigenspace μ) = 2)
    (hν : f.HasEigenvalue ν) :
    Module.finrank L (f.eigenspace ν) = 1 := by
  have hνbot : f.eigenspace ν ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hν
  have : Nontrivial (f.eigenspace ν) := Submodule.nontrivial_iff_ne_bot.mpr hνbot
  have hpos : 0 < Module.finrank L (f.eigenspace ν) := Module.finrank_pos
  have hle := Submodule.finrank_add_finrank_le_of_disjoint
    (eigenspace_disjoint f hμν)
  rw [hμ, hdim] at hle
  have hle1 : Module.finrank L (f.eigenspace ν) ≤ 1 := by
    -- 2 + n ≤ 3
    by_contra hgt
    have hge : 2 ≤ Module.finrank L (f.eigenspace ν) := by
      have : ¬ (Module.finrank L (f.eigenspace ν) ≤ 1) := hgt
      exact Nat.lt_of_not_le this
    have : 2 + 2 ≤ 2 + Module.finrank L (f.eigenspace ν) :=
      Nat.add_le_add_left hge 2
    have h4 : 2 + 2 ≤ 3 := le_trans this hle
    norm_num at h4
  have hge1 : 1 ≤ Module.finrank L (f.eigenspace ν) := Nat.succ_le_of_lt hpos
  exact le_antisymm hle1 hge1

lemma mem_eigenspace_or_of_sup_eq_top
    (f : Module.End L V) {μ ν : L} (hμν : μ ≠ ν)
    (hsup : f.eigenspace μ ⊔ f.eigenspace ν = ⊤)
    {w : V} (hw : w ≠ 0) {a : L} (ha : f w = a • w) :
    w ∈ f.eigenspace μ ∨ w ∈ f.eigenspace ν := by
  have hwtop : w ∈ f.eigenspace μ ⊔ f.eigenspace ν := by
    rw [hsup]; exact Submodule.mem_top
  rcases (Submodule.mem_sup).mp hwtop with ⟨u, huE, v, hvF, huv⟩
  have hu : f u = μ • u := (Module.End.mem_eigenspace_iff).mp huE
  have hv : f v = ν • v := (Module.End.mem_eigenspace_iff).mp hvF
  have h4 : μ • u + ν • v = a • u + a • v := by
    calc μ • u + ν • v = f u + f v := by rw [hu, hv]
      _ = f (u + v) := by rw [map_add]
      _ = f w := by rw [huv]
      _ = a • w := ha
      _ = a • (u + v) := by rw [huv]
      _ = a • u + a • v := by rw [smul_add]
  have hrel : (μ - a) • u + (ν - a) • v = 0 := by
    have hsub : (μ • u + ν • v) - (a • u + a • v) = 0 := sub_eq_zero.mpr h4
    have heq : (μ • u + ν • v) - (a • u + a • v) =
        (μ - a) • u + (ν - a) • v := by
      rw [sub_smul, sub_smul]
      abel
    rw [heq] at hsub
    exact hsub
  by_cases haμ : a = μ
  · left
    subst haμ
    have hv0 : v = 0 := by
      have h' : (ν - a) • v = 0 := by
        simpa [sub_self] using hrel
      have hne : ν - a ≠ 0 := sub_ne_zero.mpr hμν.symm
      exact (smul_eq_zero.mp h').resolve_left hne
    rw [Module.End.mem_eigenspace_iff]
    rw [← huv, hv0, add_zero]
    exact hu
  · by_cases haν : a = ν
    · right
      subst haν
      have hu0 : u = 0 := by
        have h' : (μ - a) • u = 0 := by
          simpa [sub_self] using hrel
        have hne : μ - a ≠ 0 := sub_ne_zero.mpr hμν
        exact (smul_eq_zero.mp h').resolve_left hne
      rw [Module.End.mem_eigenspace_iff]
      exact ha
    · exfalso
      have hμa : μ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haμ)
      have hνa : ν - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haν)
      have hneg : (μ - a) • u = - ((ν - a) • v) := by
        rw [eq_neg_iff_add_eq_zero]
        exact hrel
      have hmem_inf : (μ - a) • u ∈ f.eigenspace μ ⊓ f.eigenspace ν := by
        refine ⟨?_, ?_⟩
        · exact (f.eigenspace μ).smul_mem _ huE
        · rw [hneg]
          exact (f.eigenspace ν).neg_mem ((f.eigenspace ν).smul_mem _ hvF)
      have hinfbot : f.eigenspace μ ⊓ f.eigenspace ν = ⊥ :=
        (eigenspace_disjoint f hμν).eq_bot
      rw [hinfbot] at hmem_inf
      have hleft0 : (μ - a) • u = 0 := by
        have : (μ - a) • u ∈ (⊥ : Submodule L V) := hmem_inf
        exact (Submodule.mem_bot L).mp this
      have hright0 : (ν - a) • v = 0 := by
        have h := hneg
        rw [hleft0] at h
        have : - ((ν - a) • v) = 0 := h.symm
        exact neg_eq_zero.mp this
      have hu0 : u = 0 := (smul_eq_zero.mp hleft0).resolve_left hμa
      have hv0 : v = 0 := (smul_eq_zero.mp hright0).resolve_left hνa
      have hw0 : w = 0 := by
        rw [← huv, hu0, hv0, add_zero]
      exact hw hw0

theorem eigenvector_cover
    (hdim : Module.finrank L V = 3) (f : Module.End L V)
    (hns : ¬ ∃ c : L, f = c • LinearMap.id) :
    ∃ (ℓ : Submodule L V) (p : Fin 4 → Submodule L V),
      (ℓ = ⊥ ∨ Module.finrank L ℓ = 2) ∧
      (∀ i, p i = ⊥ ∨ Module.finrank L (p i) = 1) ∧
      ∀ w : V, w ≠ 0 → (∃ c : L, f w = c • w) →
        w ∈ ℓ ∨ ∃ i, w ∈ p i := by
  classical
  have hnt : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := L) (by rw [hdim]; norm_num)
  by_cases hbig : ∃ μ : L, 2 ≤ Module.finrank L (f.eigenspace μ)
  · -- Case A: an eigenspace of dimension 2
    obtain ⟨μ, hμ2⟩ := hbig
    let E : Submodule L V := f.eigenspace μ
    have hEbot : E ≠ ⊥ := by
      intro h
      have h2 : 2 ≤ Module.finrank L E := hμ2
      rw [h] at h2
      rw [finrank_bot L V] at h2
      norm_num at h2
    have hEfin : Module.finrank L E = 2 := by
      have hle3 : Module.finrank L E ≤ 3 := by
        have := Submodule.finrank_le E
        rwa [hdim] at this
      have hne3 : Module.finrank L E ≠ 3 := by
        intro h3
        have htop : E = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [h3, hdim]
        have hscal : f = μ • LinearMap.id := by
          apply LinearMap.ext
          intro x
          have hxmem : x ∈ E := by rw [htop]; exact Submodule.mem_top
          have hx : f x = μ • x := (Module.End.mem_eigenspace_iff).mp hxmem
          simpa [E] using hx
        exact hns ⟨μ, hscal⟩
      have hle2 : Module.finrank L E ≤ 2 := by
        have hlt : Module.finrank L E < 3 := lt_of_le_of_ne hle3 hne3
        exact Nat.lt_succ_iff.mp (by simpa using hlt)
      exact le_antisymm hle2 hμ2
    by_cases hother : ∃ ν : L, f.HasEigenvalue ν ∧ ν ≠ μ
    · obtain ⟨ν, hνev, hνne⟩ := hother
      have hFfin : Module.finrank L (f.eigenspace ν) = 1 :=
        eigenspace_finrank_eq_one_of_ne f hdim (Ne.symm hνne) hEfin hνev
      have hdisj : Disjoint E (f.eigenspace ν) := eigenspace_disjoint f (Ne.symm hνne)
      have hsup : E ⊔ f.eigenspace ν = ⊤ := by
        apply Submodule.eq_top_of_disjoint E (f.eigenspace ν)
        · rw [hdim, hEfin, hFfin]
        · exact hdisj
      refine ⟨E, fun i => if i = 0 then f.eigenspace ν else ⊥, Or.inr hEfin, ?_, ?_⟩
      · intro i
        by_cases h : i = 0
        · right
          subst h
          dsimp only
          change Module.finrank L (f.eigenspace ν) = 1
          exact hFfin
        · left
          dsimp only
          rw [if_neg h]
      · intro w hw hlam
        rcases hlam with ⟨a, ha⟩
        rcases mem_eigenspace_or_of_sup_eq_top f (Ne.symm hνne) hsup hw ha with hwE | hwF
        · exact Or.inl hwE
        · refine Or.inr ⟨0, ?_⟩
          dsimp only
          rw [if_pos rfl]
          exact hwF
    · refine ⟨E, fun _ => ⊥, Or.inr hEfin, ?_, ?_⟩
      · intro i; exact Or.inl rfl
      · intro w hw hlam
        rcases hlam with ⟨a, ha⟩
        left
        have haev : f.HasEigenvalue a := by
          rw [Module.End.hasEigenvalue_iff]
          intro hbot
          have hwmem : w ∈ f.eigenspace a := (Module.End.mem_eigenspace_iff).mpr ha
          rw [hbot] at hwmem
          exact hw ((Submodule.mem_bot L).mp hwmem)
        have haeq : a = μ := by
          by_contra hne
          exact hother ⟨a, haev, hne⟩
        change w ∈ f.eigenspace μ
        rw [Module.End.mem_eigenspace_iff, ← haeq]
        exact ha
  · -- Case B: all eigenspaces have dimension at most 1
    have hsmall : ∀ μ : L, Module.finrank L (f.eigenspace μ) ≤ 1 := by
      intro μ
      have hnot : ¬ (2 ≤ Module.finrank L (f.eigenspace μ)) := fun h => hbig ⟨μ, h⟩
      have hlt : Module.finrank L (f.eigenspace μ) < 2 := Nat.lt_of_not_le hnot
      exact Nat.lt_succ_iff.mp (by simpa using hlt)
    letI : Fintype { μ : L // f.eigenspace μ ≠ ⊥ } :=
      (Module.End.eigenspaces_iSupIndep f).fintypeNeBotOfFiniteDimensional
    have hcard : Fintype.card { μ : L // f.eigenspace μ ≠ ⊥ } ≤ 3 := by
      have h := (Module.End.eigenspaces_iSupIndep f).subtype_ne_bot_le_finrank
      rwa [hdim] at h
    let N := Fintype.card { μ : L // f.eigenspace μ ≠ ⊥ }
    let e : { μ : L // f.eigenspace μ ≠ ⊥ } ≃ Fin N := Fintype.equivFin _
    let p : Fin 4 → Submodule L V := fun i =>
      if hi : i.val < N then
        f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val
      else ⊥
    refine ⟨⊥, p, Or.inl rfl, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < N
      · right
        have hp : p i = f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val := by
          simp only [p, dif_pos hi]
        rw [hp]
        have hne : f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val ≠ ⊥ :=
          (e.symm (⟨i.val, hi⟩ : Fin N)).property
        haveI : Nontrivial (f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val) :=
          Submodule.nontrivial_iff_ne_bot.mpr hne
        have hpos : 0 < Module.finrank L (f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val) :=
          Module.finrank_pos
        have hle1 := hsmall (e.symm (⟨i.val, hi⟩ : Fin N)).val
        exact le_antisymm hle1 (Nat.succ_le_of_lt hpos)
      · left
        simp only [p, dif_neg hi]
    · intro w hw hlam
      rcases hlam with ⟨a, ha⟩
      have haev : f.HasEigenvalue a := by
        rw [Module.End.hasEigenvalue_iff]
        intro hbot
        have hwmem : w ∈ f.eigenspace a := (Module.End.mem_eigenspace_iff).mpr ha
        rw [hbot] at hwmem
        exact hw ((Submodule.mem_bot L).mp hwmem)
      let μsub : { μ : L // f.eigenspace μ ≠ ⊥ } :=
        ⟨a, Module.End.hasEigenvalue_iff.mp haev⟩
      let k : Fin N := e μsub
      let i : Fin 4 := ⟨k.val, by
        have hkN : k.val < N := k.isLt
        have hN : N ≤ 3 := hcard
        exact Nat.lt_of_lt_of_le hkN (Nat.le_trans hN (by norm_num))⟩
      refine Or.inr ⟨i, ?_⟩
      have hi : i.val < N := k.isLt
      have hp : p i = f.eigenspace (e.symm (⟨i.val, hi⟩ : Fin N)).val := by
        simp only [p, dif_pos hi]
      rw [hp]
      have hkeq : (⟨i.val, hi⟩ : Fin N) = k := Fin.ext rfl
      rw [hkeq]
      have hes : e.symm k = μsub := by
        simp only [k]
        exact e.symm_apply_apply μsub
      have hval : (e.symm (⟨i.val, hi⟩ : Fin N)).val = a := by
        rw [hkeq]
        simp only [hes, μsub]
      rw [hval]
      exact (Module.End.mem_eigenspace_iff).mpr ha

end EigenCover

end RankOnePlane

/-! ## Row-map reduction for `lem:rank-one-plane` -/

namespace RankOnePlane

open Matrix

variable {L : Type*} [Field L]

abbrev M3 (L : Type*) := Matrix (Fin 3) (Fin 3) L
abbrev V3 (L : Type*) := Fin 3 → L

def evec (i : Fin 3) : V3 L := Pi.single i (1 : L)

lemma evec_same (i : Fin 3) : evec (L := L) i i = 1 := by
  unfold evec
  exact Pi.single_eq_same i 1

lemma evec_of_ne {i j : Fin 3} (h : j ≠ i) : evec (L := L) i j = 0 := by
  unfold evec
  exact Pi.single_eq_of_ne h 1

lemma evec_ne_zero (i : Fin 3) : evec (L := L) i ≠ 0 := by
  intro h
  have h1 : evec (L := L) i i = (0 : V3 L) i := by rw [h]
  rw [evec_same] at h1
  simp only [Pi.zero_apply] at h1
  exact one_ne_zero h1

lemma evec_apply (i j : Fin 3) : evec (L := L) i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · rw [if_pos h, h]
    exact evec_same i
  · rw [if_neg h]
    exact evec_of_ne h

lemma exists_coord_ne_zero {z : V3 L} (hz : z ≠ 0) : ∃ j : Fin 3, z j ≠ 0 := by
  by_contra h
  apply hz
  funext j
  by_contra hj
  exact h ⟨j, hj⟩

def rowMap (C : Submodule L (M3 L)) (i : Fin 3) : C →ₗ[L] V3 L where
  toFun A := fun j => (A : M3 L) i j
  map_add' A B := by
    funext j
    simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c A := by
    funext j
    simp only [Submodule.coe_smul, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]

lemma rowMap_apply (C : Submodule L (M3 L)) (i : Fin 3) (A : C) :
    rowMap C i A = fun j => (A : M3 L) i j := rfl

lemma rowMap_apply_entry (C : Submodule L (M3 L)) (i : Fin 3) (A : C) (j : Fin 3) :
    rowMap C i A j = (A : M3 L) i j := rfl


lemma rowMap_one_eq_evec (C : Submodule L (M3 L)) (hI : (1 : M3 L) ∈ C) (i : Fin 3) :
    rowMap C i ⟨(1 : M3 L), hI⟩ = evec (L := L) i := by
  funext j
  change (1 : M3 L) i j = evec (L := L) i j
  rw [evec_apply]
  by_cases h : j = i
  · rw [if_pos h, h, Matrix.one_apply, if_pos rfl]
  · rw [if_neg h, Matrix.one_apply, if_neg (Ne.symm h)]

lemma evec_mem_range (C : Submodule L (M3 L)) (hI : (1 : M3 L) ∈ C) (i : Fin 3) :
    evec (L := L) i ∈ LinearMap.range (rowMap C i) := by
  refine ⟨⟨1, hI⟩, ?_⟩
  funext j
  change (1 : M3 L) i j = evec (L := L) i j
  rw [evec_apply]
  by_cases h : j = i
  · rw [if_pos h]
    have h' : i = j := h.symm
    rw [Matrix.one_apply, if_pos h']
  · rw [if_neg h]
    have h' : i ≠ j := Ne.symm h
    rw [Matrix.one_apply, if_neg h']

lemma right_factor_ne_zero {u v : V3 L}
    (h : Matrix.vecMulVec u v ≠ (0 : M3 L)) : v ≠ 0 := by
  intro hv
  apply h
  rw [hv]
  exact Matrix.vecMulVec_zero u

lemma left_factor_ne_zero {u v : V3 L}
    (h : Matrix.vecMulVec u v ≠ (0 : M3 L)) : u ≠ 0 := by
  intro hu
  apply h
  rw [hu]
  ext i j
  simp only [Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul]

lemma right_factor_mem_span {A : M3 L} {u u' v v' : V3 L}
    (h1 : A = Matrix.vecMulVec u v) (h2 : A = Matrix.vecMulVec u' v')
    (hune : u' ≠ 0) (hv' : v' ≠ 0) :
    v ∈ Submodule.span L {v'} := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hune
  have heq : Matrix.vecMulVec u v = Matrix.vecMulVec u' v' := h1.symm.trans h2
  have hrow : ∀ k : Fin 3, u j * v k = u' j * v' k := by
    intro k
    have := congrFun (congrFun heq j) k
    simpa only [Matrix.vecMulVec_apply] using this
  have huj : u j ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := exists_coord_ne_zero hv'
    have hk' := hrow k
    rw [h0, zero_mul] at hk'
    have hprod : u' j * v' k ≠ 0 := mul_ne_zero hj hk
    exact hprod hk'.symm
  refine (Submodule.mem_span_singleton).mpr ⟨(u j)⁻¹ * u' j, ?_⟩
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  have hk := hrow k
  calc ((u j)⁻¹ * u' j) * v' k
      = (u j)⁻¹ * (u' j * v' k) := by ring
    _ = (u j)⁻¹ * (u j * v k) := by rw [hk]
    _ = ((u j)⁻¹ * u j) * v k := by ring
    _ = v k := by rw [inv_mul_cancel₀ huj, one_mul]

lemma exists_vecMulVec_of_rank_le_one {m n : Nat}
    (C : Matrix (Fin m) (Fin n) L) (h : C.rank ≤ 1) :
    ∃ u : Fin m → L, ∃ v : Fin n → L, C = Matrix.vecMulVec u v := by
  classical
  let Rspace : Submodule L (Fin n → L) := Submodule.span L (Set.range C.row)
  have hfin : Module.finrank L Rspace = C.rank := by
    simpa [Rspace] using Matrix.finrank_span_range_row C
  have hle : Module.finrank L Rspace ≤ 1 := by
    rw [hfin]; exact h
  obtain ⟨v0, hv0⟩ := (finrank_le_one_iff (K := L) (V := Rspace)).mp hle
  let v : Fin n → L := (v0 : Fin n → L)
  have hrow : ∀ i : Fin m, ∃ c : L, c • v = C.row i := by
    intro i
    let w : Rspace := ⟨C.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    obtain ⟨c, hc⟩ := hv0 w
    refine ⟨c, ?_⟩
    have hc' := congrArg (fun x : Rspace => (x : Fin n → L)) hc
    simpa [w, v] using hc'
  choose u hu using hrow
  refine ⟨u, v, ?_⟩
  ext i j
  rw [Matrix.vecMulVec_apply]
  have hv := congrFun (hu i) j
  simpa [Matrix.row_apply, Pi.smul_apply, smul_eq_mul] using hv.symm

lemma rank_one_plane_aux [IsAlgClosed L]
    (C : Submodule L (M3 L)) (hC : Module.finrank L C = 3)
    (hI : (1 : M3 L) ∈ C) :
    ∃ (ℓ : Submodule L (V3 L)) (p : Fin 4 → Submodule L (V3 L)),
      (ℓ = ⊥ ∨ Module.finrank L ℓ = 2) ∧
      (∀ i, p i = ⊥ ∨ Module.finrank L (p i) = 1) ∧
      ∀ A ∈ C, A.rank ≤ 1 → A ≠ 0 → ∀ v : V3 L, v ≠ 0 →
        (∃ u : V3 L, A = Matrix.vecMulVec u v) →
          v ∈ ℓ ∨ ∃ i, v ∈ p i := by
  classical
  have hV3 : Module.finrank L (V3 L) = 3 := Module.finrank_fin_fun L
  have hle3 : ∀ i : Fin 3,
      Module.finrank L (LinearMap.range (rowMap C i)) ≤ 3 := by
    intro i
    have h := Submodule.finrank_le (LinearMap.range (rowMap C i))
    rwa [hV3] at h
  by_cases h3 : ∃ i : Fin 3, Module.finrank L (LinearMap.range (rowMap C i)) = 3
  · obtain ⟨i, hi⟩ := h3
    have hsurj : Function.Surjective (rowMap C i) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hi, hV3]
    have hdim_eq : Module.finrank L C = Module.finrank L (V3 L) := by rw [hC, hV3]
    have hinj : Function.Injective (rowMap C i) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj
    let e : C ≃ₗ[L] V3 L := LinearEquiv.ofBijective (rowMap C i) ⟨hinj, hsurj⟩
    let Aj : Fin 3 → Module.End L (V3 L) := fun j =>
      (rowMap C j).comp (e.symm : V3 L →ₗ[L] C)
    have hAj_e : ∀ (j : Fin 3) (A : C), Aj j (e A) = rowMap C j A := by
      intro j A
      dsimp only [Aj]
      rw [LinearMap.comp_apply]
      change rowMap C j (e.symm (e A)) = rowMap C j A
      rw [e.symm_apply_apply]
    by_cases hns : ∃ j : Fin 3, j ≠ i ∧
        ¬ ∃ c : L, Aj j = c • (LinearMap.id : Module.End L (V3 L))
    · obtain ⟨j, hjne, hjns⟩ := hns
      obtain ⟨ℓ, p, hℓ, hp, hcov⟩ := eigenvector_cover hV3 (Aj j) hjns
      refine ⟨ℓ, p, hℓ, hp, ?_⟩
      intro A hA hrank hAne v hv hfac
      obtain ⟨u, hAu⟩ := hfac
      have hAmat : A = Matrix.vecMulVec u v := hAu
      have huvne : Matrix.vecMulVec u v ≠ (0 : M3 L) := by
        rw [← hAmat]
        exact hAne
      have hu_ne : u ≠ 0 := left_factor_ne_zero huvne
      let AC : C := ⟨A, hA⟩
      let w : V3 L := e AC
      have hwe : w = rowMap C i AC := rfl
      have hw0 : w ≠ 0 := by
        intro hw
        have hAC0 : AC = 0 := by
          apply e.injective
          rw [map_zero]
          exact hw
        have hA0 : A = 0 := by
          have := congrArg Subtype.val hAC0
          simpa [AC] using this
        exact hAne hA0
      have hwv : w = u i • v := by
        funext k
        have h1 : w k = A i k := by
          rw [hwe, rowMap_apply_entry]
        rw [h1, hAmat, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hui : u i ≠ 0 := by
        intro h0
        apply hw0
        rw [hwv, h0, zero_smul]
      have hrowj : rowMap C j AC = fun k => u j * v k := by
        funext k
        rw [rowMap_apply_entry]
        change A j k = u j * v k
        rw [hAmat, Matrix.vecMulVec_apply]
      have hAjw_val : Aj j w = rowMap C j AC := by
        dsimp only [Aj]
        rw [LinearMap.comp_apply]
        change rowMap C j (e.symm (e AC)) = rowMap C j AC
        rw [e.symm_apply_apply]
      have hAjw : Aj j w = (u j * (u i)⁻¹) • w := by
        rw [hAjw_val, hrowj, hwv]
        funext k
        simp only [Pi.smul_apply, smul_eq_mul]
        symm
        calc (u j * (u i)⁻¹) * (u i * v k)
            = u j * ((u i)⁻¹ * u i) * v k := by ring
          _ = u j * 1 * v k := by rw [inv_mul_cancel₀ hui]
          _ = u j * v k := by ring
      have hv_eq : v = (u i)⁻¹ • w := by
        rw [hwv, smul_smul, inv_mul_cancel₀ hui, one_smul]
      rcases hcov w hw0 ⟨u j * (u i)⁻¹, hAjw⟩ with hwℓ | ⟨k, hwk⟩
      · left
        rw [hv_eq]
        exact ℓ.smul_mem _ hwℓ
      · right
        refine ⟨k, ?_⟩
        rw [hv_eq]
        exact (p k).smul_mem _ hwk
    · exfalso
      push_neg at hns
      let j0 : Fin 3 := if i = 0 then 1 else 0
      have hj0_ne : j0 ≠ i := by
        dsimp only [j0]
        by_cases hi0 : i = 0
        · rw [if_pos hi0, hi0]
          intro h
          have hv := congrArg Fin.val h
          norm_num at hv
        · rw [if_neg hi0]
          intro h
          exact hi0 h.symm
      obtain ⟨c, hc⟩ := hns j0 hj0_ne
      let IC : C := ⟨(1 : M3 L), hI⟩
      have he_IC : e IC = evec (L := L) i := by
        change rowMap C i IC = evec (L := L) i
        exact rowMap_one_eq_evec C hI i
      have hrow_j_IC : rowMap C j0 IC = evec (L := L) j0 :=
        rowMap_one_eq_evec C hI j0
      have h1 : Aj j0 (e IC) = c • e IC := by
        rw [hc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
      have heq : evec (L := L) j0 = c • evec (L := L) i := by
        rw [← hrow_j_IC, ← he_IC]
        exact (hAj_e j0 IC).symm.trans h1
      have hcoord := congrFun heq j0
      rw [evec_same, Pi.smul_apply, smul_eq_mul, evec_of_ne hj0_ne, mul_zero] at hcoord
      norm_num at hcoord
  · have hle2 : ∀ i : Fin 3,
        Module.finrank L (LinearMap.range (rowMap C i)) ≤ 2 := by
      intro i
      have hle := hle3 i
      have hne : Module.finrank L (LinearMap.range (rowMap C i)) ≠ 3 :=
        fun hh => h3 ⟨i, hh⟩
      have hlt : Module.finrank L (LinearMap.range (rowMap C i)) < 3 :=
        lt_of_le_of_ne hle hne
      exact Nat.lt_succ_iff.mp (by simpa using hlt)
    by_cases h2 : ∃ i : Fin 3, Module.finrank L (LinearMap.range (rowMap C i)) = 2
    · obtain ⟨i0, hi0⟩ := h2
      let ℓ : Submodule L (V3 L) := LinearMap.range (rowMap C i0)
      have hℓfin : Module.finrank L ℓ = 2 := hi0
      let K : Submodule L C := LinearMap.ker (rowMap C i0)
      have hKfin : Module.finrank L K = 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (rowMap C i0)
        rw [hi0, hC] at hrn
        have h' : Module.finrank L K + 2 = 3 := by
          rw [add_comm]
          exact hrn
        have h'' : Module.finrank L K + 2 = 1 + 2 := h'
        exact Nat.add_right_cancel h''
      have hKne : K ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot L C] at hKfin
        norm_num at hKfin
      obtain ⟨M0, hM0mem, hM0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
      have hKspan : K = Submodule.span L {M0} :=
        eq_span_singleton_of_mem_of_finrank_eq_one hKfin hM0mem hM0ne
      have hM0mat_ne : (M0 : M3 L) ≠ 0 := by
        intro h0
        apply hM0ne
        exact Subtype.ext h0
      let p0 : Submodule L (V3 L) :=
        if h : ∃ v0 : V3 L, v0 ≠ 0 ∧
            ∃ u0 : V3 L, (M0 : M3 L) = Matrix.vecMulVec u0 v0
        then Submodule.span L {h.choose}
        else ⊥
      let p : Fin 4 → Submodule L (V3 L) := ![p0, ⊥, ⊥, ⊥]
      refine ⟨ℓ, p, Or.inr hℓfin, ?_, ?_⟩
      · intro k
        fin_cases k
        · change p0 = ⊥ ∨ Module.finrank L p0 = 1
          by_cases h : ∃ v0 : V3 L, v0 ≠ 0 ∧
              ∃ u0 : V3 L, (M0 : M3 L) = Matrix.vecMulVec u0 v0
          · right
            have hp0 : p0 = Submodule.span L {h.choose} := by
              dsimp only [p0]
              exact dif_pos h
            rw [hp0]
            exact finrank_span_singleton h.choose_spec.1
          · left
            dsimp only [p0]
            exact dif_neg h
        · left; rfl
        · left; rfl
        · left; rfl
      · intro A hA hrank hAne v hv hfac
        obtain ⟨u, hAu⟩ := hfac
        have hAmat : A = Matrix.vecMulVec u v := hAu
        let AC : C := ⟨A, hA⟩
        let w : V3 L := rowMap C i0 AC
        by_cases hw : w = 0
        · have hmemK : AC ∈ K := by
            change rowMap C i0 AC = 0
            exact hw
          rw [hKspan] at hmemK
          rcases (Submodule.mem_span_singleton.mp hmemK) with ⟨c, hc⟩
          have hAeq : c • (M0 : M3 L) = A := by
            have := congrArg Subtype.val hc
            simpa [AC] using this
          have hcne : c ≠ 0 := by
            intro hc0
            apply hAne
            rw [← hAeq, hc0, zero_smul]
          have hM0fac : (M0 : M3 L) = Matrix.vecMulVec (c⁻¹ • u) v := by
            have h1 : (M0 : M3 L) = c⁻¹ • A := by
              rw [← hAeq, smul_smul, inv_mul_cancel₀ hcne, one_smul]
            rw [h1, hAmat, Matrix.smul_vecMulVec]
          have hex : ∃ v0 : V3 L, v0 ≠ 0 ∧
              ∃ u0 : V3 L, (M0 : M3 L) = Matrix.vecMulVec u0 v0 :=
            ⟨v, hv, c⁻¹ • u, hM0fac⟩
          rcases hex.choose_spec with ⟨hv0ne, u0, hM0eq⟩
          let v0 : V3 L := hex.choose
          have hp0 : p0 = Submodule.span L {v0} := by
            dsimp only [p0, v0]
            exact dif_pos hex
          have hM0eq_v : (M0 : M3 L) = Matrix.vecMulVec u0 v0 := hM0eq
          have hu0ne : u0 ≠ 0 := by
            apply left_factor_ne_zero (u := u0) (v := v0)
            rw [← hM0eq_v]
            exact hM0mat_ne
          have hcu0ne : c • u0 ≠ 0 := by
            intro h0
            rcases smul_eq_zero.mp h0 with h1 | h1
            · exact hcne h1
            · exact hu0ne h1
          have hA_fac2 : A = Matrix.vecMulVec (c • u0) v0 := by
            rw [← hAeq, hM0eq_v, ← Matrix.smul_vecMulVec]
          have hv_mem : v ∈ Submodule.span L {v0} :=
            right_factor_mem_span hAmat hA_fac2 hcu0ne hv0ne
          refine Or.inr ⟨0, ?_⟩
          change v ∈ p0
          rw [hp0]
          exact hv_mem
        · left
          have hwv : w = u i0 • v := by
            funext k
            have h1 : w k = A i0 k := by
              dsimp only [w]
              exact rowMap_apply_entry C i0 AC k
            rw [h1, hAmat, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
          have hui : u i0 ≠ 0 := by
            intro h0
            apply hw
            rw [hwv, h0, zero_smul]
          have hv_eq : v = (u i0)⁻¹ • w := by
            rw [hwv, smul_smul, inv_mul_cancel₀ hui, one_smul]
          rw [hv_eq]
          exact ℓ.smul_mem _ ⟨AC, rfl⟩
    · have hle1 : ∀ i : Fin 3,
          Module.finrank L (LinearMap.range (rowMap C i)) ≤ 1 := by
        intro i
        have hle := hle2 i
        have hne : Module.finrank L (LinearMap.range (rowMap C i)) ≠ 2 :=
          fun hh => h2 ⟨i, hh⟩
        have hlt : Module.finrank L (LinearMap.range (rowMap C i)) < 2 :=
          lt_of_le_of_ne hle hne
        exact Nat.lt_succ_iff.mp (by simpa using hlt)
      have hrange_ne : ∀ i : Fin 3, LinearMap.range (rowMap C i) ≠ ⊥ := by
        intro i hbot
        have hmem := evec_mem_range C hI i
        rw [hbot] at hmem
        exact evec_ne_zero i ((Submodule.mem_bot L).mp hmem)
      have hrange_one : ∀ i : Fin 3,
          Module.finrank L (LinearMap.range (rowMap C i)) = 1 := by
        intro i
        have hpos : 0 < Module.finrank L (LinearMap.range (rowMap C i)) := by
          have : Nontrivial (LinearMap.range (rowMap C i)) :=
            Submodule.nontrivial_iff_ne_bot.mpr (hrange_ne i)
          exact Module.finrank_pos
        exact le_antisymm (hle1 i) (Nat.succ_le_of_lt hpos)
      let p : Fin 4 → Submodule L (V3 L) := fun k =>
        if hk : k.val < 3 then
          Submodule.span L {evec (L := L) ⟨k.val, hk⟩}
        else ⊥
      refine ⟨⊥, p, Or.inl rfl, ?_, ?_⟩
      · intro k
        by_cases hk : k.val < 3
        · right
          have hp : p k = Submodule.span L {evec (L := L) ⟨k.val, hk⟩} := by
            dsimp only [p]
            exact dif_pos hk
          rw [hp]
          exact finrank_span_singleton (evec_ne_zero _)
        · left
          dsimp only [p]
          exact dif_neg hk
      · intro A hA hrank hAne v hv hfac
        obtain ⟨u, hAu⟩ := hfac
        have hAmat : A = Matrix.vecMulVec u v := hAu
        have hdiag : ∀ i j : Fin 3, i ≠ j → A i j = 0 := by
          intro i j hij
          have hmem : rowMap C i ⟨A, hA⟩ ∈ LinearMap.range (rowMap C i) :=
            ⟨⟨A, hA⟩, rfl⟩
          have hspan : LinearMap.range (rowMap C i) =
              Submodule.span L {evec (L := L) i} :=
            eq_span_singleton_of_mem_of_finrank_eq_one (hrange_one i)
              (evec_mem_range C hI i) (evec_ne_zero i)
          rw [hspan] at hmem
          rcases (Submodule.mem_span_singleton.mp hmem) with ⟨c, hc⟩
          have hcoord := congrFun hc j
          rw [Pi.smul_apply, smul_eq_mul, evec_of_ne (show j ≠ i from fun h => hij h.symm),
            mul_zero] at hcoord
          have hcoord' : 0 = A i j := by
            simpa [rowMap_apply_entry] using hcoord
          exact hcoord'.symm
        have huvne : Matrix.vecMulVec u v ≠ (0 : M3 L) := by
          rw [← hAmat]
          exact hAne
        have hu_ne : u ≠ 0 := left_factor_ne_zero huvne
        obtain ⟨k, huk⟩ := exists_coord_ne_zero hu_ne
        have hv_supp : ∀ j : Fin 3, j ≠ k → v j = 0 := by
          intro j hjk
          have h0 : A k j = 0 := hdiag k j (Ne.symm hjk)
          rw [hAmat, Matrix.vecMulVec_apply] at h0
          exact (mul_eq_zero.mp h0).resolve_left huk
        let idx : Fin 4 := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by norm_num)⟩
        refine Or.inr ⟨idx, ?_⟩
        have hidx : idx.val < 3 := k.isLt
        have hp : p idx = Submodule.span L {evec (L := L) ⟨idx.val, hidx⟩} := by
          dsimp only [p]
          exact dif_pos hidx
        rw [hp]
        refine (Submodule.mem_span_singleton).mpr ⟨v k, ?_⟩
        funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hjk : j = k
        · rw [hjk]
          have hkidx : (⟨idx.val, hidx⟩ : Fin 3) = k := rfl
          rw [hkidx, evec_same, mul_one]
        · have hkidx : (⟨idx.val, hidx⟩ : Fin 3) = k := rfl
          rw [hkidx, evec_of_ne hjk, mul_zero, hv_supp j hjk]


end RankOnePlane

/-! ## Assembling the exact target statement -/

section TargetStatement

theorem statement_lem_rank_one_plane_proof {K : Type*} [Field K] :
    ZpdPaperAudit.Statement_lem_rank_one_plane (K := K) := by
  intro C hC hI
  rcases RankOnePlane.rank_one_plane_aux (L := AlgebraicClosure K) C hC hI with
    ⟨ℓ, p, hℓ, hp, hcov⟩
  exact ⟨ℓ, hℓ, p, hp, hcov⟩

end TargetStatement
