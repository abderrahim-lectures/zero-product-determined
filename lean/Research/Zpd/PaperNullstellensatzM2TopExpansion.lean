import Research.Zpd.PaperNullstellensatzM2TopExpansionBase
open scoped BigOperators
open Classical
namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {q : ℕ} {F : Type*} [Field F]

/-- The canonical triangular family of top-cube bases. -/
noncomputable def topBases (q : ℕ) : Finset (Equiv.Perm (Fin (2 * q))) :=
  Finset.univ.filter (fun w => AllDescents w (topEdgeList q))

/-- A top basis, packaged with its membership proof. -/
abbrev TopBase (q : ℕ) := {w : Equiv.Perm (Fin (2 * q)) // w ∈ topBases q}

lemma allDescents_of_mem_topBases {q : ℕ} {w : Equiv.Perm (Fin (2 * q))}
    (hw : w ∈ topBases q) : AllDescents w (topEdgeList q) :=
  (Finset.mem_filter.mp hw).2

/-- The low-marginal kernel as a submodule. -/
noncomputable def lowMarginalSubmodule (F : Type*) [Field F] (q : ℕ) :
    Submodule F (Equiv.Perm (Fin (2 * q)) → F) where
  carrier := {α | LowMarginalKernel α}
  zero_mem' := by
    intro U hU σ
    exact partSum_zero U σ
  add_mem' := by
    intro α β hα hβ U hU σ
    rw [partSum_add, hα U hU σ, hβ U hU σ, add_zero]
  smul_mem' := by
    intro c α hα U hU σ
    change partSum (c • α) U σ = 0
    rw [partSum_smul, hα U hU σ, mul_zero]

/-- Every standard top cube lies in the low-marginal kernel. -/
lemma topCube_mem_lowMarginalSubmodule (w : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) w ∈ lowMarginalSubmodule F q := by
  intro U hU σ
  by_cases hcover : EdgeCover (topEdgeList q) w U
  · have hq := card_le_of_edgeCover_top w U hcover
    exact (Nat.not_le_of_lt hU hq).elim
  · unfold EdgeCover at hcover
    push Not at hcover
    obtain ⟨f, hf, hmiss⟩ := hcover
    exact partSum_cubeVec_eq_zero_of_missing (topEdgeList q)
      (disjointEdges_topEdgeList q) w U f hf hmiss σ

/-- Evaluation on the nonreduced (all-top-descent) coordinates. -/
noncomputable def nonReducedEval (F : Type*) [Field F] (q : ℕ) :
    (Equiv.Perm (Fin (2 * q)) → F) →ₗ[F] (TopBase q → F) where
  toFun α w := α w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction to nonreduced coordinates is injective on the low-marginal
kernel.  This is the dimension content of the reduced-vanishing theorem. -/
lemma finrank_lowMarginalSubmodule_le :
    Module.finrank F (lowMarginalSubmodule F q) ≤ Fintype.card (TopBase q) := by
  let K := lowMarginalSubmodule F q
  let e : K →ₗ[F] (TopBase q → F) := (nonReducedEval F q).comp K.subtype
  have hinj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro α hα
    apply Subtype.ext
    apply eq_zero_of_lowMarginalKernel_of_topReducedSupport α.property
    intro w hw
    unfold TopReduced
    intro hAll
    have hwB : w ∈ topBases q := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hAll⟩
    have hz := congrFun hα ⟨w, hwB⟩
    change α.val w = 0 at hz
    exact hw hz
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi F] at hle
  exact hle

/-- The span of the standard top cubes indexed by their triangular bases. -/
noncomputable def topCubeSpan (F : Type*) [Field F] (q : ℕ) :
    Submodule F (Equiv.Perm (Fin (2 * q)) → F) :=
  Submodule.span F (Set.range (fun w : TopBase q => topCube (F := F) w.val))

lemma topCubeSpan_le_lowMarginalSubmodule :
    topCubeSpan F q ≤ lowMarginalSubmodule F q := by
  apply Submodule.span_le.mpr
  rintro γ ⟨w, rfl⟩
  exact topCube_mem_lowMarginalSubmodule w.val

/-- Triangularity with respect to position weight: the top cubes based at
all-descent words are linearly independent over every field. -/
lemma linearIndependent_topCube :
    LinearIndependent F (fun w : TopBase q => topCube (F := F) w.val) := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hnot
  push Not at hnot
  let S : Finset (TopBase q) := s.filter (fun w => g w ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨w, hw, hgw⟩ := hnot
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hgw⟩⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image S (fun w : TopBase q => wgt w.val) hS
  have heval : (∑ i ∈ s, g i * topCube (F := F) i.val w.val) = 0 := by
    have h := congrFun hsum w.val
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hsingle : (∑ i ∈ s, g i * topCube (F := F) i.val w.val) = g w := by
    calc
      (∑ i ∈ s, g i * topCube (F := F) i.val w.val) =
          g w * topCube (F := F) w.val w.val := by
        apply Finset.sum_eq_single w
        · intro i hi hiw
          by_cases hgi : g i = 0
          · rw [hgi, zero_mul]
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, hgi⟩
            have hwle : wgt w.val ≤ wgt i.val := hmin i hiS
            have hzero : topCube (F := F) i.val w.val = 0 := by
              by_contra hne
              have hiD : AllDescents i.val (topEdgeList q) :=
                allDescents_of_mem_topBases i.property
              have hinfo := cubeVec_support_wgt (topEdgeList q)
                (disjointEdges_topEdgeList q) i.val w.val hiD hne
              have heq : wgt i.val = wgt w.val := le_antisymm hinfo.1 hwle
              have hword : w.val = i.val := hinfo.2 heq.symm
              apply hiw
              apply Subtype.ext
              exact hword.symm
            rw [hzero, mul_zero]
        · intro hw
          exact (hw (Finset.mem_filter.mp hwS).1).elim
      _ = g w := by
        rw [topCube, cubeVec_base (topEdgeList q) (disjointEdges_topEdgeList q), mul_one]
  have hgzero : g w = 0 := hsingle ▸ heval
  exact (Finset.mem_filter.mp hwS).2 hgzero

lemma finrank_topCubeSpan :
    Module.finrank F (topCubeSpan F q) = Fintype.card (TopBase q) := by
  unfold topCubeSpan
  exact finrank_span_eq_card linearIndependent_topCube

/-- The standard top cubes span the whole low-marginal kernel. -/
lemma topCubeSpan_eq_lowMarginalSubmodule :
    topCubeSpan F q = lowMarginalSubmodule F q := by
  apply Submodule.eq_of_le_of_finrank_le topCubeSpan_le_lowMarginalSubmodule
  rw [finrank_topCubeSpan]
  exact finrank_lowMarginalSubmodule_le

/-- Every vector in the low-marginal kernel has a finite standard-slot
`topCube` expansion on the canonical triangular basis. -/
theorem exists_topExpansion_of_lowMarginalKernel
    {α : Equiv.Perm (Fin (2 * q)) → F} (hker : LowMarginalKernel α) :
    TopExpansion α (topBases q) := by
  have hmem : α ∈ topCubeSpan F q := by
    rw [topCubeSpan_eq_lowMarginalSubmodule]
    exact hker
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  refine ⟨fun w => c ⟨w.val, w.property⟩, ?_⟩
  exact hc.symm

/-- In an unordered pair with strictly descending orientations on both sides,
the two larger (left) labels agree. -/
lemma left_eq_of_pair_eq_of_lt {m : ℕ} {a b c d : Fin m}
    (hab : b < a) (hcd : d < c) (hpair : ({a, b} : Finset (Fin m)) = {c, d}) :
    a = c := by
  have ha : a ∈ ({c, d} : Finset (Fin m)) := by
    rw [← hpair]
    exact Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset (Fin m)) := by
    rw [← hpair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with hac | had
  · exact hac
  · rcases hb with hbc | hbd
    · have hca : c < a := by rwa [hbc] at hab
      have hac : a < c := by rwa [← had] at hcd
      exact (lt_asymm hac hca).elim
    · have hba : b = a := hbd.trans had.symm
      rw [hba] at hab
      exact (lt_irrefl _ hab).elim

/-- Once the larger labels agree, the smaller labels of the same unordered
pair also agree. -/
lemma right_eq_of_pair_eq_of_lt {m : ℕ} {a b c d : Fin m}
    (hab : b < a) (hpair : ({a, b} : Finset (Fin m)) = {c, d}) (hac : a = c) :
    b = d := by
  have hb : b ∈ ({c, d} : Finset (Fin m)) := by
    rw [← hpair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with hbc | hbd
  · have hba : b = a := hbc.trans hac.symm
    rw [hba] at hab
    exact (lt_irrefl _ hab).elim
  · exact hbd

/-- Ordered slot keys are injective on the all-descent triangular bases. -/
lemma eq_of_mem_topBases_of_slotKey_eq {w v : Equiv.Perm (Fin (2 * q))}
    (hw : w ∈ topBases q) (hv : v ∈ topBases q) (hkey : slotKey w = slotKey v) :
    w = v := by
  have hwd : ∀ i, w (topRight i) < w (topLeft i) := by
    intro i
    exact allDescents_of_mem_topBases hw (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hvd : ∀ i, v (topRight i) < v (topLeft i) := by
    intro i
    exact allDescents_of_mem_topBases hv (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  apply Equiv.ext
  intro p
  rcases (topSlots q).complete p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · apply left_eq_of_pair_eq_of_lt (hwd i) (hvd i)
    exact congrFun hkey i
  · have hleft : w (topLeft i) = v (topLeft i) :=
      left_eq_of_pair_eq_of_lt (hwd i) (hvd i) (congrFun hkey i)
    exact right_eq_of_pair_eq_of_lt (hwd i) (congrFun hkey i) hleft

/-- Middle connectivity for the entire top low-marginal stratum. -/
theorem middleConnected_of_lowMarginalKernel
    {α : Equiv.Perm (Fin (2 * q)) → F} (hker : LowMarginalKernel α) :
    MiddleConnected α q (q + 1) := by
  obtain ⟨a, hα⟩ := exists_topExpansion_of_lowMarginalKernel hker
  apply middleConnected_of_topExpansion hα
  intro w hw v hv hkey
  exact eq_of_mem_topBases_of_slotKey_eq hw hv hkey

/-- Canonical detected-set form of the top-stratum closure. -/
theorem middleConnected_of_not_detected_card_lt
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (h : ∀ U : Finset (Fin (2 * q)), U.card < q → ¬ Detected α U) :
    MiddleConnected α q (q + 1) := by
  apply middleConnected_of_lowMarginalKernel
  intro U hU σ
  by_contra hne
  exact h U hU ⟨σ, hne⟩

end Zpd.PaperM2.CubeFiltration
