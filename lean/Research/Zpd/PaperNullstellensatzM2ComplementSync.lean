import Research.Zpd.PaperNullstellensatzM2SynchronizedCommonWord
import Research.Zpd.PaperNullstellensatzM2ScalarCocycle

/-!
# P134: residual minimality in the synchronized complement case

The equality-case five-sets produced by `SynchronizedCommonWord` are not merely
residual-detected.  In the self-dual complement configuration, each such set
and its complement is minimal detected for both the source and the residual.
The proof uses the residual scalar classes and a finite cardinality argument;
no run-pattern enumeration or extra existence premise is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ComplementSync

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F]

/-- A five-set meeting each of two disjoint sets in two labels has only one
label outside their union.  Consequently it has no four-subset meeting each
of the disjoint sets in exactly one label. -/
lemma not_exists_four_subset_inter_one_of_disjoint_of_inter_two
    {A B V C : Finset (Fin 10)}
    (hAB : Disjoint A B) (hCV : C ⊆ V)
    (hCcard : C.card = 4) (hVcard : V.card = 5)
    (hVA : (V ∩ A).card = 2) (hVB : (V ∩ B).card = 2)
    (hCA : (C ∩ A).card = 1) (hCB : (C ∩ B).card = 1) : False := by
  have hdisjCA : Disjoint (C ∩ A) (C ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hxA).2
      (Finset.mem_inter.mp hxB).2
  have hdisjVA : Disjoint (V ∩ A) (V ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hxA).2
      (Finset.mem_inter.mp hxB).2
  have hCinter : (C ∩ (A ∪ B)).card = 2 := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjCA,
      hCA, hCB]
  have hVinter : (V ∩ (A ∪ B)).card = 4 := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjVA,
      hVA, hVB]
  have hCdiff : (C \ (A ∪ B)).card = 2 := by
    have hcard := Finset.card_sdiff_add_card_inter C (A ∪ B)
    rw [hCinter, hCcard] at hcard
    exact by omega
  have hVdiff : (V \ (A ∪ B)).card = 1 := by
    have hcard := Finset.card_sdiff_add_card_inter V (A ∪ B)
    rw [hVinter, hVcard] at hcard
    exact by omega
  have hdiffSub : C \ (A ∪ B) ⊆ V \ (A ∪ B) := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hCV (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hx).2⟩
  have hle := Finset.card_le_card hdiffSub
  rw [hCdiff, hVdiff] at hle
  exact (Nat.not_succ_le_self 1 hle)

/-- Residual detection plus the two cross-intersection certificates forces a
five-set to be minimal detected for both the residual and the source.

Indeed, a residual-minimal subset has size four or five.  In the four-case it
is source-minimal with scalar different from `lamA`, so unequal-scalar short
links force intersection one with both `A` and `B`, contrary to the preceding
finite cardinality lemma. -/
theorem minimalDetected_residual_and_source_of_cross_inter_two
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B V : Finset (Fin 10)} {lamA : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hAcard : A.card = 4) (hBcard : B.card = 4)
    (hAB : Disjoint A B)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hVcard : V.card = 5)
    (hVres : Detected (residual α β lamA) V)
    (hVA : (V ∩ A).card = 2) (hVB : (V ∩ B).card = 2) :
    MinimalDetected (residual α β lamA) V ∧ MinimalDetected α V := by
  obtain ⟨C, hCV, hCmin⟩ := exists_minimalDetected_subset hVres
  have hPres : PartitionProp α (residual α β lamA) 7 :=
    Zpd.PaperM2.PartitionKernel.partitionProp_residual hP lamA
  have hKres : LowMarginKernel (residual α β lamA) 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hPres hK
  obtain ⟨hClower, hCupper⟩ := card_bounds_of_lowMarginKernel_four hKres hCmin
  have hCVcard : C.card ≤ 5 := by
    have hle := Finset.card_le_card hCV
    rw [hVcard] at hle
    exact hle
  have hCcard : C.card = 5 := by
    by_contra hne
    have hCfour : C.card = 4 := by omega
    have hCallowed : C.card < 7 := by rw [hCfour]; exact of_decide_eq_true rfl
    have hCminα : MinimalDetected α C :=
      Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hPres hCallowed hCmin
    obtain ⟨lamC, hC⟩ := hP C hCallowed
    have hCne : lamC ≠ lamA :=
      (detected_residual_iff_scalar_ne hCminα.1 hC).mp hCmin.1
    have hCAnot : ¬ NearOrDisjoint C A := by
      intro hnear
      exact hCne (scalar_eq_of_shortLink hP hK hCminα hAmin hnear hC hA)
    have hCBnot : ¬ NearOrDisjoint C B := by
      intro hnear
      exact hCne (scalar_eq_of_shortLink hP hK hCminα hBmin hnear hC hB)
    have hCA : (C ∩ A).card = 1 :=
      card_inter_eq_one_of_not_nearOrDisjoint hCfour hAcard hCAnot
    have hCB : (C ∩ B).card = 1 :=
      card_inter_eq_one_of_not_nearOrDisjoint hCfour hBcard hCBnot
    exact not_exists_four_subset_inter_one_of_disjoint_of_inter_two
      hAB hCV hCfour hVcard hVA hVB hCA hCB
  have hCeq : C = V := by
    apply Finset.eq_of_subset_of_card_le hCV
    rw [hCcard, hVcard]
  rw [hCeq] at hCmin
  have hVallowed : V.card < 7 := by rw [hVcard]; exact of_decide_eq_true rfl
  exact ⟨hCmin,
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hPres hVallowed hCmin⟩

/-- The complement carries the same double-minimality conclusion. -/
theorem minimalDetected_residual_source_and_compl_of_cross_inter_two
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B V : Finset (Fin 10)} {lamA : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hAcard : A.card = 4) (hBcard : B.card = 4)
    (hAB : Disjoint A B)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hVcard : V.card = 5)
    (hVres : Detected (residual α β lamA) V)
    (hVA : (V ∩ A).card = 2) (hVB : (V ∩ B).card = 2) :
    MinimalDetected (residual α β lamA) V ∧ MinimalDetected α V ∧
      MinimalDetected (residual α β lamA) Vᶜ ∧ MinimalDetected α Vᶜ := by
  obtain ⟨hVminRes, hVminα⟩ := minimalDetected_residual_and_source_of_cross_inter_two
    hP hK hAmin hBmin hAcard hBcard hAB hA hB hVcard hVres hVA hVB
  have hVCres : Detected (residual α β lamA) Vᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hVminRes
  have hVCcard : Vᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hVcard]
  have hVCA : (Vᶜ ∩ A).card = 2 := by
    have hsplit := Finset.card_sdiff_add_card_inter A V
    rw [Finset.sdiff_eq_inter_compl, hAcard] at hsplit
    have hAV : (A ∩ V).card = 2 := by rw [Finset.inter_comm]; exact hVA
    rw [hAV] at hsplit
    have hAC : (A ∩ Vᶜ).card = 2 := by omega
    rw [Finset.inter_comm] at hAC
    exact hAC
  have hVCB : (Vᶜ ∩ B).card = 2 := by
    have hsplit := Finset.card_sdiff_add_card_inter B V
    rw [Finset.sdiff_eq_inter_compl, hBcard] at hsplit
    have hBV : (B ∩ V).card = 2 := by rw [Finset.inter_comm]; exact hVB
    rw [hBV] at hsplit
    have hBC : (B ∩ Vᶜ).card = 2 := by omega
    rw [Finset.inter_comm] at hBC
    exact hBC
  obtain ⟨hVCminRes, hVCminα⟩ := minimalDetected_residual_and_source_of_cross_inter_two
    hP hK hAmin hBmin hAcard hBcard hAB hA hB hVCcard hVCres hVCA hVCB
  exact ⟨hVminRes, hVminα, hVCminRes, hVCminα⟩

/-- Any residual-detected five-set is either double-minimal or contains a
source/residual-minimal four-set whose original local scalar differs from the
scalar used to form the residual. -/
theorem minimalDetected_residual_source_or_exists_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {V : Finset (Fin 10)} {lamA : F} (hVcard : V.card = 5)
    (hVres : Detected (residual α β lamA) V) :
    (MinimalDetected (residual α β lamA) V ∧ MinimalDetected α V) ∨
      ∃ (C : Finset (Fin 10)) (lamC : F), C ⊆ V ∧ C.card = 4 ∧
        MinimalDetected (residual α β lamA) C ∧ MinimalDetected α C ∧
        lamC ≠ lamA ∧ ∀ σ, partSum β C σ = lamC * partSum α C σ := by
  obtain ⟨C, hCV, hCmin⟩ := exists_minimalDetected_subset hVres
  have hPres : PartitionProp α (residual α β lamA) 7 :=
    Zpd.PaperM2.PartitionKernel.partitionProp_residual hP lamA
  have hKres : LowMarginKernel (residual α β lamA) 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hPres hK
  obtain ⟨hClower, hCupper⟩ := card_bounds_of_lowMarginKernel_four hKres hCmin
  by_cases hCfour : C.card = 4
  · have hCallowed : C.card < 7 := by rw [hCfour]; exact of_decide_eq_true rfl
    have hCminα : MinimalDetected α C :=
      Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hPres hCallowed hCmin
    obtain ⟨lamC, hC⟩ := hP C hCallowed
    have hCne : lamC ≠ lamA :=
      (detected_residual_iff_scalar_ne hCminα.1 hC).mp hCmin.1
    exact Or.inr ⟨C, lamC, hCV, hCfour, hCmin, hCminα, hCne, hC⟩
  · left
    have hCVcard : C.card ≤ 5 := by
      have hle := Finset.card_le_card hCV
      rw [hVcard] at hle
      exact hle
    have hCcard : C.card = 5 := by omega
    have hCeq : C = V := by
      apply Finset.eq_of_subset_of_card_le hCV
      rw [hCcard, hVcard]
    rw [hCeq] at hCmin
    have hVallowed : V.card < 7 := by rw [hVcard]; exact of_decide_eq_true rfl
    exact ⟨hCmin,
      Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hPres hVallowed hCmin⟩

/-- If a residual-detected five-set is already source-minimal and has scalar
different from `lamA`, then its intersection with a disjoint-scalar minimal
four-set cannot be one.  The complementary five-set would otherwise meet the
four-set in three labels and force the scalars to agree. -/
lemma not_card_inter_eq_one_of_minimal_five_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7)
    {B V : Finset (Fin 10)} {lamA lamV : F}
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamV ≠ lamA) : (B ∩ V).card ≠ 1 := by
  intro hBV
  have hVCdet : Detected α Vᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hVmin
  have hVCcard : Vᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hVcard]
  obtain ⟨lamVC, hVC⟩ := hP Vᶜ (by rw [hVCcard]; exact of_decide_eq_true rfl)
  have hVlamVC : lamV = lamVC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected
      hVmin.1 (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hVmin)
      hV hVC
  have hBVC : (B ∩ Vᶜ).card = 3 := by
    have hsplit := Finset.card_sdiff_add_card_inter B V
    rw [Finset.sdiff_eq_inter_compl, hBcard, hBV] at hsplit
    exact by omega
  have hlarge : B.card < (B ∩ Vᶜ).card + 2 := by
    rw [hBcard, hBVC]
    exact of_decide_eq_true rfl
  have heq : lamA = lamVC :=
    Zpd.PaperM2.EvenBoundary.scalar_eq_of_inter_card_lt_even
      (q := 5) hP hBmin.1 hVCdet hB hVC hVCcard hlarge
  exact hne (hVlamVC.trans heq.symm)

/-- **Self-dual common-word reduction.**  The two equality-case five-sets
either yield a new source-minimal four-set outside the `lamA` scalar class, or
else each five-set and its complement is minimal detected for both the source
and the residual. -/
theorem nonzero_four_or_double_minimal_of_common_word_data
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B VA VB : Finset (Fin 10)} {lamA lamVA lamVB : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hAcard : A.card = 4) (hBcard : B.card = 4)
    (hAB : Disjoint A B)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hVAcard : VA.card = 5) (hVBcard : VB.card = 5)
    (hVAres : Detected (residual α β lamA) VA)
    (hVBres : Detected (residual α β lamA) VB)
    (hVA : ∀ σ, partSum β VA σ = lamVA * partSum α VA σ)
    (hVB : ∀ σ, partSum β VB σ = lamVB * partSum α VB σ)
    (hVAne : lamVA ≠ lamA) (hVBne : lamVB ≠ lamA)
    (hAVA : (A ∩ VA).card = 2) (hBVB : (B ∩ VB).card = 2)
    (hBVA : (B ∩ VA).card = 1 ∨ (B ∩ VA).card = 2)
    (hAVB : (A ∩ VB).card = 1 ∨ (A ∩ VB).card = 2) :
    (∃ (C : Finset (Fin 10)) (lamC : F), MinimalDetected α C ∧ C.card = 4 ∧
        lamC ≠ lamA ∧ ∀ σ, partSum β C σ = lamC * partSum α C σ) ∨
      (MinimalDetected (residual α β lamA) VA ∧ MinimalDetected α VA ∧
        MinimalDetected (residual α β lamA) VAᶜ ∧ MinimalDetected α VAᶜ ∧
        MinimalDetected (residual α β lamA) VB ∧ MinimalDetected α VB ∧
        MinimalDetected (residual α β lamA) VBᶜ ∧ MinimalDetected α VBᶜ) := by
  have hVAA : (VA ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hAVA
  have hVBB : (VB ∩ B).card = 2 := by rw [Finset.inter_comm]; exact hBVB
  rcases minimalDetected_residual_source_or_exists_four hP hK hVAcard hVAres with
    hVAmin | ⟨C, lamC, hCV, hCcard, hCminRes, hCminα, hCne, hC⟩
  · have hBVAone : (B ∩ VA).card ≠ 1 := not_card_inter_eq_one_of_minimal_five_of_scalar_ne
      hP hBmin hBcard hVAmin.2 hVAcard hB hVA hVAne
    have hBVAtwo : (B ∩ VA).card = 2 := hBVA.resolve_left hBVAone
    have hVBAA : (VA ∩ B).card = 2 := by rw [Finset.inter_comm]; exact hBVAtwo
    have hVAfull := minimalDetected_residual_source_and_compl_of_cross_inter_two
      hP hK hAmin hBmin hAcard hBcard hAB hA hB hVAcard hVAres hVAA hVBAA
    rcases minimalDetected_residual_source_or_exists_four hP hK hVBcard hVBres with
      hVBmin | ⟨C, lamC, hCV, hCcard, hCminRes, hCminα, hCne, hC⟩
    · have hAVBone : (A ∩ VB).card ≠ 1 := not_card_inter_eq_one_of_minimal_five_of_scalar_ne
        hP hAmin hAcard hVBmin.2 hVBcard hA hVB hVBne
      have hAVBtwo : (A ∩ VB).card = 2 := hAVB.resolve_left hAVBone
      have hVBAA : (VB ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hAVBtwo
      have hVBfull := minimalDetected_residual_source_and_compl_of_cross_inter_two
        hP hK hAmin hBmin hAcard hBcard hAB hA hB hVBcard hVBres hVBAA hVBB
      exact Or.inr ⟨hVAfull.1, hVAfull.2.1, hVAfull.2.2.1, hVAfull.2.2.2,
        hVBfull.1, hVBfull.2.1, hVBfull.2.2.1, hVBfull.2.2.2⟩
    · exact Or.inl ⟨C, lamC, hCminα, hCcard, hCne, hC⟩
  · exact Or.inl ⟨C, lamC, hCminα, hCcard, hCne, hC⟩

/-- Two double-minimal five-sets either synchronize or meet in two or three
labels.  Intersection zero, four, or five is a direct short link;
intersection one becomes intersection four after complementing the left set. -/
lemma scalar_eq_or_card_inter_two_three_of_double_minimal_five
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {V Z : Finset (Fin 10)} {lamV lamZ : F}
    (hVmin : MinimalDetected α V) (hZmin : MinimalDetected α Z)
    (hVCmin : MinimalDetected α Vᶜ)
    (hVcard : V.card = 5) (hZcard : Z.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ)
    (hVC : ∀ σ, partSum β Vᶜ σ = lamV * partSum α Vᶜ σ) :
    lamV = lamZ ∨ (V ∩ Z).card = 2 ∨ (V ∩ Z).card = 3 := by
  by_cases heq : lamV = lamZ
  · exact Or.inl heq
  have hnear : ¬ NearOrDisjoint V Z := by
    intro hlink
    exact heq (scalar_eq_of_shortLink hP hK hVmin hZmin hlink hV hZ)
  have hnotdisj : ¬ Disjoint V Z := by
    intro hdisj
    exact hnear (Or.inl hdisj)
  have hinterPos : 0 < (V ∩ Z).card := by
    apply Finset.card_pos.mpr
    by_contra hempty
    exact hnotdisj (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hempty))
  have hunionGt : 6 < (V ∪ Z).card := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hnear (Or.inr hle)
  have hcard := Finset.card_union_add_card_inter V Z
  rw [hVcard, hZcard] at hcard
  by_cases hone : (V ∩ Z).card = 1
  · have hZV : (Z ∩ V).card = 1 := by rw [Finset.inter_comm]; exact hone
    have hsplit := Finset.card_sdiff_add_card_inter Z V
    rw [Finset.sdiff_eq_inter_compl, hZcard, hZV] at hsplit
    have hZVC : (Z ∩ Vᶜ).card = 4 := by omega
    have hVCZ : (Vᶜ ∩ Z).card = 4 := by rw [Finset.inter_comm]; exact hZVC
    have hVCcard : Vᶜ.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin, hVcard]
    have hClink : NearOrDisjoint Vᶜ Z := by
      apply Or.inr
      have hcc := Finset.card_union_add_card_inter Vᶜ Z
      rw [hVCcard, hZcard, hVCZ] at hcc
      exact by omega
    exact (heq (scalar_eq_of_shortLink hP hK hVCmin hZmin hClink hVC hZ)).elim
  · have hfinal : (V ∩ Z).card = 2 ∨ (V ∩ Z).card = 3 := by omega
    exact Or.inr hfinal

/-- **P134 self-dual complement synchronization reduction.**  Starting from
the actual `B.card = 4`, `W.card = 5` complement-bridge hypotheses, either a
new source-minimal four-set has scalar outside the `lamA` class, or the two
common-word five-sets and their complements are source/residual-minimal and
all requested scalar comparisons reduce to exact intersection-two/three
alternatives. -/
theorem complement_four_five_nonzero_four_or_scalar_dichotomy
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B W : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hBmin : MinimalDetected α B) (hWmin : MinimalDetected α W)
    (hAcard : A.card = 4) (hTcard : T.card = 5) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ) (hWC : W ⊆ Tᶜ) (hWcard : W.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hW : ∀ σ, partSum β W σ = lamT * partSum α W σ)
    (hne : lamA ≠ lamT) :
    (∃ (C : Finset (Fin 10)) (lamC : F), MinimalDetected α C ∧ C.card = 4 ∧
        lamC ≠ lamA ∧ ∀ σ, partSum β C σ = lamC * partSum α C σ) ∨
      ∃ (VA VB : Finset (Fin 10)) (lamVA lamVB : F),
        VA.card = 5 ∧ VB.card = 5 ∧
        MinimalDetected (residual α β lamA) VA ∧ MinimalDetected α VA ∧
        MinimalDetected (residual α β lamA) VAᶜ ∧ MinimalDetected α VAᶜ ∧
        MinimalDetected (residual α β lamA) VB ∧ MinimalDetected α VB ∧
        MinimalDetected (residual α β lamA) VBᶜ ∧ MinimalDetected α VBᶜ ∧
        (∀ σ, partSum β VA σ = lamVA * partSum α VA σ) ∧ lamVA ≠ lamA ∧
        (∀ σ, partSum β VB σ = lamVB * partSum α VB σ) ∧ lamVB ≠ lamA ∧
        (lamVA = lamVB ∨ (VA ∩ VB).card = 2 ∨ (VA ∩ VB).card = 3) ∧
        (lamVA = lamT ∨ (VA ∩ T).card = 2 ∨ (VA ∩ T).card = 3) ∧
        (lamVB = lamT ∨ (VB ∩ T).card = 2 ∨ (VB ∩ T).card = 3) := by
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact (Finset.mem_compl.mp (hBC hxB)) hxA
  obtain ⟨σ, UA, VA, UB, VB, lamVA, lamVB, hασ, hres, hWeq,
    hTisol, hWisol, hend, hArun, hAodd, hBrun, hBodd,
    hAUA, hUAisol, hUAcard, hVAUA, hVAcard, hVAdet, hVAres, hVA, hVAne,
    hUAunion, hAVA, hBUB, hUBisol, hUBcard, hVBUB, hVBcard, hVBdet, hVBres,
    hVB, hVBne, hUBunion, hBVB, hcrossA, hcrossB⟩ :=
    Zpd.PaperM2.SynchronizedCommonWord.exists_common_word_two_middle_reduction_of_complement_four_five
      hP hAmin hTmin hBmin hAcard hTcard hBcard hWC hWcard hA hT hB rfl hne
  rcases nonzero_four_or_double_minimal_of_common_word_data hP hK hAmin hBmin
    hAcard hBcard hAB hA hB hVAcard hVBcard hVAres hVBres hVA hVB hVAne hVBne
    hAVA hBVB hcrossA hcrossB with hnew | hdouble
  · exact Or.inl hnew
  · rcases hdouble with ⟨hVAminRes, hVAmin, hVACminRes, hVACmin,
      hVBminRes, hVBmin, hVBCminRes, hVBCmin⟩
    have hVACcard : VAᶜ.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin, hVAcard]
    have hVBCcard : VBᶜ.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin, hVBcard]
    obtain ⟨lamVAC, hVAC0⟩ := hP VAᶜ (by rw [hVACcard]; exact of_decide_eq_true rfl)
    obtain ⟨lamVBC, hVBC0⟩ := hP VBᶜ (by rw [hVBCcard]; exact of_decide_eq_true rfl)
    have hVAeqC : lamVA = lamVAC :=
      Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected hVAmin.1
        (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hVAmin)
        hVA hVAC0
    have hVBeqC : lamVB = lamVBC :=
      Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected hVBmin.1
        (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hVBmin)
        hVB hVBC0
    have hVAC : ∀ τ, partSum β VAᶜ τ = lamVA * partSum α VAᶜ τ := by
      intro τ
      rw [hVAC0 τ, ← hVAeqC]
    have hVBC : ∀ τ, partSum β VBᶜ τ = lamVB * partSum α VBᶜ τ := by
      intro τ
      rw [hVBC0 τ, ← hVBeqC]
    have hTCmin : MinimalDetected α Tᶜ := by rw [← hWeq]; exact hWmin
    have hTC : ∀ τ, partSum β Tᶜ τ = lamT * partSum α Tᶜ τ := by
      intro τ
      rw [← hWeq]
      exact hW τ
    have hVAVB := scalar_eq_or_card_inter_two_three_of_double_minimal_five
      hP hK hVAmin hVBmin hVACmin hVAcard hVBcard hVA hVB hVAC
    have hVAT := scalar_eq_or_card_inter_two_three_of_double_minimal_five
      hP hK hVAmin hTmin hVACmin hVAcard hTcard hVA hT hVAC
    have hVBT := scalar_eq_or_card_inter_two_three_of_double_minimal_five
      hP hK hVBmin hTmin hVBCmin hVBcard hTcard hVB hT hVBC
    exact Or.inr ⟨VA, VB, lamVA, lamVB, hVAcard, hVBcard,
      hVAminRes, hVAmin, hVACminRes, hVACmin,
      hVBminRes, hVBmin, hVBCminRes, hVBCmin, hVA, hVAne, hVB, hVBne,
      hVAVB, hVAT, hVBT⟩

/-- Strong scalar form of the self-dual complement reduction.  Outside the
new-four-set branch, residual top-stratum connectivity identifies both new
scalars with `lamT`. -/
theorem complement_four_five_nonzero_four_or_synchronized
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B W : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hBmin : MinimalDetected α B) (hWmin : MinimalDetected α W)
    (hAcard : A.card = 4) (hTcard : T.card = 5) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ) (hWC : W ⊆ Tᶜ) (hWcard : W.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hW : ∀ σ, partSum β W σ = lamT * partSum α W σ)
    (hne : lamA ≠ lamT) :
    (∃ (C : Finset (Fin 10)) (lamC : F), MinimalDetected α C ∧ C.card = 4 ∧
        lamC ≠ lamA ∧ ∀ σ, partSum β C σ = lamC * partSum α C σ) ∨
      ∃ (VA VB : Finset (Fin 10)),
        MinimalDetected (residual α β lamA) VA ∧ MinimalDetected α VA ∧
        MinimalDetected (residual α β lamA) VAᶜ ∧ MinimalDetected α VAᶜ ∧
        MinimalDetected (residual α β lamA) VB ∧ MinimalDetected α VB ∧
        MinimalDetected (residual α β lamA) VBᶜ ∧ MinimalDetected α VBᶜ ∧
        (∀ σ, partSum β VA σ = lamT * partSum α VA σ) ∧
        (∀ σ, partSum β VB σ = lamT * partSum α VB σ) := by
  rcases complement_four_five_nonzero_four_or_scalar_dichotomy hP hK hAmin hTmin
    hBmin hWmin hAcard hTcard hBcard hBC hWC hWcard hA hT hB hW hne with
    hnew | ⟨VA, VB, lamVA, lamVB, hVAcard, hVBcard,
      hVAminRes, hVAmin, hVACminRes, hVACmin,
      hVBminRes, hVBmin, hVBCminRes, hVBCmin, hVA, hVAne, hVB, hVBne,
      hVAVB, hVAT, hVBT⟩
  · exact Or.inl hnew
  · by_cases hno : ∀ C : Finset (Fin 10),
      MinimalDetected (residual α β lamA) C → C.card ≠ 4
    · have hPres : PartitionProp α (residual α β lamA) 7 :=
        Zpd.PaperM2.PartitionKernel.partitionProp_residual hP lamA
      have hKres : LowMarginKernel (residual α β lamA) 4 :=
        Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hPres hK
      have hsmall : ∀ U : Finset (Fin 10), U.card < 5 →
          ¬ Detected (residual α β lamA) U := by
        intro U hUcard hUdet
        obtain ⟨C, hCU, hCmin⟩ := exists_minimalDetected_subset hUdet
        obtain ⟨hClower, hCupper⟩ := card_bounds_of_lowMarginKernel_four hKres hCmin
        have hClt : C.card < 5 := lt_of_le_of_lt (Finset.card_le_card hCU) hUcard
        have hCnotSmall : ¬ C.card < 4 := by
          intro hCsmall
          obtain ⟨τ, hτ⟩ := hCmin.1
          exact hτ (hKres C hCsmall τ)
        have hCfour : C.card = 4 := by omega
        exact hno C hCmin hCfour
      have hconn : MiddleConnected (residual α β lamA) 5 6 :=
        Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt
          (q := 5) (α := residual α β lamA) hsmall
      have hTres : Detected (residual α β lamA) T :=
        (detected_residual_iff_scalar_ne hTmin.1 hT).mpr hne.symm
      have hTshift : ∀ σ, partSum (residual α β lamA) T σ =
          (lamT - lamA) * partSum α T σ := by
        intro σ
        rw [partSum_residual, hT σ, ← sub_mul]
      have hVAshift : ∀ σ, partSum (residual α β lamA) VA σ =
          (lamVA - lamA) * partSum α VA σ := by
        intro σ
        rw [partSum_residual, hVA σ, ← sub_mul]
      have hVBshift : ∀ σ, partSum (residual α β lamA) VB σ =
          (lamVB - lamA) * partSum α VB σ := by
        intro σ
        rw [partSum_residual, hVB σ, ← sub_mul]
      have hATshift : lamT - lamA = lamVA - lamA :=
        Zpd.PaperM2.ScalarCocycle.lam_eq_of_targetMiddleConnected hPres
          (of_decide_eq_true rfl) (of_decide_eq_true rfl) hconn hTcard hVAcard
          hTres hVAminRes.1 hTshift hVAshift
      have hBTshift : lamT - lamA = lamVB - lamA :=
        Zpd.PaperM2.ScalarCocycle.lam_eq_of_targetMiddleConnected hPres
          (of_decide_eq_true rfl) (of_decide_eq_true rfl) hconn hTcard hVBcard
          hTres hVBminRes.1 hTshift hVBshift
      have hAT : lamVA = lamT := by
        calc
          lamVA = (lamVA - lamA) + lamA := by ring
          _ = (lamT - lamA) + lamA := by rw [← hATshift]
          _ = lamT := by ring
      have hBT : lamVB = lamT := by
        calc
          lamVB = (lamVB - lamA) + lamA := by ring
          _ = (lamT - lamA) + lamA := by rw [← hBTshift]
          _ = lamT := by ring
      subst lamVA
      subst lamVB
      exact Or.inr ⟨VA, VB, hVAminRes, hVAmin, hVACminRes, hVACmin,
        hVBminRes, hVBmin, hVBCminRes, hVBCmin, hVA, hVB⟩
    · push Not at hno
      obtain ⟨C, hCmin, hCfour⟩ := hno
      have hCallowed : C.card < 7 := by rw [hCfour]; exact of_decide_eq_true rfl
      have hPres : PartitionProp α (residual α β lamA) 7 :=
        Zpd.PaperM2.PartitionKernel.partitionProp_residual hP lamA
      have hCminα : MinimalDetected α C :=
        Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hPres hCallowed hCmin
      obtain ⟨lamC, hC⟩ := hP C hCallowed
      have hCne : lamC ≠ lamA :=
        (detected_residual_iff_scalar_ne hCminα.1 hC).mp hCmin.1
      exact Or.inl ⟨C, lamC, hCminα, hCfour, hCne, hC⟩

end Zpd.PaperM2.ComplementSync
