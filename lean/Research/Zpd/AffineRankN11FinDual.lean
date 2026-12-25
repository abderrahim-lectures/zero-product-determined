import Research.Zpd.AffineRankN11FinAnn

/-!
# Dual certificates for the 28-element rank-one span basis

This pure-Init module proves that `l0basis` is linearly independent in the
row-mask model via an explicit dual family `l0dual`, and that the 19
exceptional ordered pairs are pairwise distinct.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace N11Fin

theorem nat_beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun hh => h hh.symm
    rw [nat_beq_false_of_ne h, nat_beq_false_of_ne h']

def allFalseDot (w : Mat) (l : List Mat) : Bool :=
  l.all (fun b => (!(dotMat w b)))

theorem allFalseDot_spec {w : Mat} {l : List Mat}
    (h : allFalseDot w l = true) : ∀ b ∈ l, dotMat w b = false := by
  intro b hb
  have hb' := (List.all_eq_true.mp h) b hb
  exact not_true_eq_false hb'

def checkDotRow : Nat → Mat → List Mat → Bool
  | 0, _, [] => false
  | 0, w, b :: bs => dotMat w b && allFalseDot w bs
  | k+1, _, [] => false
  | k+1, w, b :: bs => (!(dotMat w b)) && checkDotRow k w bs

theorem checkDotRow_spec : ∀ (k : Nat) (w : Mat) (bs : List Mat),
    checkDotRow k w bs = true →
    ∀ (j : Nat) (hj : j < bs.length),
      dotMat w (bs[j]'hj) = Nat.beq j k := by
  intro k w bs
  induction bs generalizing k with
  | nil =>
      intro h j hj
      exact absurd hj (Nat.not_lt_zero j)
  | cons b bs ih =>
      intro h j hj
      cases k with
      | zero =>
          simp only [checkDotRow, Bool.and_eq_true_iff] at h
          rcases h with ⟨hdot, hfalse⟩
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, Nat.beq_refl]
              exact hdot
          | succ j =>
              simp only [List.getElem_cons_succ]
              have hj' : j < bs.length := by
                simp only [List.length_cons] at hj
                exact Nat.lt_of_succ_lt_succ hj
              have hf := allFalseDot_spec hfalse (bs[j]'hj')
                (List.getElem_mem hj')
              rw [hf]
              exact nat_beq_false_of_ne (Nat.succ_ne_zero j)
      | succ k =>
          simp only [checkDotRow, Bool.and_eq_true_iff] at h
          rcases h with ⟨hnotdot, hrest⟩
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero]
              have hf := not_true_eq_false hnotdot
              rw [hf]
              exact nat_beq_false_of_ne (fun hh => Nat.succ_ne_zero k hh.symm)
          | succ j =>
              simp only [List.getElem_cons_succ]
              have hj' : j < bs.length := by
                simp only [List.length_cons] at hj
                exact Nat.lt_of_succ_lt_succ hj
              have hih : dotMat w (bs[j]'hj') = Nat.beq j k := ih k hrest j hj'
              rw [hih, Nat.beq_succ_succ]

def checkDualAux : Nat → List Mat → List Mat → Bool
  | _, [], _ => true
  | i, w :: ws, bs => checkDotRow i w bs && checkDualAux (i+1) ws bs

def checkDualB (bs cs : List Mat) : Bool :=
  Nat.beq bs.length cs.length && checkDualAux 0 cs bs

theorem checkDualAux_spec : ∀ (i : Nat) (ws bs : List Mat),
    checkDualAux i ws bs = true →
    ∀ (j m : Nat) (hj : j < ws.length) (hm : m < bs.length),
      dotMat (ws[j]'hj) (bs[m]'hm) = Nat.beq (i+j) m := by
  intro i ws
  induction ws generalizing i with
  | nil => intro bs h j m hj; exact absurd hj (Nat.not_lt_zero j)
  | cons w ws ih =>
      intro bs h j m hj hm
      simp only [checkDualAux, Bool.and_eq_true_iff] at h
      rcases h with ⟨hrow, hrest⟩
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          have hd := checkDotRow_spec i w bs hrow m hm
          rw [hd, nat_beq_comm]
      | succ j =>
          simp only [List.getElem_cons_succ]
          have hj' : j < ws.length := by
            simp only [List.length_cons] at hj
            exact Nat.lt_of_succ_lt_succ hj
          have hd := ih (i+1) bs hrest j m hj' hm
          rw [hd]
          have harith : (i + (j + 1)) = (i + 1 + j) := by
            rw [Nat.add_assoc, Nat.add_comm 1 j]
          rw [harith]

theorem checkDualB_spec {bs cs : List Mat} (h : checkDualB bs cs = true) :
    ∃ hlen : bs.length = cs.length,
      ∀ (i j : Nat) (hi : i < bs.length) (hj : j < bs.length),
        dotMat (cs[i]'(hlen ▸ hi)) (bs[j]'hj) = Nat.beq i j := by
  simp only [checkDualB, Bool.and_eq_true_iff] at h
  rcases h with ⟨hlenBeq, haux⟩
  have hlen : bs.length = cs.length := Nat.eq_of_beq_eq_true hlenBeq
  refine ⟨hlen, ?_⟩
  intro i j hi hj
  have hi' : i < cs.length := hlen ▸ hi
  have hd := checkDualAux_spec 0 cs bs haux i j hi' hj
  rw [Nat.zero_add] at hd
  exact hd

theorem l0basis_dualCheck : checkDualB l0basis l0dual = true := by rfl

theorem l0basis_independent (m k : Nat) (hk : k < l0basis.length)
    (hzero : xorSel m l0basis = mzero) : m.testBit k = false := by
  rcases checkDualB_spec l0basis_dualCheck with ⟨hlen, hdual⟩
  exact dual_linearIndependent hlen hdual m k hk hzero




/-! ## Distinctness of the 19 exceptional pairs -/

/-- Boolean equality of pairs of naturals. -/
def pairEqB (p q : Nat × Nat) : Bool :=
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- Boolean simplicity check for a list of pairs. -/
def nodupPairsB : List (Nat × Nat) → Bool
  | [] => true
  | p :: l => l.all (fun q => !(pairEqB p q)) && nodupPairsB l

/-- Soundness of `nodupPairsB`. -/
theorem nodupPairsB_sound : ∀ l : List (Nat × Nat),
    nodupPairsB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | p :: l, h => by
      simp only [nodupPairsB, Bool.and_eq_true_iff] at h
      obtain ⟨hnot, hrest⟩ := h
      have hnotmem : p ∉ l := by
        intro hm
        have hq := (List.all_eq_true.mp hnot) p hm
        have heq : pairEqB p p = true := by
          simp only [pairEqB, Nat.beq_refl, Bool.and_true]
        rw [heq] at hq
        simp only [Bool.not_true] at hq
        exact absurd hq Bool.false_ne_true
      exact List.nodup_cons.mpr ⟨hnotmem, nodupPairsB_sound l hrest⟩

/-- The 19 exceptional pairs are pairwise distinct. -/
theorem exceptionPairs_nodup : exceptionPairs.Nodup :=
  nodupPairsB_sound exceptionPairs (by rfl)

/-! ## Distinctness and length of the 385 valid rank-one matrices -/

/-- The list of valid rank-one matrices has length 385. -/
theorem validMats_length : validMats.length = 385 := by
  rw [← validMats_eq, List.length_map, validUVList_length]

/-- The 385 valid rank-one matrices are pairwise distinct. -/
theorem validMats_nodup : validMats.Nodup :=
  nodupMatB_sound (by rfl)

end N11Fin
