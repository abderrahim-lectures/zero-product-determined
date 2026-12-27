import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 2. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 2. -/
def extraData_2 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![2, 1, 0, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_2 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨19, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_2 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 1, 2, 1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 2, 0, 1, 0, 0, 1, 1, 0, 2, 2, 2, 0, 0, 0, 2, 0], ![0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0], ![0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 0, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_2 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 2, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0]]

/-- Compact certificate bundle for representative 2. -/
def cert_2 : CompactCert where
  αcode := ![0, 0, 0, 0, 1, 2]
  extraData := extraData_2
  rowSel := rowSel_2
  qTable := qTable_2
  leftTable := leftTable_2
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 4
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 2 are zeros of its form. -/
lemma extraZeroCheck_2 : extraZeroCheck cert_2.αcode cert_2.extraData = true := by rfl

/-- The selected quotient pairing of representative 2 matches `qTable`. -/
lemma quotCheck_2 : quotCheck cert_2.extraData cert_2.rowSel cert_2.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 2. -/
lemma leftCheck_2 : matrixLeftCheck3 cert_2.leftTable cert_2.qTable = true := by rfl

/-- Positivity of representative 2. -/
lemma positive_cert_2 : IsFZPD3 (αof cert_2.αcode) :=
  cert_2.isFZPD3 extraZeroCheck_2 quotCheck_2 leftCheck_2

#print axioms Zpd.FzpdM2.Char3Cert.cert_2
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_2
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_2
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_2
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_2

end Zpd.FzpdM2.Char3Cert
