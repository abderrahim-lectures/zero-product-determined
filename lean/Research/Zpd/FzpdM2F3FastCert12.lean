import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 13. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 13. -/
def extraData_12 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 2, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 2, 1, 0], ![1, 0, 0, 0], ![2, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 2, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_12 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_12 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1], ![0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 2, 1, 0, 0, 0, 0, 1, 1, 2, 1, 0, 0, 2, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0], ![0, 0, 1, 2, 0, 0, 1, 0, 2, 2, 1, 2, 2, 0, 1, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0, 1, 0], ![1, 0, 1, 2, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0], ![0, 0, 2, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 2, 1, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_12 : Fin 18 → Fin 18 → Nat := ![![0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], ![2, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 0], ![0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 2], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 2, 2, 1, 0, 1], ![0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1], ![1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1]]

/-- Compact certificate bundle for representative 13. -/
def cert_12 : CompactCert where
  αcode := ![0, 0, 1, 0, 2, 2]
  extraData := extraData_12
  rowSel := rowSel_12
  qTable := qTable_12
  leftTable := leftTable_12
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 13 are zeros of its form. -/
lemma extraZeroCheck_12 : extraZeroCheck cert_12.αcode cert_12.extraData = true := by rfl

/-- The selected quotient pairing of representative 13 matches `qTable`. -/
lemma quotCheck_12 : quotCheck cert_12.extraData cert_12.rowSel cert_12.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 13. -/
lemma leftCheck_12 : matrixLeftCheck3 cert_12.leftTable cert_12.qTable = true := by rfl

/-- Positivity of representative 13. -/
lemma positive_cert_12 : IsFZPD3 (αof cert_12.αcode) :=
  cert_12.isFZPD3 extraZeroCheck_12 quotCheck_12 leftCheck_12

#print axioms Zpd.FzpdM2.Char3Cert.cert_12
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_12
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_12
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_12
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_12

end Zpd.FzpdM2.Char3Cert
