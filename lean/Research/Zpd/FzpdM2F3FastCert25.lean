import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 29. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 29. -/
def extraData_25 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 2, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![1, 2, 1, 0], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_25 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_25 : Fin 18 → Fin 18 → Nat := ![![0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 1, 0, 0, 2, 1, 1, 2, 2, 2, 0, 2, 2, 0], ![1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 1, 1, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 1, 1, 0], ![0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 2, 2, 0], ![0, 1, 2, 0, 0, 1, 0, 2, 0, 2, 0, 1, 2, 0, 0, 2, 2, 0], ![1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 1, 0], ![0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 1, 0, 0, 2, 0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 2, 2, 0], ![0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_25 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 2, 2, 0, 1, 1, 0, 0], ![0, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 2, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 1, 1, 2, 1, 2, 2, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 2, 1, 0, 1, 1, 2, 1], ![0, 0, 2, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 1, 1, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1], ![0, 2, 1, 1, 2, 1, 0, 1, 0, 2, 0, 2, 0, 0, 1, 2, 0, 0], ![0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0], ![0, 2, 2, 0, 0, 2, 1, 2, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 2, 2, 0, 2, 1, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 0, 0, 2, 0, 0]]

/-- Compact certificate bundle for representative 29. -/
def cert_25 : CompactCert where
  αcode := ![0, 1, 1, 1, 2, 0]
  extraData := extraData_25
  rowSel := rowSel_25
  qTable := qTable_25
  leftTable := leftTable_25
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 29 are zeros of its form. -/
lemma extraZeroCheck_25 : extraZeroCheck cert_25.αcode cert_25.extraData = true := by rfl

/-- The selected quotient pairing of representative 29 matches `qTable`. -/
lemma quotCheck_25 : quotCheck cert_25.extraData cert_25.rowSel cert_25.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 29. -/
lemma leftCheck_25 : matrixLeftCheck3 cert_25.leftTable cert_25.qTable = true := by rfl

/-- Positivity of representative 29. -/
lemma positive_cert_25 : IsFZPD3 (αof cert_25.αcode) :=
  cert_25.isFZPD3 extraZeroCheck_25 quotCheck_25 leftCheck_25

#print axioms Zpd.FzpdM2.Char3Cert.cert_25
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_25
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_25
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_25
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_25

end Zpd.FzpdM2.Char3Cert
