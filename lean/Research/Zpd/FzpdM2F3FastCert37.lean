import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 45. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 45. -/
def extraData_37 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![1, 2, 2, 1], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 2, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![2, 1, 1, 0], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![1, 1, 1, 0], ![0, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_37 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_37 : Fin 18 → Fin 18 → Nat := ![![0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2, 2, 0, 1], ![0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 0, 2, 1, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0], ![0, 1, 0, 0, 1, 0, 1, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 2, 0, 0], ![0, 2, 2, 0, 0, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 2, 2, 2, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0], ![1, 2, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 1, 1, 2, 2, 1, 2, 0, 0, 0, 2, 0, 1, 1, 2, 2], ![0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_37 : Fin 18 → Fin 18 → Nat := ![![0, 1, 0, 2, 1, 1, 0, 0, 2, 2, 0, 1, 0, 0, 2, 2, 0, 0], ![0, 2, 0, 1, 2, 2, 0, 1, 1, 1, 0, 0, 0, 0, 1, 2, 0, 0], ![0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 1, 1, 2, 1, 0, 1, 0, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1], ![0, 2, 0, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 1, 1, 1, 0], ![0, 0, 2, 2, 1, 1, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 1, 0], ![0, 0, 0, 1, 0, 2, 0, 1, 2, 2, 2, 0, 1, 0, 2, 0, 1, 0], ![0, 2, 2, 0, 0, 2, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 0, 1, 0, 2, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0]]

/-- Compact certificate bundle for representative 45. -/
def cert_37 : CompactCert where
  αcode := ![1, 1, 1, 1, 2, 2]
  extraData := extraData_37
  rowSel := rowSel_37
  qTable := qTable_37
  leftTable := leftTable_37
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 0
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 45 are zeros of its form. -/
lemma extraZeroCheck_37 : extraZeroCheck cert_37.αcode cert_37.extraData = true := by rfl

/-- The selected quotient pairing of representative 45 matches `qTable`. -/
lemma quotCheck_37 : quotCheck cert_37.extraData cert_37.rowSel cert_37.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 45. -/
lemma leftCheck_37 : matrixLeftCheck3 cert_37.leftTable cert_37.qTable = true := by rfl

/-- Positivity of representative 45. -/
lemma positive_cert_37 : IsFZPD3 (αof cert_37.αcode) :=
  cert_37.isFZPD3 extraZeroCheck_37 quotCheck_37 leftCheck_37

#print axioms Zpd.FzpdM2.Char3Cert.cert_37
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_37
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_37
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_37
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_37

end Zpd.FzpdM2.Char3Cert
