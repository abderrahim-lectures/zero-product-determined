import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 35. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 35. -/
def extraData_30 : Fin 18 → Trip3 := ![![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 0, 0], ![2, 1, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![2, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 1, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![2, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_30 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_30 : Fin 18 → Fin 18 → Nat := ![![0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 1, 2, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 0, 1, 0, 2, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 2, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0], ![0, 1, 0, 0, 0, 1, 1, 1, 2, 0, 1, 0, 1, 1, 1, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 1, 0, 1, 2, 1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 2, 1, 0, 1, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2], ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_30 : Fin 18 → Fin 18 → Nat := ![![2, 1, 0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 1, 0, 2, 0, 0, 2], ![2, 2, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2], ![1, 2, 2, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 2, 1, 0, 1], ![2, 1, 2, 1, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2], ![0, 2, 2, 1, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 1, 2, 0, 1, 2, 2, 2, 0, 2, 0, 0, 1, 2, 2, 1, 0, 2], ![2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 1, 0, 1, 0, 0, 2], ![0, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 2, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2], ![1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 0, 1, 0, 2]]

/-- Compact certificate bundle for representative 35. -/
def cert_30 : CompactCert where
  αcode := ![0, 1, 2, 0, 1, 1]
  extraData := extraData_30
  rowSel := rowSel_30
  qTable := qTable_30
  leftTable := leftTable_30
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 35 are zeros of its form. -/
lemma extraZeroCheck_30 : extraZeroCheck cert_30.αcode cert_30.extraData = true := by rfl

/-- The selected quotient pairing of representative 35 matches `qTable`. -/
lemma quotCheck_30 : quotCheck cert_30.extraData cert_30.rowSel cert_30.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 35. -/
lemma leftCheck_30 : matrixLeftCheck3 cert_30.leftTable cert_30.qTable = true := by rfl

/-- Positivity of representative 35. -/
lemma positive_cert_30 : IsFZPD3 (αof cert_30.αcode) :=
  cert_30.isFZPD3 extraZeroCheck_30 quotCheck_30 leftCheck_30

#print axioms Zpd.FzpdM2.Char3Cert.cert_30
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_30
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_30
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_30
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_30

end Zpd.FzpdM2.Char3Cert
