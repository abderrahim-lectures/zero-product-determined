import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 5. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 5. -/
def extraData_5 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![1, 0, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 0, 1]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_5 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨19, by norm_num⟩, ⟨20, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_5 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 1, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 0, 0, 1, 0, 2, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0, 2, 2, 1, 0, 1, 0, 0, 1, 2, 2, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 1, 2, 1, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 0], ![0, 0, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 0], ![1, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0], ![0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 2, 0], ![1, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 1, 1, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0], ![0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 2, 2, 1, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_5 : Fin 18 → Fin 18 → Nat := ![![0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0], ![0, 2, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], ![0, 2, 0, 1, 2, 1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0], ![0, 1, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0], ![2, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 0, 1, 2, 2, 1, 0, 1, 2, 0, 0, 0, 1, 0, 1, 2, 1, 2], ![0, 1, 2, 1, 2, 0, 2, 1, 0, 0, 0, 2, 0, 1, 2, 0, 0, 0], ![0, 1, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 1, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 2, 1, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0], ![1, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0], ![0, 0, 0, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 2, 2, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1]]

/-- Compact certificate bundle for representative 5. -/
def cert_5 : CompactCert where
  αcode := ![0, 0, 0, 1, 1, 2]
  extraData := extraData_5
  rowSel := rowSel_5
  qTable := qTable_5
  leftTable := leftTable_5
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 3
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 5 are zeros of its form. -/
lemma extraZeroCheck_5 : extraZeroCheck cert_5.αcode cert_5.extraData = true := by rfl

/-- The selected quotient pairing of representative 5 matches `qTable`. -/
lemma quotCheck_5 : quotCheck cert_5.extraData cert_5.rowSel cert_5.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 5. -/
lemma leftCheck_5 : matrixLeftCheck3 cert_5.leftTable cert_5.qTable = true := by rfl

/-- Positivity of representative 5. -/
lemma positive_cert_5 : IsFZPD3 (αof cert_5.αcode) :=
  cert_5.isFZPD3 extraZeroCheck_5 quotCheck_5 leftCheck_5

#print axioms Zpd.FzpdM2.Char3Cert.cert_5
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_5
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_5
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_5
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_5

end Zpd.FzpdM2.Char3Cert
