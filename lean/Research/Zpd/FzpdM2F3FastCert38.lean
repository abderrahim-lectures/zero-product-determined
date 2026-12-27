import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 46. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 46. -/
def extraData_38 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![2, 2, 1, 1], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 1, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 1, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 0, 1, 1], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_38 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_38 : Fin 18 → Fin 18 → Nat := ![![0, 2, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 2, 0, 0, 2, 0, 1, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0], ![0, 2, 0, 0, 2, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 1, 2, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0], ![0, 1, 1, 0, 0, 0, 2, 1, 2, 1, 1, 1, 0, 0, 0, 2, 1, 0], ![1, 2, 0, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 2, 2, 0, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 2, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0], ![0, 1, 0, 1, 2, 2, 2, 1, 2, 1, 1, 0, 0, 2, 0, 2, 1, 0], ![0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_38 : Fin 18 → Fin 18 → Nat := ![![1, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 1, 0, 0], ![0, 2, 1, 1, 1, 2, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 2, 0, 0, 2, 0, 0, 0, 2, 0, 1, 2, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 1, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 0, 1, 1, 2, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 0, 0], ![0, 2, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![2, 2, 2, 1, 0, 1, 2, 1, 0, 1, 1, 0, 2, 2, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0], ![2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 2, 0, 1]]

/-- Compact certificate bundle for representative 46. -/
def cert_38 : CompactCert where
  αcode := ![1, 1, 1, 2, 2, 1]
  extraData := extraData_38
  rowSel := rowSel_38
  qTable := qTable_38
  leftTable := leftTable_38
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 0
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 46 are zeros of its form. -/
lemma extraZeroCheck_38 : extraZeroCheck cert_38.αcode cert_38.extraData = true := by rfl

/-- The selected quotient pairing of representative 46 matches `qTable`. -/
lemma quotCheck_38 : quotCheck cert_38.extraData cert_38.rowSel cert_38.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 46. -/
lemma leftCheck_38 : matrixLeftCheck3 cert_38.leftTable cert_38.qTable = true := by rfl

/-- Positivity of representative 46. -/
lemma positive_cert_38 : IsFZPD3 (αof cert_38.αcode) :=
  cert_38.isFZPD3 extraZeroCheck_38 quotCheck_38 leftCheck_38

#print axioms Zpd.FzpdM2.Char3Cert.cert_38
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_38
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_38
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_38
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_38

end Zpd.FzpdM2.Char3Cert
