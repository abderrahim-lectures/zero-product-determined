import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 48. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 48. -/
def extraData_40 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 2, 1, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 1, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 0, 1, 1], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_40 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨20, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_40 : Fin 18 → Fin 18 → Nat := ![![1, 0, 2, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 0, 2, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0], ![2, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_40 : Fin 18 → Fin 18 → Nat := ![![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 2], ![0, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 2, 2, 0, 1, 0, 2], ![0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], ![0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0], ![0, 0, 2, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![2, 1, 1, 1, 0, 1, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2], ![0, 2, 2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0], ![2, 0, 0, 1, 0, 0, 0, 2, 2, 0, 2, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2]]

/-- Compact certificate bundle for representative 48. -/
def cert_40 : CompactCert where
  αcode := ![1, 1, 2, 1, 2, 1]
  extraData := extraData_40
  rowSel := rowSel_40
  qTable := qTable_40
  leftTable := leftTable_40
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 0
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 48 are zeros of its form. -/
lemma extraZeroCheck_40 : extraZeroCheck cert_40.αcode cert_40.extraData = true := by rfl

/-- The selected quotient pairing of representative 48 matches `qTable`. -/
lemma quotCheck_40 : quotCheck cert_40.extraData cert_40.rowSel cert_40.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 48. -/
lemma leftCheck_40 : matrixLeftCheck3 cert_40.leftTable cert_40.qTable = true := by rfl

/-- Positivity of representative 48. -/
lemma positive_cert_40 : IsFZPD3 (αof cert_40.αcode) :=
  cert_40.isFZPD3 extraZeroCheck_40 quotCheck_40 leftCheck_40

#print axioms Zpd.FzpdM2.Char3Cert.cert_40
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_40
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_40
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_40
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_40

end Zpd.FzpdM2.Char3Cert
