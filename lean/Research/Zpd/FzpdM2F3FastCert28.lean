import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 33. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 33. -/
def extraData_28 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 2, 1], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 2, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_28 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_28 : Fin 18 → Fin 18 → Nat := ![![0, 1, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0], ![0, 1, 0, 0, 1, 0, 2, 2, 1, 2, 1, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 1, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0], ![0, 2, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0, 0, 0, 2, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 2, 0, 2, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 2, 0, 2, 1, 1, 1, 1, 2, 1, 1, 0, 0, 2, 0, 2, 1, 0], ![0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_28 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 1, 0, 2, 2, 2, 0, 2, 2, 1, 2, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0], ![2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 0, 2, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0], ![0, 0, 1, 0, 2, 2, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 1, 2, 0, 2, 2, 0, 2, 1, 0, 0, 0, 0], ![0, 2, 2, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 2, 2, 0, 0, 1, 2, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1]]

/-- Compact certificate bundle for representative 33. -/
def cert_28 : CompactCert where
  αcode := ![0, 1, 1, 2, 2, 1]
  extraData := extraData_28
  rowSel := rowSel_28
  qTable := qTable_28
  leftTable := leftTable_28
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 33 are zeros of its form. -/
lemma extraZeroCheck_28 : extraZeroCheck cert_28.αcode cert_28.extraData = true := by rfl

/-- The selected quotient pairing of representative 33 matches `qTable`. -/
lemma quotCheck_28 : quotCheck cert_28.extraData cert_28.rowSel cert_28.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 33. -/
lemma leftCheck_28 : matrixLeftCheck3 cert_28.leftTable cert_28.qTable = true := by rfl

/-- Positivity of representative 33. -/
lemma positive_cert_28 : IsFZPD3 (αof cert_28.αcode) :=
  cert_28.isFZPD3 extraZeroCheck_28 quotCheck_28 leftCheck_28

#print axioms Zpd.FzpdM2.Char3Cert.cert_28
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_28
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_28
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_28
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_28

end Zpd.FzpdM2.Char3Cert
