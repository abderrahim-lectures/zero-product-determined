import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 27. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 27. -/
def extraData_23 : Fin 18 → Trip3 := ![![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 1], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 2, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0]], ![![2, 0, 2, 1], ![1, 1, 0, 0], ![1, 1, 1, 0]], ![![0, 1, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_23 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_23 : Fin 18 → Fin 18 → Nat := ![![2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 2, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 0, 2, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 2, 0, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 1, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0], ![1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 2], ![2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 1, 2, 0], ![1, 1, 0, 0, 1, 1, 0, 1, 0, 2, 2, 0, 0, 0, 2, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0], ![2, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 2, 0], ![1, 0, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 0, 2, 2, 1, 1, 2], ![0, 0, 1, 0, 2, 0, 1, 0, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_23 : Fin 18 → Fin 18 → Nat := ![![1, 0, 1, 1, 2, 2, 1, 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1], ![2, 1, 1, 0, 1, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2], ![1, 1, 2, 2, 0, 1, 1, 1, 2, 2, 0, 0, 1, 0, 2, 0, 0, 2], ![0, 1, 1, 2, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0, 0, 2, 1], ![0, 2, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 1, 0, 2, 2, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], ![1, 1, 0, 2, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1], ![2, 2, 1, 0, 1, 2, 1, 1, 2, 1, 0, 2, 1, 2, 1, 1, 0, 2], ![1, 1, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1], ![1, 0, 2, 0, 0, 1, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1], ![0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![2, 0, 1, 1, 0, 1, 1, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2], ![1, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 2, 0, 1, 0, 1]]

/-- Compact certificate bundle for representative 27. -/
def cert_23 : CompactCert where
  αcode := ![0, 1, 1, 1, 1, 1]
  extraData := extraData_23
  rowSel := rowSel_23
  qTable := qTable_23
  leftTable := leftTable_23
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 27 are zeros of its form. -/
lemma extraZeroCheck_23 : extraZeroCheck cert_23.αcode cert_23.extraData = true := by rfl

/-- The selected quotient pairing of representative 27 matches `qTable`. -/
lemma quotCheck_23 : quotCheck cert_23.extraData cert_23.rowSel cert_23.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 27. -/
lemma leftCheck_23 : matrixLeftCheck3 cert_23.leftTable cert_23.qTable = true := by rfl

/-- Positivity of representative 27. -/
lemma positive_cert_23 : IsFZPD3 (αof cert_23.αcode) :=
  cert_23.isFZPD3 extraZeroCheck_23 quotCheck_23 leftCheck_23

#print axioms Zpd.FzpdM2.Char3Cert.cert_23
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_23
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_23
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_23
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_23

end Zpd.FzpdM2.Char3Cert
