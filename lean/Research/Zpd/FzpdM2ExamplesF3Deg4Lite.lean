import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2Cert4
import Research.Zpd.FzpdM2Deg4Squarefree

/-!
# Degree-four support layer for the characteristic-three examples

The certificate stack for `prop:examples-f3` (the form `fC`) uses the
degree-four decomposition and slot-evaluation lemmas `row4`, `col4`,
`basis4_decomp`, `update_tr4_3`, `M4`, `ellVec`, `eval4_slot3_sum` and
`phi_slot3_decomp`.  Those declarations already live in
`Research.Zpd.FzpdM2Deg4Squarefree` (namespace `Zpd.FzpdM2.Squarefree4`), so
this module merely re-exports them together with the support and certificate
layers required by the `F_3` evaluation code.
-/
