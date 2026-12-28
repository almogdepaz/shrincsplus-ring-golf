import Uniform2752FinalPProductRankCertDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): literal corner pieces `CK_1_x_j` with
`cornersAt 1 x = CK_1_x_0 ++ CK_1_x_1 ++ ⋯` for every `x < shapeCap 1 + 2 = 8`
(`cornersAtK_1_x`, one kernel check each), pieces of at most 700 corners. Shared by every packed slice
certificate of shape 1. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def PCK_1_0_0 : List Corner := ((cornersAt 1 0).drop 0).take 331
noncomputable def CK_1_0_0 : List Corner := eval% PCK_1_0_0
theorem cornersAtK_1_0 : cornersAt 1 0 = CK_1_0_0 := by decide +kernel
#print axioms cornersAtK_1_0

def PCK_1_1_0 : List Corner := ((cornersAt 1 1).drop 0).take 376
noncomputable def CK_1_1_0 : List Corner := eval% PCK_1_1_0
theorem cornersAtK_1_1 : cornersAt 1 1 = CK_1_1_0 := by decide +kernel
#print axioms cornersAtK_1_1

def PCK_1_2_0 : List Corner := ((cornersAt 1 2).drop 0).take 425
noncomputable def CK_1_2_0 : List Corner := eval% PCK_1_2_0
theorem cornersAtK_1_2 : cornersAt 1 2 = CK_1_2_0 := by decide +kernel
#print axioms cornersAtK_1_2

def PCK_1_3_0 : List Corner := ((cornersAt 1 3).drop 0).take 454
noncomputable def CK_1_3_0 : List Corner := eval% PCK_1_3_0
theorem cornersAtK_1_3 : cornersAt 1 3 = CK_1_3_0 := by decide +kernel
#print axioms cornersAtK_1_3

def PCK_1_4_0 : List Corner := ((cornersAt 1 4).drop 0).take 464
noncomputable def CK_1_4_0 : List Corner := eval% PCK_1_4_0
theorem cornersAtK_1_4 : cornersAt 1 4 = CK_1_4_0 := by decide +kernel
#print axioms cornersAtK_1_4

def PCK_1_5_0 : List Corner := ((cornersAt 1 5).drop 0).take 454
noncomputable def CK_1_5_0 : List Corner := eval% PCK_1_5_0
theorem cornersAtK_1_5 : cornersAt 1 5 = CK_1_5_0 := by decide +kernel
#print axioms cornersAtK_1_5

def PCK_1_6_0 : List Corner := ((cornersAt 1 6).drop 0).take 429
noncomputable def CK_1_6_0 : List Corner := eval% PCK_1_6_0
theorem cornersAtK_1_6 : cornersAt 1 6 = CK_1_6_0 := by decide +kernel
#print axioms cornersAtK_1_6

def PCK_1_7_0 : List Corner := ((cornersAt 1 7).drop 0).take 449
noncomputable def CK_1_7_0 : List Corner := eval% PCK_1_7_0
theorem cornersAtK_1_7 : cornersAt 1 7 = CK_1_7_0 := by decide +kernel
#print axioms cornersAtK_1_7

end Uniform2754.ChainDetailed.Product.RankCert
