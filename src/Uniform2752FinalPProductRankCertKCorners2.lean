import Uniform2752FinalPProductRankCertDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): literal corner pieces `CK_2_x_j` with
`cornersAt 2 x = CK_2_x_0 ++ CK_2_x_1 ++ ⋯` for every `x < shapeCap 2 + 2 = 8`
(`cornersAtK_2_x`, one kernel check each), pieces of at most 700 corners. Shared by every packed slice
certificate of shape 2. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def PCK_2_0_0 : List Corner := ((cornersAt 2 0).drop 0).take 331
noncomputable def CK_2_0_0 : List Corner := eval% PCK_2_0_0
theorem cornersAtK_2_0 : cornersAt 2 0 = CK_2_0_0 := by decide +kernel
#print axioms cornersAtK_2_0

def PCK_2_1_0 : List Corner := ((cornersAt 2 1).drop 0).take 376
noncomputable def CK_2_1_0 : List Corner := eval% PCK_2_1_0
theorem cornersAtK_2_1 : cornersAt 2 1 = CK_2_1_0 := by decide +kernel
#print axioms cornersAtK_2_1

def PCK_2_2_0 : List Corner := ((cornersAt 2 2).drop 0).take 425
noncomputable def CK_2_2_0 : List Corner := eval% PCK_2_2_0
theorem cornersAtK_2_2 : cornersAt 2 2 = CK_2_2_0 := by decide +kernel
#print axioms cornersAtK_2_2

def PCK_2_3_0 : List Corner := ((cornersAt 2 3).drop 0).take 454
noncomputable def CK_2_3_0 : List Corner := eval% PCK_2_3_0
theorem cornersAtK_2_3 : cornersAt 2 3 = CK_2_3_0 := by decide +kernel
#print axioms cornersAtK_2_3

def PCK_2_4_0 : List Corner := ((cornersAt 2 4).drop 0).take 464
noncomputable def CK_2_4_0 : List Corner := eval% PCK_2_4_0
theorem cornersAtK_2_4 : cornersAt 2 4 = CK_2_4_0 := by decide +kernel
#print axioms cornersAtK_2_4

def PCK_2_5_0 : List Corner := ((cornersAt 2 5).drop 0).take 454
noncomputable def CK_2_5_0 : List Corner := eval% PCK_2_5_0
theorem cornersAtK_2_5 : cornersAt 2 5 = CK_2_5_0 := by decide +kernel
#print axioms cornersAtK_2_5

def PCK_2_6_0 : List Corner := ((cornersAt 2 6).drop 0).take 429
noncomputable def CK_2_6_0 : List Corner := eval% PCK_2_6_0
theorem cornersAtK_2_6 : cornersAt 2 6 = CK_2_6_0 := by decide +kernel
#print axioms cornersAtK_2_6

def PCK_2_7_0 : List Corner := ((cornersAt 2 7).drop 0).take 449
noncomputable def CK_2_7_0 : List Corner := eval% PCK_2_7_0
theorem cornersAtK_2_7 : cornersAt 2 7 = CK_2_7_0 := by decide +kernel
#print axioms cornersAtK_2_7

end Uniform2754.ChainDetailed.Product.RankCert
