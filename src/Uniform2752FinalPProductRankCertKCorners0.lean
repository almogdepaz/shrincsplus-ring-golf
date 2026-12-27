import Uniform2752FinalPProductRankCertDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): literal corner pieces `CK_0_x_j` with
`cornersAt 0 x = CK_0_x_0 ++ CK_0_x_1 ++ ⋯` for every `x < shapeCap 0 + 2 = 9`
(`cornersAtK_0_x`, one kernel check each), pieces of at most 700 corners. Shared by every packed slice
certificate of shape 0. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def PCK_0_0_0 : List Corner := ((cornersAt 0 0).drop 0).take 552
noncomputable def CK_0_0_0 : List Corner := eval% PCK_0_0_0
theorem cornersAtK_0_0 : cornersAt 0 0 = CK_0_0_0 := by decide +kernel
#print axioms cornersAtK_0_0

def PCK_0_1_0 : List Corner := ((cornersAt 0 1).drop 0).take 609
noncomputable def CK_0_1_0 : List Corner := eval% PCK_0_1_0
theorem cornersAtK_0_1 : cornersAt 0 1 = CK_0_1_0 := by decide +kernel
#print axioms cornersAtK_0_1

def PCK_0_2_0 : List Corner := ((cornersAt 0 2).drop 0).take 629
noncomputable def CK_0_2_0 : List Corner := eval% PCK_0_2_0
theorem cornersAtK_0_2 : cornersAt 0 2 = CK_0_2_0 := by decide +kernel
#print axioms cornersAtK_0_2

def PCK_0_3_0 : List Corner := ((cornersAt 0 3).drop 0).take 626
noncomputable def CK_0_3_0 : List Corner := eval% PCK_0_3_0
theorem cornersAtK_0_3 : cornersAt 0 3 = CK_0_3_0 := by decide +kernel
#print axioms cornersAtK_0_3

def PCK_0_4_0 : List Corner := ((cornersAt 0 4).drop 0).take 626
noncomputable def CK_0_4_0 : List Corner := eval% PCK_0_4_0
theorem cornersAtK_0_4 : cornersAt 0 4 = CK_0_4_0 := by decide +kernel
#print axioms cornersAtK_0_4

def PCK_0_5_0 : List Corner := ((cornersAt 0 5).drop 0).take 598
noncomputable def CK_0_5_0 : List Corner := eval% PCK_0_5_0
theorem cornersAtK_0_5 : cornersAt 0 5 = CK_0_5_0 := by decide +kernel
#print axioms cornersAtK_0_5

def PCK_0_6_0 : List Corner := ((cornersAt 0 6).drop 0).take 562
noncomputable def CK_0_6_0 : List Corner := eval% PCK_0_6_0
theorem cornersAtK_0_6 : cornersAt 0 6 = CK_0_6_0 := by decide +kernel
#print axioms cornersAtK_0_6

def PCK_0_7_0 : List Corner := ((cornersAt 0 7).drop 0).take 543
noncomputable def CK_0_7_0 : List Corner := eval% PCK_0_7_0
theorem cornersAtK_0_7 : cornersAt 0 7 = CK_0_7_0 := by decide +kernel
#print axioms cornersAtK_0_7

def PCK_0_8_0 : List Corner := ((cornersAt 0 8).drop 0).take 523
noncomputable def CK_0_8_0 : List Corner := eval% PCK_0_8_0
theorem cornersAtK_0_8 : cornersAt 0 8 = CK_0_8_0 := by decide +kernel
#print axioms cornersAtK_0_8

end Uniform2754.ChainDetailed.Product.RankCert
