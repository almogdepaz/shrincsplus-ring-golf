import Uniform2752FinalPProductRankCertKCorners1
import Uniform2752FinalPProductRankCertKDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): data only. `SK_1_0` is the list of packed states (stored decoded, see
`encS`) after each of the 8 corner runs of the packed certificate for
`checkShapeSlice 1 0 0 8`, made a literal by one `eval%` of a scan. Nothing here is assumed:
each entry is used only through the kernel-checked equalities `foldK_1_0_r`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def PSK_1_0 : List StoreK :=
  (([(PCK_1_0_0), (PCK_1_1_0), (PCK_1_2_0), (PCK_1_3_0), (PCK_1_4_0), (PCK_1_5_0), (PCK_1_6_0), (PCK_1_7_0)].scanl
    (fun s c => c.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) s) (initK 1 0 0 8)).drop 1).map (decS 120 1896 129)
noncomputable def SK_1_0 : List StoreK := eval% PSK_1_0

end Uniform2754.ChainDetailed.Product.RankCert
