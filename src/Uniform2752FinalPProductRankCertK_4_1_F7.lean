import Uniform2752FinalPProductRankCertK_4_1_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_1_r` for runs r = 42..45 of the packed
certificate for `checkShapeSlice 4 1 0 7`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_1_42 :
    CK_4_9_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 41 default))) =
    encS 144 2368 (SK_4_1.getD 42 default) := by
  decide +kernel
#print axioms foldK_4_1_42

theorem foldK_4_1_43 :
    CK_4_9_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 42 default))) =
    encS 144 2368 (SK_4_1.getD 43 default) := by
  decide +kernel
#print axioms foldK_4_1_43

theorem foldK_4_1_44 :
    CK_4_9_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 43 default))) =
    encS 144 2368 (SK_4_1.getD 44 default) := by
  decide +kernel
#print axioms foldK_4_1_44

theorem foldK_4_1_45 :
    CK_4_9_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 44 default))) =
    encS 144 2368 (SK_4_1.getD 45 default) := by
  decide +kernel
#print axioms foldK_4_1_45

end Uniform2754.ChainDetailed.Product.RankCert
