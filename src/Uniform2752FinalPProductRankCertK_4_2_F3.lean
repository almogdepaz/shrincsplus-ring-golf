import Uniform2752FinalPProductRankCertK_4_2_D
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_2_r` for runs r = 18..23 of the packed
certificate for `checkShapeSlice 4 2 0 6`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_2_18 :
    CK_4_4_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 17 default))) =
    encS 152 2592 (SK_4_2.getD 18 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_4_1]
  decide +kernel
#print axioms foldK_4_2_18

theorem foldK_4_2_19 :
    CK_4_4_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 18 default))) =
    encS 152 2592 (SK_4_2.getD 19 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_4_2]
  decide +kernel
#print axioms foldK_4_2_19

theorem foldK_4_2_20 :
    CK_4_4_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 19 default))) =
    encS 152 2592 (SK_4_2.getD 20 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_4_3]
  decide +kernel
#print axioms foldK_4_2_20

theorem foldK_4_2_21 :
    CK_4_4_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 20 default))) =
    encS 152 2592 (SK_4_2.getD 21 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_4_4]
  decide +kernel
#print axioms foldK_4_2_21

theorem foldK_4_2_22 :
    CK_4_5_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 21 default))) =
    encS 152 2592 (SK_4_2.getD 22 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_5_0]
  decide +kernel
#print axioms foldK_4_2_22

theorem foldK_4_2_23 :
    CK_4_5_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2.getD 22 default))) =
    encS 152 2592 (SK_4_2.getD 23 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_5_1]
  decide +kernel
#print axioms foldK_4_2_23

end Uniform2754.ChainDetailed.Product.RankCert
