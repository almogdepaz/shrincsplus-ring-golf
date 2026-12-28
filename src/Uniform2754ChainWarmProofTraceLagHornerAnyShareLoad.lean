import Uniform2754ChainWarmProofTraceLagHornerAnyShare

/-! Statement and proofs; built by the lead before landing.

New module (brief 2 of `docs/reduction/WarmRowBridge2752.md`): `AnyLoad.loadShared`, `loadVia` with
the shared fee `Large.Generated.shared` for every owner and a single bound on the sum of the four
owner totals. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 450000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

namespace AnyLoad
open Finset

/-- `loadVia` with the shared fee for every owner and one bound `U` on the sum of the four owner
totals, so shared terms can be charged once. -/
theorem loadShared {i : Fin 28} (T : Frames i) (B : WidthBasis i)
    (cap : ℕ) (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 12 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (guards : ∀ d, certified (i.val+1) cap d (Z₁ d) (Z₂ d))
    (U : ℕ) (x : ℚ)
    (rows : (∑ d : Fin 4, total (i.val+1) cap (income T B) (discarded T B)
      (Z₁ d) (Z₂ d) (Large.Generated.shared (i.val+1)) d) ≤ U)
    (bill : entryRate B * (U : ℚ) ≤ x) :
    Tight.Witness (2^500) i x := by
  have hn : 0 ≤ entryRate B := by
    unfold entryRate
    have hb := B.nn
    have h₁ := factorOk (i.val+1) 0
    have h₂ := factorOk (i.val+1) (i.val+1)
    have h₃ := denominatorAtPos (i.val+1)
    positivity
  exact loadVia T B cap Z₁ Z₂ ok₁ ok₂ (by omega) hq hl
    (fun _ => Large.Generated.shared (i.val+1))
    (fun d => Large.Generated.sharedOk (by have := i.isLt; omega) d) guards
    (fun d => total (i.val+1) cap (income T B) (discarded T B) (Z₁ d) (Z₂ d)
      (Large.Generated.shared (i.val+1)) d) x (fun _ => le_rfl)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rows) hn).trans bill)

#print axioms loadShared

