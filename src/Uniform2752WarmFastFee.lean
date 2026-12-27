import Uniform2752WarmFastStart
import Uniform2754ChainWarmProofTraceLagHornerAnyShare

/-!
# The warm fee on the fast starts

`Large.Generated.shared q`, the fee of the warm Horner invoices (AnyShare), reads `left` / `right`,
which evaluate `earlyStart` / `rearValue` (MenuStack). This module restates the chain
`left → rates → code → fresh → computed → shared` on the fast starts of `Uniform2752WarmFastStart`,
and proves each link equal to the original, so `shared = sharedF`. Only the evaluator changes:
every statement is an equality of definitions, proved by rewriting with `earlyStartEq`,
`lateStartEq`, `soloValueEq` and `rearValueEq`.

No hypotheses.
-/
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

set_option maxHeartbeats 2000000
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
namespace Large

namespace Generated
set_option maxHeartbeats 750000

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General.Fast
def leftF (q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool) (a h : ℕ) :=
  unpack q a 0 h (fun B => BatchMenu.Scalar.Direct.General.combinedPrice q B q d k big (earlyStartF q B q d m big))

def rightF (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  unpack q e s j (fun B => rearValueF q B q n v big)

def ratesF (q : ℕ) : Rates where
  q := q
  early := fun big f k a h =>
    (Finset.univ : Finset (Fin 16)).sup fun m =>
      if firstKey q big (masked m) = f then leftF q (EightMenu.owner8 m) k (masked m) big a h else 0
  late := fun big g s e j =>
    (Finset.univ : Finset (Fin 16 × Fin 12)).sup fun x =>
      if rearKey q big (masked x.1) x.2.val s = g ∧
         ((x.1.val = 4 ∨ x.1.val = 8) ∨ x.2.val = 0)
      then rightF q x.2.val (masked x.1) big s e j else 0

def codeF (q B n : ℕ) (v : Mask) (big : Bool) (e : ℕ) :=
  if (maskSlot v).val = 4 then soloValueF q B q n 2 big e else
  if (maskSlot v).val = 8 then soloValueF q B q n 3 big e else
  stackPricesF q q B ceilingDepth
    (fun i => floorDue q (Ordinary2754.cap q) i q)
    (fun i => 8+i.val) (later q big) (lateOffer q big)
    (([0,1,2,3] : List (Fin 4)).filter (fun i => decide (i ∈ v))) e

def freshF (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  unpack q e s j (fun B => codeF q B n v big)

def computedF (q : ℕ) : Rates where
  q := q
  early := (ratesF q).early
  late := fun big g s e j =>
    (Finset.univ : Finset (Fin 16 × Fin 12)).sup fun x =>
      if rearKey q big (masked x.1) x.2.val s = g ∧
         ((x.1.val = 4 ∨ x.1.val = 8) ∨ x.2.val = 0)
      then freshF q x.2.val (masked x.1) big s e j else 0

def sharedF (q : ℕ) : Fee := fun m v k j b s p y =>
  let n := if v = 4 ∨ v = 8 then min 11 (Send.Sleep.capAt q (j+b)) else 0
  let x := (⟨m%16,by omega⟩ : Fin 16)
  fastFee (computedF q) (countKey x k s p) n (masked (representative x))
    (masked ⟨v%16,by omega⟩) s p y * p.factorial * 2048^(q-(s+p))

theorem lateStackEq (q L B : ℕ) (due slot : Fin 4 → ℕ) (M : Finset Wide.Ticket → Op)
    (V : TicketRates) (l : List (Fin 4)) (n : ℕ) :
    stackPrices q L B ceilingDepth due slot M V l n = stackPricesF q L B ceilingDepth due slot M V l n :=
  stackPricesEq q L B ceilingDepth due slot M V l n ceilLate shortLate

#print axioms lateStackEq

theorem leftFEq : left = leftF := by
  funext q d k m big a h
  simp only [left,leftF,earlyStartEq]

#print axioms leftFEq

theorem rightFEq : right = rightF := by
  funext q n v big s e j
  simp only [right,rightF,rearValueEq]

#print axioms rightFEq

theorem ratesFEq : rates = ratesF := by
  funext q
  simp only [rates,ratesF,leftFEq,rightFEq]

#print axioms ratesFEq

theorem codeFEq : code = codeF := by
  funext q B n v big e
  simp only [code,codeF,soloValueEq,lateStackEq]

#print axioms codeFEq

theorem freshFEq : fresh = freshF := by
  funext q n v big s e j
  simp only [fresh,freshF,codeFEq]

#print axioms freshFEq

theorem computedFEq : computed = computedF := by
  funext q
  simp only [computed,computedF,ratesFEq,freshFEq]

#print axioms computedFEq

theorem sharedFEq : shared = sharedF := by
  funext q m v k j b s p y
  simp only [shared,sharedF,computedFEq]

#print axioms sharedFEq
