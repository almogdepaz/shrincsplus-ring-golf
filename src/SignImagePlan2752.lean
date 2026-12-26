import SignLoopTermination
import Alias29DigestGateDispatch

/-!
# The cycle and compression plan of the 2,752 signer image

Statement.

* `plan finish attB attO : SignLoop.Plan` is `SignLoop.reference finish` with the attempt prices
  (blocks `attB`, ordinary cycles `attO`) as parameters: entry `Cycles.once` blocks and
  `Cycles.onceAux - finish` cycles, one block and 120 cycles per scan, the attempt prices per
  paid visit, and `finish` cycles reserved for exhaustion. `plan_reference`: with the reference
  attempt prices it is `reference finish`.
* `cycles_mono`: lowering the attempt prices lowers `Plan.cycles`. So `room`: if
  `finish ≤ Cycles.onceAux`, `attB ≤ Cycles.attempt` and `attO ≤ Cycles.attemptAux`, then
  `(plan finish attB attO).cycles (2^25) 26 < CYCLE_LIMIT` (from `reference_limits`).
  The attempt prices of the 2,752 image are not known; they stay parameters (T10).
* `reserve`: `4 ≤ finish → 4 ≤ (plan finish attB attO).ordinary.finish`.
* `counters`: `0 < 2^25`, `0 < 26`, `26 < 2^64`, `2^25 ≤ 2^64` (the `CandidateImage` counter
  fields at `fuel = 2^25`, `slots = 26`).
* `scan_fits`: one scan of the image (`Ready.segment`: one block and `101 + ticks a` cycles,
  then the two-instruction skip tail `Ready.skip`) fits the plan's scan price, with two cycles to
  spare for `fitsPrefix`: `101 + ticks a + 2 + 2 ≤ 120` and `1 ≤ 1`.

What is tied to the image: the scan cost figures are those proved in `SignGateRoute` and
`SignGateBranch` (quoted here as numbers, not imported); nothing else.
-/

namespace Alias29.U2752.Signer.Plan
open ShrincsGolf
open Alias29.U2752.SignLoop
set_option autoImplicit false

/-- The reference plan with the attempt prices as parameters. -/
def plan (finish attB attO : Nat) : Plan where
  blocks := ⟨Cycles.once, 1, attB, 0⟩
  ordinary := ⟨Cycles.onceAux - finish, 120, attO, finish⟩

theorem plan_reference (finish : Nat) :
    plan finish Cycles.attempt Cycles.attemptAux = reference finish := rfl

theorem cycles_mono (finish attB attO n k : Nat) (hb : attB ≤ Cycles.attempt)
    (ho : attO ≤ Cycles.attemptAux) :
    (plan finish attB attO).cycles n k ≤ (reference finish).cycles n k := by
  have mb := Nat.mul_le_mul_right (min n k) hb
  have mo := Nat.mul_le_mul_right (min n k) ho
  unfold Plan.cycles Prices.total Prices.rest plan reference
  dsimp only
  have := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES
    (show Cycles.once + (1 * n + attB * min n k + 0) ≤
      Cycles.once + (1 * n + Cycles.attempt * min n k + 0) by omega)
  omega

theorem room {finish attB attO : Nat} (hf : finish ≤ Cycles.onceAux)
    (hb : attB ≤ Cycles.attempt) (ho : attO ≤ Cycles.attemptAux) :
    (plan finish attB attO).cycles (2^25) 26 < CYCLE_LIMIT :=
  lt_of_le_of_lt (cycles_mono finish attB attO _ _ hb ho) (reference_limits hf).2.2.1

theorem reserve {finish attB attO : Nat} (h : 4 ≤ finish) :
    4 ≤ (plan finish attB attO).ordinary.finish := h

theorem counters : 0 < 2^25 ∧ 0 < 26 ∧ 26 < 2^64 ∧ 2^25 ≤ 2^64 := by decide

theorem ticks_le (a : BitVec 256) : DigestGate.ticks a ≤ 2 := by
  unfold DigestGate.ticks
  split <;> omega

theorem scan_fits (finish attB attO : Nat) (a : BitVec 256) :
    101 + DigestGate.ticks a + 2 + 2 ≤ (plan finish attB attO).ordinary.scan ∧
      1 ≤ (plan finish attB attO).blocks.scan := by
  have := ticks_le a
  exact ⟨by show _ ≤ 120; omega, le_rfl⟩

#print axioms plan_reference
#print axioms cycles_mono
#print axioms room
#print axioms reserve
#print axioms counters
#print axioms ticks_le
#print axioms scan_fits
end Alias29.U2752.Signer.Plan
