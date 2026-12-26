import SignRouteOfferRoot
import OwnerBatchSkip2752

/-! From equal labels at the lower root, skip a pair from the first
pass or offer the pair with its child trail. The test writes no memory. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Pair regs Snapshot)
open Stores.UpperOffer.Callback (Veto)
open LowerFrames (seekPC site)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open OwnerBatch (skipCost skipped skipClob)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {l : Layer} {s t u : MachineState} {p : Place} {pairs : Lower.Pairs}

theorem batch_offer (l : Layer) :
    loc (seekPC l) (matchedIndex (seekPC l)+144) = (parent l).base := by
  cases l <;> rfl

theorem batch_right (l : Layer) :
    loc (seekPC l) (matchedIndex (seekPC l)+85) = (parent l).rightOut := by
  cases l <;> rfl

theorem batch_regs (keep : RegsPreserved skipClob s t) : regs t = regs s := by
  unfold regs
  simp only [keep .x4 (by decide),keep .x6 (by decide),keep .x7 (by decide),
    keep .x17 (by decide),keep .x18 (by decide),keep .x26 (by decide),keep .x27 (by decide),
    keep .x28 (by decide),keep .x29 (by decide),keep .x30 (by decide),keep .x31 (by decide)]

theorem Trail.test (path : Trail p l pairs s) (keep : RegsPreserved skipClob s t)
    (mem : t.mem = s.mem) : Trail p l pairs t := by
  refine ⟨(keep _ (by decide)).trans path.left,(keep _ (by decide)).trans path.right,
    ⟨path.trail.child,path.trail.other,?_⟩,path.lists⟩
  intro j hj
  unfold Lower.children MachineState.getMem
  rw [mem]
  exact path.trail.next j hj

theorem equal_root (pc : s.pc = loc (seekPC l) (matchedIndex (seekPC l)+93))
    (root : s.getReg .x4 = s.getReg .x6) (ctrl : s.getReg .x3 = 0xb2000)
    (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128)
    (pair : Pair (regs s)) :
    ∃ t, Steps image s (skipCost s) (skipCost s) t ∧ Transfer s t ∧
      RegsPreserved skipClob s t ∧ t.mem = s.mem ∧
      ((skipped s = true ∧ t.pc = loc (seekPC l) (matchedIndex (seekPC l)+85)) ∨
       (skipped s = false ∧ Candidate l t)) := by
  obtain ⟨t,e,go,keep,mem⟩ := OwnerBatch.root_pair (.lower (site l)) pc root frame kids
  have same (x : Word) : t.getMem x = s.getMem x := congrFun mem x
  refine ⟨t,e,⟨keep _ (by decide),same _,same _,fun x _ => same x⟩,keep,mem,?_⟩
  cases done : skipped s
  · rw [done,if_neg (by decide),batch_offer] at go
    exact .inr ⟨rfl,go,(keep _ (by decide)).trans ctrl,by rw [batch_regs keep]; exact pair⟩
  · rw [done,if_pos rfl] at go
    exact .inl ⟨rfl,go⟩

/-- For a fresh pair, expose the exact Stop input to the offer loop.
The child trail is needed only when an offer slot is available. -/
theorem equal_stop (pc : s.pc = loc (seekPC l) (matchedIndex (seekPC l)+93))
    (root : s.getReg .x4 = s.getReg .x6) (ctrl : s.getReg .x3 = 0xb2000)
    (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128)
    (pair : Pair (regs s)) (fresh : skipped s = false)
    (trail : Stores.UpperOffer.count s ≠ 0 → ¬ Veto s → ∃ pairs, Trail p l pairs s) :
    ∃ t, Steps image s (skipCost s) (skipCost s) t ∧ Transfer s t ∧
      RegsPreserved skipClob s t ∧ t.mem = s.mem ∧ Stop p l t := by
  obtain ⟨t,e,tr,keep,mem,done|ready⟩ := equal_root pc root ctrl frame kids pair
  · exact absurd (fresh.symm.trans done.1) (by decide)
  refine ⟨t,e,tr,keep,mem,ready.2.stop ?_⟩
  intro more good
  have budget : Stores.UpperOffer.count t = Stores.UpperOffer.count s := by
    unfold Stores.UpperOffer.count MachineState.getWord32 MachineState.getMem
    rw [mem]
  rw [budget] at more
  unfold Veto at good
  rw [batch_regs keep] at good
  obtain ⟨pairs,path⟩ := trail more good
  exact ⟨pairs,path.test keep mem⟩

#print axioms equal_root
#print axioms equal_stop
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
