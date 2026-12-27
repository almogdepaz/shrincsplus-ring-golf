import SignRouteBatchRoot

/-! Run a single lower root pair through the parent callback or
skip it. Resume the right scan with the original row cursors. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Pair regs)
open Stores.UpperOffer.Callback (Away)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open OwnerBatch (skipped skipClob)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {l : Layer} {s t u : MachineState} {p : Place} {h : Hash}

/-- The right row and its cursor are live across either continuation.
The instruction sequence at the continuation can reload the list
contents from the same addresses. -/
structure Right (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = loc (seekPC l) (matchedIndex (seekPC l)+85)
  ctrl : t.getReg .x3 = 0xb2000
  snapshot : regs t = regs s
  frame : Preserved s t
  mem : ∀ x, Away x → x ≠ 0x2008 → t.getMem x = s.getMem x

theorem Right.heap (r : Right l s t) {x : Word}
    (hx : (0x80000 ≤ x.toNat ∧ x.toNat < 0xb2010) ∨ 0xb2070 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  refine r.mem x ⟨?_,by omega,by omega,?_⟩ ?_
  · unfold Stores.UpperOffer.Outside
    omega
  all_goals rintro rfl; exact absurd hx (by decide)

theorem again_right (mode : s.getReg .x7 ≠ 0)
    (keep : RegsPreserved skipClob s u) (mem : u.mem = s.mem)
    (again : Again h l u t) :
    Right l s t ∧ t.getMem 0x2008 = s.getMem 0xb2008 := by
  have nonzero : (regs u).pass ≠ 0 := by rw [batch_regs keep]; exact mode
  refine ⟨⟨again.next.pc.trans ((if_neg nonzero).trans (batch_right l).symm),
    again.next.ctrl,again.done.snapshot.trans (batch_regs keep),?_,?_⟩,
    again.next.pos.trans (congrFun mem _)⟩
  · exact fun x hx => (kept again.done x hx).trans (congrFun mem _)
  · exact fun x hx ne => (again.done.frame x hx ne).trans (congrFun mem _)

/-- The fresh branch of Search takes no query blocks before Stop.
A retry at this Stop returns to the right scan and restores the packet
position from the caller's control area. -/
theorem equal_continue (h : Hash) (pc : s.pc = loc (seekPC l) (matchedIndex (seekPC l)+93))
    (root : s.getReg .x4 = s.getReg .x6) (ctrl : s.getReg .x3 = 0xb2000)
    (mode : s.getReg .x7 ≠ 0) (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128)
    (pair : Pair (regs s)) (fresh : skipped s = false)
    (trail : Stores.UpperOffer.count s ≠ 0 → ∃ pairs, Trail p l pairs s) :
    ∃ u, Run h s u 0 ∧ Transfer s u ∧ Stop p l u ∧
      ∀ t, Again h l u t → Right l s t ∧ t.getMem 0x2008 = s.getMem 0xb2008 := by
  obtain ⟨u,e,tr,keep,mem,stop⟩ := equal_stop pc root ctrl frame kids pair fresh
    (fun more _ => trail more)
  exact ⟨u,.steps e,tr,stop,fun _ => again_right mode keep mem⟩

/-- A fresh root pair runs the actual parent offer. In a second pass
the only way to continue after an offer is a paid rejection with slots
remaining. An old pair continues without touching the counter. -/
theorem equal_act (h : Hash) (env : Environment l s)
    (pc : s.pc = loc (seekPC l) (matchedIndex (seekPC l)+93))
    (root : s.getReg .x4 = s.getReg .x6) (ctrl : s.getReg .x3 = 0xb2000)
    (mode : s.getReg .x7 ≠ 0) (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128)
    (pair : Pair (regs s))
    (trail : skipped s = false → Stores.UpperOffer.count s ≠ 0 → ∃ pairs, Trail p l pairs s) :
    ∃ t k, Run h s t k ∧ k ≤ slots s ∧
      (End p l s t ∨ (Right l s t ∧ Environment l t ∧
        ((skipped s = true ∧ k = 0 ∧ slots t = slots s) ∨
         (skipped s = false ∧ k = 1 ∧ slots t + 1 = slots s ∧
          t.getMem 0x2008 = s.getMem 0xb2008)))) := by
  by_cases fresh : skipped s = false
  · obtain ⟨u,start,tr,stop,next⟩ := equal_continue h pc root ctrl mode frame kids pair fresh
      (trail fresh)
    obtain ⟨t,k,used,limit,out⟩ := act h (tr.env env) stop
    have cost := tr.slots_eq
    refine ⟨t,0+k,start.trans used,by omega,?_⟩
    rcases out with done | ⟨again,one,lt⟩
    · exact .inl (done.pre tr.frame)
    obtain ⟨right,pos⟩ := next _ again
    exact .inr ⟨right,again.env (tr.env env),.inr ⟨fresh,by omega,lt.trans cost,pos⟩⟩
  obtain ⟨t,e,tr,keep,mem,old|ready⟩ := equal_root pc root ctrl frame kids pair
  · exact ⟨t,0,.steps e,Nat.zero_le _,.inr ⟨⟨old.2,(keep _ (by decide)).trans ctrl,
      batch_regs keep,tr.frame,fun x _ _ => congrFun mem x⟩,tr.env env,
      .inl ⟨old.1,rfl,tr.slots_eq⟩⟩⟩
  exact absurd ready.1 fresh

#print axioms Right.heap
#print axioms equal_continue
#print axioms equal_act
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
