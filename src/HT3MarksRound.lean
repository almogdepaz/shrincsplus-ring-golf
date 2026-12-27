import HT3MarksRoute

/-! A signer round, including its exact query, and the final store
which leaves the endpoint both in the retained bank and at 0x6000. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
open HT3Disclose (Stored stored_iff)

variable {s t u : MachineState} {f d k : Nat} {x : Node} {es : List Node} {h : Hash}

def advance (h : Hash) (f d k : Nat) (es : List Node) (x : Node) :=
  chainNodeOf (h (Top.stepQuery f d k es x))

/-- Execute the common packet writer, one-block call and answer reduction. -/
theorem answer_packet {m : Mode} (pc : s.pc = m.header) (ports : Ports s)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (ctx : Context s f d es)
    (pkt : Packet s x (pair d k es)) (hd : d < 22) (hk : k < 128) (h : Hash) :
    ∃ t, Runs m h s t 19 (7+ORACLE_QUERY_RISCV_CYCLES+14) 1 ∧ t.pc = m.mark ∧
      t.getReg .x29 = s.getReg .x29 + 1 ∧ RegsPreserved scratch s t ∧ Context t f d es ∧
      NodeRegs t .x13 .x14 .x15 (advance h f d k es x) ∧ Retained.Kept s t := by
  obtain ⟨u,su,atU,op,p,valid,query,regs,mem⟩ := header_tree pc ports
  have blocks : (hashInput u).blocks = 1 := by rw [query,mkQuery_blocks]
  have call : Runs m h u (writeHash u (h (hashInput u))) 1 ORACLE_QUERY_RISCV_CYCLES 1 := by
    intro fuel
    rw [execute_hash fuel op p.mode valid,evalWithAnswerFn_bind,evalWithAnswerFn_map,
      blocks,Nat.mul_one]
    rfl
  obtain ⟨t,ut,pc,step,value,rt,mt⟩ := answer_run atU p (h (hashInput u))
  refine ⟨t,LeafAll.join (LeafAll.join (LeafAll.steps su) call) (LeafAll.steps ut),pc,
    by rw [step,regs _ (by decide)],regs.trans rt (by decide) (by decide),
    ctx.keep hd ((rt _ (by decide)).trans (regs _ (by decide))) ?_,?_,
    Retained.Kept.of_frame ?_⟩
  · intro a ha
    unfold Protected at ha
    exact (mt _ (by omega)).trans (mem _ (by omega))
  · rw [query,pkt.query ctx.baseReg st ctx.tree hk] at value
    exact FoldRound.Represents.parts value
  · intro a ha
    have := ha.1
    exact (mt _ (by omega)).trans (mem _ (by omega))

/-- Align the computed registers with the existing retention trace
by uniqueness at the exact instruction count. -/
theorem round (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t, Retained.Range h s t (LeafMark.index f d k) (LeafMark.index f d (k+1))
        (Retained.price d k) ∧
      AtMark t f d (k+1) es (advance h f d k es x) ∧ Stored t (LeafMark.index f d k) x := by
  obtain ⟨u,path,pc,ports,st,ctx,pkt,stored⟩ := prepare a hf hd hk h
  have limit : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨t,ut,_,_,_,ct,node,kept⟩ := answer_packet pc ports st ctx pkt hd limit h
  obtain ⟨v,ready,range⟩ := Retained.round a.ready hf hd hk h
  have trace := path.trans (m := 19) ⟨_,_,ut⟩
  rw [show 6 + (2 + Retained.extra d k) + 19 = Retained.price d k by
    unfold Retained.price; omega] at trace
  have eq := trace.unique range.trace
  subst v
  refine ⟨t,range,⟨ready,ct,node⟩,?_⟩
  rw [stored_iff,kept _ (index_lt hf hd hk.le)]
  exact stored_iff.mp stored

theorem terminal (a : AtMark s f d (LeafMark.last d) es x)
    (hf : f < 412) (hd : d < 22) (h : Hash) :
    ∃ t, Retained.Range h s t (LeafMark.index f d (LeafMark.last d))
        (LeafMark.index f (d+1) 0) 15 ∧
      Stored t (LeafMark.index f d (LeafMark.last d)) x ∧ End t d x := by
  obtain ⟨u,su,pc,_,regs,e⟩ := mark a.ready.pc hf hd le_rfl
    a.ready.step a.ready.stop a.ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,_,_,_,lo,mid,high,mem⟩ := endpoint pc
    ((regs _ (by decide)).trans a.ready.digit) hd ((regs _ (by decide)).trans a.ready.ends)
  have keep : Retained.Kept u t := by
    apply Retained.Kept.of_frame
    intro p hp
    have low := hp.1
    have addr := endpoint_nat hd
    apply mem p
    · exact ne_of_apply_ne BitVec.toNat (by omega)
    · apply ne_of_apply_ne BitVec.toNat
      rw [BitVec.toNat_add, addr, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · apply ne_of_apply_ne BitVec.toNat
      rw [BitVec.toNat_add, addr, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨w,range⟩ := Retained.terminal_mark a.ready hf hd h
  have trace : Retained.Trace h s t 15 := Retained.ordinary (su.trans ut)
  have eq := trace.unique range.trace
  subst w
  refine ⟨t,range,stored_iff.mpr ?_,lo.trans ((regs _ (by decide)).trans a.node.1),
    mid.trans ((regs _ (by decide)).trans a.node.2.1),
    high.trans ((regs _ (by decide)).trans a.node.2.2)⟩
  exact (keep _ (index_lt hf hd le_rfl)).trans ((Retained.changed e).trans (HT3Disclose.live_eq a.node))

#print axioms answer_packet
#print axioms round
#print axioms terminal
end Alias29.U2752.Signer.HT3Marks
