import HT3MarksPair

/-! Execute the actual mark store and the two-way pair selector.
The retained value is from before any high bits of the pair enter x15. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {f d k : Nat} {x : Node} {es : List Node} {h : Hash}

def Protected (d : Nat) (p : Word) :=
  p.toNat = 0x2008 ∨ (d < 13 ∧ 0x2020 ≤ p.toNat ∧ p.toNat < 0x2040) ∨
    (0x6000 ≤ p.toNat ∧ p.toNat < 0x6210)

structure Context (s : MachineState) (f d : Nat) (es : List Node) : Prop where
  baseReg : s.getReg .x30 = base f d
  tree : s.getMem 0x2008 = 0
  pad : d < 13 → Pad s
  ends : Ends s d es

theorem Context.keep (a : Context s f d es) (hd : d < 22)
    (hdr : t.getReg .x30 = s.getReg .x30)
    (frame : ∀ p, Protected d p → t.getMem p = s.getMem p) : Context t f d es := by
  refine ⟨hdr.trans a.baseReg,(frame 0x2008 (.inl (by decide))).trans a.tree,?_,
    a.ends.keep hd.le ?_⟩
  · intro small p hp
    rw [frame, a.pad small p hp]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact .inr (.inl ⟨small,by decide,by decide⟩)
  · intro p lo hi
    exact frame _ (.inr (.inr ⟨lo,by omega⟩))

private theorem store_frame {j : Nat} (w : Written s t j) (hj : j < 389340)
    (p : Word) (hp : Protected d p) : t.getMem p = s.getMem p := by
  have b := low_nat hj
  have c := low8_nat hj
  have z := high_nat hj
  have aligned := alignToDword_toNat (high j)
  unfold Protected at hp
  exact w.frame _ (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

/-- Both images reach the same header packet, with or without the
pair selected from earlier endpoints. -/
theorem route_packet {m : Mode} (pc : s.pc = m.test + 4) (hd : d < 22)
    (hk : k < LeafMark.last d) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (dst : s.getReg .x10 = 0x2000)
    (buf : s.getReg .x28 = 0x6000) (ctx : Context s f d es)
    (node : NodeRegs s .x13 .x14 .x15 x) :
    ∃ u c, Steps m.image s (2 + Retained.extra d k) c u ∧ u.pc = m.header ∧
      RegsPreserved Fold.changed s u ∧ Context u f d es ∧ Packet u x (pair d k es) ∧
      ∀ a, Retained.Bank a → u.getMem a = s.getMem a := by
  obtain ⟨t,run,atT,regs,mem⟩ := select_run (m := m) pc digit hd
  have next := ctx.keep (t := t) hd (regs _ (by decide)) (fun p _ => mem p)
  have value : NodeRegs t .x13 .x14 .x15 x :=
    ⟨(regs _ (by decide)).trans node.1, (regs _ (by decide)).trans node.2.1,
      (regs _ (by decide)).trans node.2.2⟩
  by_cases small : d < 13
  · rw [if_pos small] at atT
    rw [Retained.extra, dif_neg (by omega)]
    exact ⟨t,_,run,atT,regs.mono (by decide),next,
      Packet.plain small value (next.pad small),fun p _ => mem p⟩
  · rw [if_neg small] at atT
    let i : Fin 9 := ⟨d-13,by omega⟩
    have ix : 13+i.val = d := by change 13+(d-13) = d; omega
    have limit : k < 42 := by unfold LeafMark.last at hk; split at hk <;> omega
    obtain ⟨u,tu,atU,load⟩ := Fold.select_pair i limit atT
      (by rw [ix,regs _ (by decide),digit]) ((regs _ (by decide)).trans st)
      ((regs _ (by decide)).trans dst) ((regs _ (by decide)).trans buf)
    rw [Retained.extra,dif_pos (show 13 ≤ d ∧ d < 22 by omega)]
    refine ⟨u,_,run.trans tu,atU,regs.trans load.regs (by decide) (by decide),
      next.keep hd (load.regs _ (by decide)) ?_,?_,?_⟩
    · intro p hp
      exact load.frame _ (by unfold Protected at hp; omega)
    · rw [← ix]
      exact Packet.absorb i limit load value (ix.symm ▸ next.ends)
    · intro p hp
      have := hp.1
      exact (load.frame p (by omega)).trans (mem p)

structure AtMark (s : MachineState) (f d k : Nat) (es : List Node) (x : Node) : Prop where
  ready : Ready .sign s f d k
  ctx : Context s f d es
  node : NodeRegs s .x13 .x14 .x15 x

theorem prepare (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ u, Retained.Trace h s u (6 + (2 + Retained.extra d k)) ∧
      u.pc = Mode.sign.header ∧ Ports u ∧ u.getReg .x29 = BitVec.ofNat 64 k ∧
      Context u f d es ∧ Packet u x (pair d k es) ∧
      HT3Disclose.Stored u (LeafMark.index f d k) x := by
  have r := a.ready
  obtain ⟨t,run,pc,_,regs,w⟩ := mark r.pc hf hd hk.le r.step r.stop r.ptr
  rw [if_neg hk.ne] at pc
  have ctx := a.ctx.keep hd (regs _ (by decide)) (store_frame w (index_lt hf hd hk.le))
  obtain ⟨u,_,path,atU,ru,cu,packet,mem⟩ := route_packet pc hd hk
    ((regs _ (by decide)).trans r.digit) ((regs _ (by decide)).trans r.step)
    ((regs _ (by decide)).trans r.ports.input) ((regs _ (by decide)).trans r.ends) ctx
    ⟨(regs _ (by decide)).trans a.node.1,(regs _ (by decide)).trans a.node.2.1,
      (regs _ (by decide)).trans a.node.2.2⟩
  have pre : RegsPreserved [.x6,.x15,.x20,.x21,.x22,.x24] s u :=
    regs.trans ru (by decide) (by decide)
  have ports : Ports u := ⟨(pre _ (by decide)).trans r.ports.mode,
    (pre _ (by decide)).trans r.ports.input,(pre _ (by decide)).trans r.ports.len,
    (pre _ (by decide)).trans r.ports.output,(pre _ (by decide)).trans r.ports.radix⟩
  refine ⟨u,(Retained.ordinary run).trans (Retained.ordinary path),atU,ports,(pre _ (by decide)).trans r.step,
    cu,packet,HT3Disclose.stored_iff.mpr ?_⟩
  exact (Retained.same mem (index_lt hf hd hk.le)).trans
    ((Retained.changed w).trans (HT3Disclose.live_eq a.node))

#print axioms route_packet
#print axioms prepare
end Alias29.U2752.Signer.HT3Marks
