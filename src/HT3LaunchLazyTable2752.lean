import HT3LaunchLazySearch2752

/-! Recover the matched handler's table from the installed heap,
the current output length and one available slot in the record area. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u t : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {n p i : Nat}

theorem Layout.node (l : Layout u a) : (addr a.j).toNat + 64 ≤ 0xb2000 := by
  have hi := l.hi
  rw [Frames.addr_nat (by omega)]
  omega

theorem Layout.state (l : Layout u a) : (addr a.j + 24).toNat = (addr a.j).toNat + 24 := by
  have h := l.node
  have n24 : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega),n24]

theorem Saved.live (b : Saved u t a) (l : Layout u a) (live : LiveHeap s u w) :
    LiveHeap s t ((addr a.j+24) :: w) := by
  have hi := l.hi
  have far := (frame_bounds (j := a.j) (by have := l.lo; omega) (by omega)).1
  refine ⟨(b.keep _ (far.ne 24 0x2008 (by decide) (by decide)).symm).trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (b.keep q safe.1).trans (live.keep q lo hi safe.2)

theorem Saved.marks (b : Saved u t a) (l : Layout u a) :
    ∀ q, Retained.Bank q → t.getMem q = u.getMem q := by
  intro q bank
  apply b.keep
  rintro rfl
  have hi := l.node
  have low := bank.1
  rw [l.state] at low
  omega

theorem Layout.link (l : Layout u a) (link : 0xb2000 ∉ w) :
    0xb2000 ∉ addr a.j :: (addr a.j+24) :: w := by
  have hi := l.node
  have base : (0xb2000 : Word).toNat = 0xb2000 := rfl
  have ptr := l.state
  simp only [List.mem_cons,not_or]
  exact ⟨by intro e; have := congrArg BitVec.toNat e; omega,
    by intro e; have := congrArg BitVec.toNat e; omega,link⟩

/-- The node and caller links are still those of the installed heap.
START and END reflect any number of prior insertions. -/
structure Output (u : MachineState) (w : List Word) (j n p : Nat) : Prop where
  node : untouched w (addr j + 16)
  caller : untouched w (addr (j/2) + 8)
  fit : Fits p
  modulus : ((Frames.w (Frames.modulus (j/2))).truncate 32).zeroExtend 64 = divisor p
  low : 0xb2010 ≤ (word u (addr j) 0).toNat
  aligned : (word u (addr j) 0).toNat % 8 = 0
  count : (word u (addr j) 0).toNat + 32*n = (word u (addr j) 4).toNat
  high : (word u (addr j) 4).toNat + 32 ≤ 0x830000

theorem Saved.slots (b : Saved u t a) :
    TopHash.start t = word u (addr a.j) 0 ∧ TopHash.slot t = word u (addr a.j) 4 := by
  have diff : addr a.j ≠ addr a.j + 24 := by simp
  rw [TopHash.start,TopHash.slot,b.frame,b.keep _ diff]
  constructor <;> rw [word] <;> simp only [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
    show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] <;> rfl

theorem Found.ready (b : Found m u t a i) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    TopHash.PairReady t ∧ Matched.Table t n p ∧ TopHash.parent t = addr (a.j/2) := by
  have lo := l.lo
  have hi := l.hi
  have node := frame_bounds (j := a.j) (by omega) (by omega)
  have up := frame_bounds (j := a.j/2) (by omega) (by omega)
  have now := Frames.addr_nat (j := a.j) (by omega)
  have above := Frames.addr_nat (j := a.j/2) (by omega)
  have link' : 0xb2000 ∉ (addr a.j+24) :: w := fun hx => l.link link (.tail _ hx)
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := (b.live l live).installed r link'
  have safe (q : Word) (ok : untouched w q) (ne : q ≠ addr a.j+24) :
      untouched ((addr a.j+24) :: w) q := by
    simp only [untouched,List.mem_cons,not_or] at ok ⊢
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ne,ok.2.2.2.2⟩
  have par : TopHash.parent t = addr (a.j/2) := by
    have field := heap.readback a.j (by omega) (by omega)
    rw [TopHash.parent,b.frame]
    refine (live_word mem a.j 20 node.1.align (safe _ o.node ?_)).trans
      ((congrArg (BitVec.zeroExtend 64) field.parent).trans ?_)
    · exact fun e => absurd ((BitVec.add_right_inj _).mp e) (by decide)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have modEq : TopHash.modulus t = divisor p := by
    have field := heap.readback (a.j/2) (by omega) (by omega)
    have ne : addr (a.j/2)+8 ≠ addr a.j+24 := by
      intro eq
      have e := congrArg BitVec.toNat eq
      have n8 : (8 : Word).toNat = 8 := rfl
      rw [l.state,BitVec.toNat_add_of_lt (by omega)] at e
      omega
    rw [TopHash.modulus,par]
    exact (live_word mem (a.j/2) 12 up.1.align (safe _ o.caller ne)).trans
      ((congrArg (BitVec.zeroExtend 64) field.modulus).trans o.modulus)
  obtain ⟨start,slot⟩ := b.toSaved.slots
  have dest : slotOK (TopHash.slot t) := by
    have low := o.low
    have al := o.aligned
    have count := o.count
    rw [slot]
    exact ⟨by omega,o.high,by omega⟩
  have span (q : Word) (valid : slotOK q) : TopHash.Span q 16 := by
    obtain ⟨lb,hb,al⟩ := slot_span valid
    exact ⟨lb,by omega,al⟩
  have ready : TopHash.PairReady t := by
    refine ⟨ports,?_,by rw [b.frame]; exact node.1,?_,?_⟩
    · rw [b.frame,ref]
      intro eq
      rw [eq] at now
      change 0x92040 = _ at now
      omega
    · rw [b.left,Draw.left]
      split
      · exact span _ (l.partner b.lt)
      · exact span _ l.valid
    · rw [b.right,Draw.rhs]
      split
      · exact span _ l.valid
      · exact span _ (l.partner b.lt)
  exact ⟨ready,⟨⟨ready.nodeFrame,par.symm ▸ up.1,slot_span dest,
      by rw [b.frame]; exact node.2.trans dest.1,by rw [par]; exact up.2.trans dest.1⟩,
    by rw [b.frame,start]; exact node.2.trans o.low,
    by rw [start]; exact o.aligned,by rw [start,slot]; exact o.count,o.fit,modEq⟩,par⟩

#print axioms Layout.node
#print axioms Layout.state
#print axioms Saved.live
#print axioms Saved.marks
#print axioms Layout.link
#print axioms Saved.slots
#print axioms Found.ready
end Alias29.U2752.HT3.Launch.Group.Lazy
