import HT3MatchedFields2752

/-! Execute a successful ordered partner search, save its cursor and
insert the pair. The query is determined by the inputs to partner. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopCombine (loc)
open TopHash
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

variable {im : Image} {b : Word} {s t u : MachineState} {m n i : Nat} {w : Word}

def left (s : MachineState) (i : Nat) :=
  if s.getReg .x14 != 0 then TopSeek.slot s i else s.getReg .x20
def right (s : MachineState) (i : Nat) :=
  if s.getReg .x14 != 0 then s.getReg .x20 else TopSeek.slot s i
def arranged (s : MachineState) (i : Nat) :=
  (s.setReg .x17 (left s i)).setReg .x18 (right s i)
def cursorWord (s : MachineState) (i : Nat) :=
  replaceWord32 (s.getMem (TopSeek.stateAddr s)) 1 ((TopSeek.slot s i + 32).truncate 32)

structure Sources (s : MachineState) (i : Nat) : Prop where
  ports : Ports s
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  l : Span (left s i) 16
  r : Span (right s i) 16
  leftAfter : (s.getReg .x4).toNat + 64 ≤ (left s i).toNat
  rightAfter : (s.getReg .x4).toNat + 64 ≤ (right s i).toNat
  separate : parent s + 8 ≠ TopSeek.stateAddr s

theorem Table.moved (h : Table s n m) (save : TopSeek.Write s t w)
    (sep : parent s + 8 ≠ TopSeek.stateAddr s) : Table t n m := by
  have diff (d : Word) (ne : d ≠ 24) :
      s.getReg .x4 + d ≠ TopSeek.stateAddr s :=
    fun eq => ne ((BitVec.add_right_inj _).mp eq)
  have addr : s.getReg .x4 ≠ TopSeek.stateAddr s := by simpa using diff 0 (by decide)
  have startEq : start t = start s := by rw [start,start,save.frame,save.keep _ addr]
  have dest : slot t = slot s := by rw [slot,slot,save.frame,save.keep _ addr]
  have par : parent t = parent s := by rw [parent,parent,save.frame,save.keep _ (diff _ (by decide))]
  have modEq : modulus t = modulus s := by rw [modulus,modulus,par,save.keep _ sep]
  refine ⟨?_,by rw [save.frame,startEq]; exact h.before,
    by rw [startEq]; exact h.aligned,by rw [startEq,dest]; exact h.count,h.fit,modEq.trans h.modEq⟩
  constructor <;> simp only [save.frame,par,dest]
  exacts [h.space.nodeFrame,h.space.parentFrame,h.space.dest,h.space.nodeBefore,h.space.parentBefore]

theorem Sources.ready (src : Sources s i) (h : Table s n m) (save : TopSeek.Write s t w)
    (l : t.getReg .x17 = left s i) (r : t.getReg .x18 = right s i) :
    PairReady t := by
  have p := src.ports
  have ports : Ports t :=
    ⟨(save.regs _ (by decide)).trans p.mode,(save.regs _ (by decide)).trans p.src,
     (save.regs _ (by decide)).trans p.bytes,(save.regs _ (by decide)).trans p.dst,
     (save.regs _ (by decide)).trans p.radix⟩
  exact ⟨ports,by rw [save.frame,save.regs .x6 (by decide)]; exact src.nonroot,
    by rw [save.frame]; exact h.space.nodeFrame,by rw [l]; exact src.l,by rw [r]; exact src.r⟩

theorem Sources.packet (src : Sources s i) (h : Table s n m) (save : TopSeek.Write s t w)
    (l : t.getReg .x17 = left s i) (r : t.getReg .x18 = right s i) :
    pairWords t = pairWords (arranged s i) := by
  have upper := h.space.nodeFrame.hi
  have lower := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have mark : (TopSeek.stateAddr s).toNat = (s.getReg .x4).toNat + 24 := by
    rw [TopSeek.stateAddr, BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 24 < 2^64; omega)]
    rfl
  have far (p : Word) (lat : (s.getReg .x4).toNat + 64 ≤ p.toNat) (v : Span p 16) :
      p ≠ TopSeek.stateAddr s ∧ p+8 ≠ TopSeek.stateAddr s := by
    have bound := v.hi
    have add : (p+8).toNat = p.toNat+8 := by
      rw [BitVec.toNat_add_of_lt (by change p.toNat + 8 < 2^64; omega)]; rfl
    exact ⟨by intro eq; rw [eq] at lat; omega,by intro eq; rw [eq] at add; omega⟩
  have ld := far _ src.leftAfter src.l
  have rd := far _ src.rightAfter src.r
  have tree : (0x2008 : Word) ≠ TopSeek.stateAddr s := by
    intro eq; rw [← eq] at mark; change 0x2008 = _ at mark; omega
  have head : s.getReg .x4 + 32 ≠ TopSeek.stateAddr s :=
    fun eq => (by decide : (32 : Word) ≠ 24) ((BitVec.add_right_inj _).mp eq)
  funext k
  match k with
  | 0 => rw [pairWords,header,save.frame,save.keep _ head]; rfl
  | 1 => rw [pairWords,save.keep _ tree]; rfl
  | 2 => rw [pairWords,l,save.keep _ ld.1]; rfl
  | 3 => rw [pairWords,l,save.keep _ ld.2]; rfl
  | 4 => rw [pairWords,r,save.keep _ rd.1]; rfl
  | 5 => rw [pairWords,r,save.keep _ rd.2]; rfl
  | _+6 => rfl

theorem partner (c : Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 39)
    (h : Table s n m) (src : Sources s i) (no : TopSeek.Skipped s i)
    (present : TopSeek.Present s i)
    (eq : s.getReg .x21 = TopSeek.label s (TopSeek.slot s i)) :
    SimRun im s (hQuery (packet (pairWords (arranged s i)))) ((4*i+9) + (43+(7*n+8)))
      (fun t a cost => ∃ u, TopSeek.Write s u (cursorWord s i) ∧
        u.getReg .x17 = left s i ∧ u.getReg .x18 = right s i ∧ Table u n m ∧
        Inserted b u t a n m ∧ ∃ k ≤ 7*n+8, cost = ⟨4*i+9+(43+k),4*i+9+(190+k),1,1⟩) := by
  have valid := h.space.nodeFrame
  obtain ⟨u,steps,next,save,l,r⟩ :=
    TopSeek.found c.scan pc ⟨valid.align,valid.hi⟩ no present eq
  have here : u.pc = loc b 240 := by rw [next,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  have table := h.moved save src.separate
  have sim := run c here (src.ready h save l r) table
  rw [src.packet h save l r] at sim
  refine (SimRun.steps_then steps sim).conseq le_rfl ?_
  rintro t a cost ⟨_,⟨out,k,le,rfl⟩,_,rfl⟩ _
  exact ⟨u,save,l,r,table,out,k,le,rfl⟩

#print axioms Sources.packet
#print axioms partner
end Alias29.U2752.HT3.Matched
