import HT3LaunchLazyTable2752

/-! Execute the actual pair call. The packet is identified before the
scan, and return to the caller preserves the live row and signer marks. -/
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

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {n p i : Nat}

def Draw.words (a : Draw) (u : MachineState) (i : Nat) : Nat → Word
  | 0 => u.getMem (addr a.j + 32)
  | 1 => u.getMem 0x2008
  | 2 => u.getMem (a.left i)
  | 3 => u.getMem (a.left i+8)
  | 4 => u.getMem (a.rhs i)
  | 5 => u.getMem (a.rhs i+8)
  | _ => 0

theorem Found.words (b : Found m u t a i) (l : Layout u a) :
    TopHash.pairWords t = a.words u i := by
  have lo := l.lo
  have hi := l.hi
  have far (q : Word) (ok : slotOK q) : q ≠ addr a.j + 24 ∧ q+8 ≠ addr a.j + 24 := by
    obtain ⟨lb,hb,_⟩ := ok
    have size := l.node
    have state := l.state
    have n8 : (8 : Word).toNat = 8 := rfl
    constructor
    · intro eq; rw [eq] at lb; omega
    · intro eq; rw [← eq,BitVec.toNat_add_of_lt (by omega)] at state; omega
  have left := far (a.left i) (by rw [Draw.left]; split; exact l.partner b.lt; exact l.valid)
  have right := far (a.rhs i) (by rw [Draw.rhs]; split; exact l.valid; exact l.partner b.lt)
  have tree := (frame_bounds (j := a.j) (by omega) (by omega)).1.ne 24 0x2008 (by decide) (by decide)
  funext r
  match r with
  | 0 => rw [TopHash.pairWords,TopHash.header,b.frame,b.keep _
      (fun e => absurd ((BitVec.add_right_inj _).mp e) (by decide))]; rfl
  | 1 => rw [TopHash.pairWords,b.keep _ tree.symm]; rfl
  | 2 => rw [TopHash.pairWords,b.left,b.keep _ left.1]; rfl
  | 3 => rw [TopHash.pairWords,b.left,b.keep _ left.2]; rfl
  | 4 => rw [TopHash.pairWords,b.right,b.keep _ right.1]; rfl
  | 5 => rw [TopHash.pairWords,b.right,b.keep _ right.2]; rfl
  | _+6 => rfl

structure Returned (m : Mode) (h : Hash) (s u t v z : MachineState) (a : Draw)
    (w : List Word) (n p i : Nat) : Prop where
  choice : Found m u t a i
  words : TopHash.pairWords t = a.words u i
  append : PairAppend m h t v z n p
  frame : z.getReg .x4 = addr a.j
  parent : field z 20 = addr (a.j/2)
  start : word z (addr a.j) 0 = word u (addr a.j) 0
  finish : (word z (addr a.j) 4).toNat = (word u (addr a.j) 4).toNat + 32
  step : word z (addr a.j) 24 = BitVec.ofNat 64 a.step
  cur : word z (addr a.j) 28 = a.partner i + 32
  live : LiveHeap s z (addr a.j :: (addr a.j+24) :: w)
  link : 0xb2000 ∉ addr a.j :: (addr a.j+24) :: w
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q

theorem Found.emit (b : Found m u t a i) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    ∃ v z, Returned m h s u t v z a w n p i := by
  obtain ⟨ready,table,par⟩ := b.ready l r live link o
  obtain ⟨v,z,out⟩ := append_pair b.pc b.mode ready table h
  have frame := (out.inserted.regs .x4 (by decide)).trans b.frame
  obtain ⟨start,slot⟩ := b.slots
  have low := o.low
  have high := o.high
  have count := o.count
  have node := l.node
  have keep (d : Word) (small : 0 < d.toNat) (bound : d.toNat < 64) :
      z.getMem (addr a.j+d) = t.getMem (addr a.j+d) := by
    have n := Frames.addr_nat (j := a.j) (by have := l.hi; omega)
    have sum : (addr a.j+d).toNat = (addr a.j).toNat + d.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    exact out.keep _ (by rw [b.frame]; intro eq; rw [eq] at sum; omega)
      (by omega) (.inl (by rw [start]; omega))
  have live' : LiveHeap s t (addr a.j :: (addr a.j+24) :: w) := by
    have prior := b.live l live
    exact ⟨prior.tree,prior.regs,fun q lo hi safe => prior.keep q lo hi (fun hx => safe (.tail _ hx))⟩
  refine ⟨v,z,b,b.words l,out,frame,?_,?_,?_,?_,?_,
    out.live live' (by rw [b.frame]; simp) (by rw [start]; exact low),l.link link,?_⟩
  · rw [field,frame,word,keep _ (by decide) (by decide)]
    rw [TopHash.parent,b.frame] at par
    exact par
  · have start' := out.inserted.startEq.trans start
    rw [TopHash.start,frame] at start'
    rw [← first_eq]; exact start'
  · have end' := out.inserted.endEq
    rw [slot,TopHash.slot,frame] at end'
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
    exact end'
  · rw [word,keep _ (by decide) (by decide)]; exact b.step
  · rw [word,keep _ (by decide) (by decide)]; exact b.cur
  · intro q bank
    have lo := bank.1
    exact (out.keep q (by rw [b.frame]; rintro rfl; omega)
      (by omega) (.inr (by rw [slot]; omega))).trans (b.marks l q bank)

theorem Returned.keep (b : Returned m h s u t v z a w n p i) (q : Word)
    (ne : q ≠ addr a.j) (state : q ≠ addr a.j + 24)
    (outside : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (away : q.toNat < (word u (addr a.j) 0).toNat ∨ (word u (addr a.j) 4).toNat+32 ≤ q.toNat) :
    z.getMem q = u.getMem q := by
  obtain ⟨start,slot⟩ := b.choice.slots
  exact (PendingRead.insertion_keeps b.append.table b.append.inserted q outside
    (by rw [b.choice.frame]; exact ne) (by rw [start,slot]; exact away)).trans (b.choice.keep q state)

#print axioms Found.words
#print axioms Found.emit
#print axioms Returned.keep
end Alias29.U2752.HT3.Launch.Group.Lazy
