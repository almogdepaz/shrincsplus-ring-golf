import HT3LaunchLazyResult2752

/-! One lazy draw, including every skipped label, a possible fixed
HASH and insertion, and the return to resume or seek. -/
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

variable {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {k n p i steps blocks : Nat}

structure Transition (m : Mode) (h : Hash) (s u z : MachineState) (a : Draw)
    (w : List Word) (k n p steps blocks : Nat) : Prop where
  run : Runs m h u z steps (steps+147*blocks) blocks
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  result :
    (blocks = 0 ∧ steps = k+(4*a.remaining+5) ∧ Exhausted m u z a ∧
      Seeking m s z ((addr a.j+24) :: w) a.j) ∨
    (blocks = 1 ∧ ∃ i t v, steps = k+(4*i+9)+(43+scanSteps v n) ∧
      Steps m.image u (k+(4*i+9)) (k+(4*i+9)) t ∧ Returned m h s u t v z a w n p i)

/-- No label oracle is needed. Choose the least equal partner in the
unconsumed suffix, or exhaust all of it and return to seek. -/
theorem Entry.run (e : Entry m u a k) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    ∃ z steps blocks, Transition m h s u z a w k n p steps blocks := by
  classical
  by_cases has : ∃ i < a.remaining, a.equal u i
  · obtain ⟨hi,eq⟩ := Nat.find_spec has
    have no : a.missed u (Nat.find has) := fun q lt hq =>
      Nat.find_min has lt ⟨lt_trans lt hi,hq⟩
    obtain ⟨t,front,b⟩ := e.found l hi no eq
    obtain ⟨v,z,out⟩ := b.emit l r live link o
    have run := LeafAll.join (LeafAll.steps front) out.append.run
    exact ⟨z,_,1,LeafAll.price_eq run rfl (by omega) rfl,out.marks,
      .inr ⟨rfl,_,t,v,rfl,front,out⟩⟩
  have no : a.missed u a.remaining := fun q lt hq => has ⟨q,lt,hq⟩
  obtain ⟨z,front,b⟩ := e.exhausted l no
  exact ⟨z,_,0,LeafAll.steps front,b.marks l,.inl ⟨rfl,rfl,b,b.pc,b.frame,b.mode,
    fun hx => l.link link (.tail _ hx),b.live l live⟩⟩

theorem Transition.bound (b : Transition m h s u z a w k n p steps blocks) :
    blocks ≤ 1 ∧ steps ≤ k+(4*a.remaining+5)+(48+7*n)*blocks := by
  rcases b.result with ⟨rfl,rfl,_⟩ | ⟨rfl,i,t,v,price,_,out⟩
  · simp
  have lt := out.choice.lt
  have scan := TopTwins.scanCost_bound v 0 n
  unfold scanSteps at price
  simp only [Nat.mul_one]
  omega

/-- A saved cursor points just past the matching record. The next
iteration can therefore use the same layout with a strictly shorter suffix. -/
def Draw.next (a : Draw) (i : Nat) := {a with seen := a.seen+i+1}

theorem Found.next {t : MachineState} (b : Found m u t a i) (l : Layout u a) :
    (a.next i).cursor = a.partner i + 32 ∧
    (a.next i).seen ≤ a.length ∧ (a.next i).remaining + i + 1 = a.remaining := by
  have lt := b.lt
  have seen := l.count
  unfold Draw.remaining at *
  simp only [Draw.next,Draw.cursor,Draw.partner,Draw.length]
  constructor
  · rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · unfold Draw.length at lt seen
    omega

/-- Both child STARTs remain readable after insertion. Only the
new cursor and shorter suffix are needed for the same draw later. -/
theorem Returned.next {t v : MachineState} (b : Returned m h s u t v z a w n p i)
    (l : Layout u a) (o : Output u w a.j n p) :
    Layout z (a.next i) ∧ word z (addr a.j) 28 = (a.next i).cursor ∧
      (a.next i).remaining < a.remaining := by
  obtain ⟨cur,le,len⟩ := b.choice.next l
  have lo := l.lo
  have hi := l.hi
  have low := o.low
  have parent := Frames.addr_nat (j := a.j) (by omega)
  have state := l.state
  have stable (j : Nat) (small : a.j < j) (large : j < 824) :
      word z (addr j) 0 = word u (addr j) 0 := by
    have pos := Frames.addr_nat (j := j) (by omega)
    have keep := b.keep (addr j)
      (by intro e; have := congrArg BitVec.toNat e; omega)
      (by intro e; have := congrArg BitVec.toNat e; omega) (.inr (by omega)) (.inl (by omega))
    rw [← first_eq,← first_eq,first,first,keep]
  refine ⟨⟨lo,hi,b.append.mode,b.step,?_,?_,l.valid,l.low,l.align,l.high,le⟩,b.cur.trans cur.symm,
    by omega⟩
  · change word z (addr a.child) 0 + BitVec.ofNat 64 (32*a.k) = a.drawn
    rw [stable _ (by unfold Draw.child; split <;> omega) (by unfold Draw.child; split <;> omega)]
    exact l.draw
  · change word z (addr a.sibling) 0 = a.base
    rw [stable _ (by unfold Draw.sibling; split <;> omega) (by unfold Draw.sibling; split <;> omega)]
    exact l.start

#print axioms Returned.next
#print axioms Entry.run
#print axioms Transition.bound
#print axioms Found.next
end Alias29.U2752.HT3.Launch.Group.Lazy
