import HT3LaunchAppendPair2752
import HT3LaunchWaiting1282752
import HT3LaunchRefillWords2752

/-! Append the second record in frame 256. The caller at frame 128
still has its original right record and the next left draw is ready. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z x y t v u : MachineState}
  {k n p : Nat} {w : List Word}

theorem PairAppend.live (b : PairAppend m h t v u n p) (a : LiveHeap s t w)
    (changed : t.getReg .x4 ∈ w) (bound : 0xb2010 ≤ (TopHash.start t).toNat) :
    LiveHeap s u w := by
  refine ⟨b.tree.trans a.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (a.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.inserted.regs _ (by decide)
  · intro q lo hi ne
    exact (b.keep q (by rintro rfl; exact ne changed) (by omega) (.inl (by omega))).trans
      (a.keep q lo hi ne)

structure Return256 (m : Mode) (h : Hash) (s t v u : MachineState) : Prop where
  input : Pair256 m t
  words : TopHash.pairWords t = refillWords s t (h (TopHash.packet (reloadWords s)))
  append : PairAppend m h t v u 1 1
  start : word u (addr 256) 0 = 0x48f450
  finish : (word u (addr 256) 4).toNat = 0x48f490
  step : word u (addr 256) 24 = 2
  cursor : word u (addr 256) 28 = 0x4bbcd8
  zero : label u 0x48f470 = 0
  waiting : Waiting128 u
  resume : LeftReturn m u 128 0x48f470 0x48f7f8
  live : LiveHeap s u refilledWrites
  marks : ∀ q, Retained.Bank q → u.getMem q = t.getMem q

theorem Compared256.append (b : Compared256 m h s z y t k) (a : Pair256 m t)
    (prior : Prepared m h s x z) : ∃ v u, Return256 m h s t v u := by
  obtain ⟨v,u,out⟩ := append_pair a.pc a.mode a.ready a.table h
  have frame := (out.inserted.regs .x4 (by decide)).trans a.frame
  have keep (q : Word) (ne : q ≠ addr 256) (low : 0x2060 ≤ q.toNat)
      (far : q.toNat < 0x48f450 ∨ 0x48f490 ≤ q.toNat) : u.getMem q = t.getMem q := by
    apply out.keep q (by rw [a.frame]; exact ne) low
    rw [a.start,a.slot]
    exact far
  have waiting : Waiting128 u := by
    apply (b.waiting prior).move
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> exact keep _ (by decide) (by decide) (by decide)
  have start : word u (addr 256) 0 = 0x48f450 := by
    have e := out.inserted.startEq.trans a.start
    rw [TopHash.start,frame] at e
    exact e
  have parent : field u 20 = addr 128 := by
    rw [field,frame,word,keep _ (by decide) (by decide) (by decide)]
    have e := a.parent
    rw [TopHash.parent,a.frame] at e
    exact e
  refine ⟨v,u,a,b.words a,out,start,?_,?_,?_,?_,waiting,
    ⟨out.pc,out.mode,frame,parent,waiting.step,?_,waiting.right,
      by unfold slotOK; decide,by unfold slotOK; decide,by decide⟩,
    out.live b.live (by rw [a.frame]; unfold refilledWrites; decide) (by rw [a.start]; decide),?_⟩
  · have e := out.inserted.endEq
    rw [TopHash.slot,frame,a.slot] at e
    exact e
  · rw [word,keep _ (by decide) (by decide) (by decide)]; exact a.step
  · rw [word,keep _ (by decide) (by decide) (by decide)]; exact a.cursor
  · have e := out.record.label
    rw [a.slot,Nat.mod_one] at e
    have zero : extractWord32 (u.getMem (0x48f470+24)) 0 = 0 := BitVec.eq_of_toNat_eq e
    exact congrArg (BitVec.zeroExtend 64) zero
  · change word u (addr 256) 0 + 32 = _
    rw [start]; rfl
  · intro q bank
    have lo := bank.1
    exact keep q (by rintro rfl; exact absurd lo (by decide)) (by omega) (.inr (by omega))

/-- Read back both reply limbs and child references from the new slot. -/
theorem Return256.record (a : Return256 m h s t v u) :
    u.getMem 0x48f470 = (parentAnswer h t).extractLsb' 0 64 ∧
    u.getMem 0x48f478 = TopHash.high (parentAnswer h t) ∧
    extractWord32 (u.getMem 0x48f480) 0 = 0x4bbb70 ∧
    extractWord32 (u.getMem 0x48f480) 1 = 0x4bbcb8 ∧ label u 0x48f470 = 0 := by
  obtain ⟨lo,hi,left,right,_⟩ := a.append.record
  rw [a.input.slot] at lo hi left right
  rw [a.input.left] at left
  rw [a.input.right] at right
  exact ⟨lo,hi,left,right,a.zero⟩

/-- A full twin marks both slots. A miss leaves the new flag clear. -/
theorem Return256.flags (a : Return256 m h s t v u) :
    (¬ Matched.equal t (parentAnswer h t) 0 ∧ u.getReg .x26 = t.getReg .x26 ∧
      extractWord32 (u.getMem 0x48f488) 1 = 0) ∨
    (Matched.equal t (parentAnswer h t) 0 ∧ u.getReg .x26 = 1 ∧
      extractWord32 (u.getMem 0x48f468) 1 = 1 ∧ extractWord32 (u.getMem 0x48f488) 1 = 1) := by
  rcases a.append.twins with ⟨miss,reg,fresh⟩ | ⟨i,hi,_,hit,reg,old,fresh⟩
  · rw [a.input.slot] at fresh
    exact .inl ⟨miss 0 (by decide),reg,fresh⟩
  have zero : i = 0 := by omega
  subst i
  rw [Matched.old,a.input.start] at old
  rw [a.input.slot] at fresh
  exact .inr ⟨hit,reg,old,fresh⟩

#print axioms Return256.flags
#print axioms PairAppend.live
#print axioms Compared256.append
#print axioms Return256.record
end Alias29.U2752.HT3.Launch.Group
