import HT3LaunchLeftCompare2752
import HT3LaunchRefilled2752

/-! Follow a nonempty left refill back to STEP two. Retain the
updated tip, the parent list bounds and the state for either continuation. -/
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

variable {m : Mode} {h : Hash} {s z y u v t : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k j : Nat} {w : List Word} {a d r : Word}

/-- The append history ties the second left slot to START + 32. -/
theorem Appended.left_return (b : Appended m h s u v y w (2*j) a d 1) (lo : 2 ≤ j)
    (step : word y (addr j) 24 = 2) (other : word y (addr (2*j+1)) 0 = r) (hr : slotOK r) :
    LeftReturn m y j d r := by
  have bound := b.offer.input.bounds.2
  refine ⟨b.pc,b.mode,b.frame,?_,step,?_,other,b.offer.input.high,hr,lo,by omega⟩
  · rw [b.parent,show 2*j/2 = j by omega]
  · have count := b.offer.input.entries
    have n : (32 : Word).toNat = 32 := rfl
    rw [b.start]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,n,Nat.mod_eq_of_lt (by omega)]
    omega

/-- The new parent write is to the same doubleword changed when
advancing STEP. No additional frame words become unavailable. -/
theorem LeftCompared.live (b : LeftCompared m y t j d r) (heap : LiveHeap s y w)
    (changed : addr j+24 ∈ w) (low : addr j+24 ≠ 0x2008) : LiveHeap s t w := by
  refine ⟨(b.keep _ low.symm).trans heap.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (heap.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.regs _ (by decide)
  · intro q lo hi ne
    exact (b.keep q (by rintro rfl; exact ne changed)).trans (heap.keep q lo hi ne)

def refilledWrites := addr 512 :: renewed

structure Compared256 (m : Mode) (h : Hash) (s z y t : MachineState) (k : Nat) : Prop where
  source : Refilled m h s z y k
  run : Steps m.image y 25 25 t
  result : LeftCompared m y t 256 0x4bbb70 0x4bbcb8
  start : word t (addr 256) 0 = 0x48f450
  finish : (word t (addr 256) 4).toNat = 0x48f470
  leftEnd : (word t (addr 512) 4).toNat = 0x4bbb90
  right : word t (addr 513) 0 = 0x4bbcb8
  leftLabel : label t 0x4bbb70 = 0
  live : LiveHeap s t refilledWrites
  marks : ∀ q, Retained.Bank q → t.getMem q = z.getMem q

theorem Refilled.compare (a : Refilled m h s z y k) :
    ∃ t, Compared256 m h s z y t k := by
  obtain ⟨u,v,_,back,_,_,_,_,out⟩ := a.trace
  obtain ⟨p,q,_,retry,_,_,advance,_,kept⟩ := back.trace
  have left := out.left_return (j := 256) (by decide) a.step a.right (by unfold slotOK; decide)
  obtain ⟨t,steps,b⟩ := left.compare
  have same : t.getMem (addr 256) = p.getMem (addr 256) :=
    (b.keep _ (by decide)).trans ((out.preserved.keep _ (by decide) (by decide) (by decide)).trans
      ((congrFun kept.mem _).trans (advance.keep _ (by decide))))
  refine ⟨t,a,steps,b,?_,?_,?_,?_,?_,b.live out.live (by unfold refilledWrites; decide) (by decide),?_⟩
  · rw [← first_eq,first,same]; exact retry.start
  · change ((extractWord32 (t.getMem (addr 256)) 1).zeroExtend 64).toNat = _
    rw [same]; exact retry.finish
  · rw [word,b.keep _ (by decide)]; exact out.finish
  · rw [word,b.keep _ (by decide)]; exact a.right
  · rw [label,word,b.keep _ (by decide)]; exact out.label
  · intro q bank
    exact (b.keep q (by rintro rfl; exact absurd bank.1 (by decide))).trans (a.marks q bank)

/-- Evaluate the test at the persisted records. A twin flag cannot change
the low label. The success cursor is in the right list. -/
theorem Compared256.outcome (b : Compared256 m h s z y t k) :
    (label t 0x4bbcb8 = 0 ∧ t.pc = loc (seek m) 99 ∧
      t.getReg .x17 = 0x4bbb70 ∧ t.getReg .x18 = 0x4bbcb8 ∧
      word t (addr 256) 24 = 2 ∧ word t (addr 256) 28 = 0x4bbcd8) ∨
    (label t 0x4bbcb8 ≠ 0 ∧ Seeking m s t refilledWrites 256 ∧
      word t (addr 256) 24 = 3 ∧ word t (addr 256) 28 = 0) := by
  have l : label y 0x4bbb70 = 0 := by
    have eq := b.leftLabel
    rw [label,word,b.result.keep _ (by decide)] at eq
    exact eq
  have e : label t 0x4bbcb8 = label y 0x4bbcb8 := by
    rw [label,word,b.result.keep _ (by decide)]; rfl
  rcases b.result.outcome with ⟨same,hit⟩ | ⟨diff,pc,step,cur⟩
  · exact .inl ⟨e.trans (same.symm.trans l),hit⟩
  · exact .inr ⟨fun h => diff (l.trans (h.symm.trans e)),
      ⟨pc,b.result.frame,b.result.mode,by unfold refilledWrites; decide,b.live⟩,step,cur⟩

#print axioms Appended.left_return
#print axioms LeftCompared.live
#print axioms Refilled.compare
#print axioms Compared256.outcome
end Alias29.U2752.HT3.Launch.Group
