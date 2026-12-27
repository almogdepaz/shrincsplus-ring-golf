import HT3LaunchGroupSide2752

/-! Compose a fresh record with earlier, disjoint stages. A completed
right subtree can be either a single tip or a previously joined pair. -/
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

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp d l r : Word} {w ws other : List Word} {j p : Nat}

theorem Built.prepend (a : Built m s u v (other ++ w) ws j d)
    (prior : Preserves t u other l) (le : d.toNat ≤ l.toNat) :
    Built m s t v w (ws ++ other) j d := by
  refine ⟨a.pc,a.mode,a.frame,a.parent,a.start,a.finish,a.bounds,a.slot,?_,?_,
    prior.trans a.preserved le le_rfl⟩
  · rw [List.append_assoc]; exact a.live
  · rw [List.append_assoc]; exact a.link

theorem Built.returning (b : Built m s u v w ws (2*j+1) r) (pending : Waiting v j l 0)
    (z : TopSeek.label v r = 0) (lo : 2 ≤ j) : ReturningRight m v (addr j) l r := by
  have bound := b.bounds.2
  have hi : j < 412 := by omega
  have child := frame_bounds (j := 2*j+1) (by omega) bound
  have other := frame_bounds (j := 2*j) (by omega) (by omega)
  have up := frame_bounds (j := j) (by omega) (by omega)
  have sib : addr (2*j+1) ^^^ 64 = addr (2*j) := (siblings ⟨j,hi⟩).2
  refine ⟨b.pc,b.mode,?_,pending.step,?_,?_,z.trans pending.label.symm,?_,?_,
    ⟨up.1.align,up.1.hi⟩,⟨pending.slot.2.2,(slot_span pending.slot).hi⟩,
    ⟨b.slot.2.2,(slot_span b.slot).hi⟩⟩
  · rw [b.parent,show (2*j+1)/2 = j by omega]
  · rw [b.frame,sib]; exact pending.start
  · rw [b.frame]; exact b.start
  · rw [b.frame]; exact ⟨child.1.align,child.1.hi⟩
  · rw [b.frame,sib]; exact ⟨other.1.align,other.1.hi⟩

def parentWrites (j : Nat) := [addr j,addr j + 24]

theorem Built.join (b : Built m s u v w ws (2*j+1) r) (root : Loaded m h seed ra sp s)
    (pending : Waiting v j l 0) (z : TopSeek.label v r = 0) (ok : emptyAt (ws ++ w) j d p) :
    ∃ t x, Runs m h v x 72 219 1 ∧
      LazyJoin m h v t x (addr j) (addr (j/2)) d l r p ∧ Built m s v x (ws ++ w) (parentWrites j) j d := by
  have inputs := table b.live root b.link ok
  have left := slot_span pending.slot
  have right := slot_span b.slot
  obtain ⟨t,x,path,out⟩ := (b.returning pending z ok.1).insert inputs
    ⟨left.lo,le_trans (by omega) left.hi,left.align⟩
    ⟨right.lo,le_trans (by omega) right.hi,right.align⟩ h
  obtain ⟨lo,hi,_,_,_,_,_,_,slot⟩ := ok
  have low := slot.1
  have high := slot.2.1
  have endFrame := (frame_bounds (j := j) (by omega) hi).2
  have n : (24 : Word).toNat = 24 := rfl
  have plus : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have ne (q : Word) (hq : 0xb2000 ≤ q.toNat) : q ≠ addr j ∧ q ≠ addr j + 24 := by
    constructor <;> intro e <;> rw [e] at hq <;> omega
  refine ⟨t,x,path,out,out.pc,out.mode,out.frame,out.parent,?_,out.update.finish,⟨lo,hi⟩,
    slot,b.live.join out low,?_,⟨?_,?_⟩⟩
  · have start := out.update.start
    rw [TopHash.start,out.frame] at start
    rw [← first_eq]; exact start
  · have sep := ne 0xb2000 (by decide)
    simp only [parentWrites,List.cons_append,List.nil_append,List.mem_cons,not_or]
    exact ⟨sep.1,sep.2,b.link⟩
  · intro q lq hq skip
    simp only [parentWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact out.keep q skip.1 skip.2 (.inr lq) (.inl hq)
  · intro q bank
    have lo := bank.1
    obtain ⟨a,c⟩ := ne q (by omega)
    exact out.keep q a c (.inr (by omega)) (.inr (by omega))

#print axioms Built.prepend
#print axioms Built.returning
#print axioms Built.join
end Alias29.U2752.HT3.Launch.Group
