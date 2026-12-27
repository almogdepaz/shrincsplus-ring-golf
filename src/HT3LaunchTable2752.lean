import HT3LaunchCompare2752
import HT3Matched2752

/-! The first pair targets the empty table in frame 256. The list
fields, parent pointer, modulus and HASH ports survive both draws. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor Fits)
open Frames (addr)
open TopSeek (word word_eq_getWord32)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s v w : MachineState}

theorem PairKept.trans (a : PairKept s v) (b : PairKept v w) : PairKept s w :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr),
   fun p lo hi => (b.mem p lo hi).trans (a.mem p lo hi)⟩

theorem FirstPair.ready (pair : FirstPair m s w) (r : Loaded m h seed ra sp s)
    (safe : PairKept s w) :
    TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.slot w).toNat + 32 ≤ 0x830000 := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨a,t,heap,mem⟩ := record.snapshot.init
  have keep (p : Word) (lo : 0x94008 ≤ p.toNat) (hi : p.toNat < 0x96018) :
      w.getMem p = t.getMem p := by
    refine (safe.mem p lo hi).trans ((par.keep p ?_ ?_).trans (mem p (by omega) (by omega)))
    · rintro rfl; exact absurd hi (by decide)
    · rintro rfl; exact absurd hi (by decide)
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (lo : 0x94008 ≤ (addr i + alignToDword (BitVec.ofNat 64 off)).toNat)
      (hi : (addr i + alignToDword (BitVec.ofNat 64 off)).toNat < 0x96018) :
      word w (addr i) off = (t.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ lo hi]
  have reg (x : Reg) (hx : x ∈ FirstEntry.persistent) : w.getReg x = u.getReg x :=
    (safe.regs x hx).trans (par.retained x hx)
  have port := record.snapshot.ports
  have input : TopHash.Ports w := ⟨(reg _ (by decide)).trans port.mode,
    (reg _ (by decide)).trans port.src,(reg _ (by decide)).trans port.bytes,
    (reg _ (by decide)).trans port.dst,(reg _ (by decide)).trans port.radix⟩
  have node : TopHash.Span (w.getReg .x4) 64 := by rw [pair.frame]; constructor <;> decide
  have ready : TopHash.PairReady w := by
    refine ⟨input,?_,node,?_,?_⟩
    · rw [pair.frame,reg .x6 (by decide),record.snapshot.root]; decide
    · rw [pair.left]; constructor <;> decide
    · rw [pair.right]; constructor <;> decide
  have data := heap.readback 256 (by decide) (by decide)
  have list : ((Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  have start : TopHash.start w = 0x48f450 := by
    rw [TopHash.start,pair.frame]
    exact (rd 256 0 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans list)
  have slot : TopHash.slot w = 0x48f450 := by
    rw [TopHash.slot,pair.frame]
    exact (rd 256 4 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans list)
  have parent : TopHash.parent w = addr 128 := by
    rw [TopHash.parent,pair.frame]
    exact (rd 256 20 (by decide) (by decide) (by decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  refine ⟨ready,⟨⟨node,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,by rw [slot]; decide⟩
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [pair.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [pair.frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent]
    exact (rd 128 12 (by decide) (by decide) (by decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)

theorem Loaded.first_table (r : Loaded m h seed ra sp s)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w ∧
      TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.slot w).toNat + 32 ≤ 0x830000 := by
  obtain ⟨v,k,path,le,pc,d,a⟩ := r.right_draw_full
  obtain ⟨w,test,out,b⟩ := d.pair_full pc start
  exact ⟨w,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps test))
    (by omega) (by omega) rfl,le,out,out.ready r (a.trans b)⟩

#print axioms FirstPair.ready
#print axioms Loaded.first_table
end Alias29.U2752.HT3.Launch
