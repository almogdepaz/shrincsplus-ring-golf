import HT3LaunchAppend2752
import HT3LaunchReloadTip2752
import HT3LaunchMatched2752

/-! A miss advances the first lazy tip to two entries. A match
keeps its earlier continuation to frame 520. Both use exactly one more HASH. -/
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

variable {m : Mode} {h : Hash} {s x z y u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure Refilled (m : Mode) (h : Hash) (s z y : MachineState) (k : Nat) : Prop where
  step : word y (addr 256) 24 = 2
  cursor : word y (addr 256) 28 = 0
  right : word y (addr 513) 0 = 0x4bbcb8
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  trace : ∃ u v, Steps m.image z 114 114 u ∧ Reload m s z u ∧
    TopHash.tipWords u = reloadWords s ∧ Runs m h u v 68 215 1 ∧
    Steps m.image v k k y ∧ k = scanSteps v 1 ∧
    Appended m h s u v y renewed 512 0x4bbb50 0x4bbb70 1

theorem Refilled.price (a : Refilled m h s z y k) : k = 9 ∨ k = 11 ∨ k = 12 := by
  obtain ⟨_,_,_,_,_,_,_,eq,out⟩ := a.trace
  rw [eq,out.offer.price]
  split_ifs <;> simp

theorem Prepared.refill (a : Prepared m h s x z) (r : Loaded m h seed ra sp s)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    ∃ y k, Runs m h z y (182+k) (329+k) 1 ∧ Refilled m h s z y k := by
  obtain ⟨u,steps,back⟩ := a.reload r miss
  obtain ⟨v,path,offered⟩ := (back.tip r).1.offer h
  obtain ⟨y,tail,out⟩ := offered.resume back.toSeeking
  have run := LeafAll.join (LeafAll.join (LeafAll.steps steps) path) (LeafAll.steps tail)
  have cur := out.preserved.keep (addr 256+24) (by decide) (by decide) (by decide)
  refine ⟨y,scanSteps v 1,run,?_,?_,?_,?_,u,v,steps,back,back.words r,path,tail,rfl,out⟩
  · change (extractWord32 (y.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [cur]; exact back.step
  · change (extractWord32 (y.getMem (addr 256+24)) 1).zeroExtend 64 = _
    rw [cur]; exact back.cursor
  · rw [← first_eq,first,out.preserved.keep _ (by decide) (by decide) (by decide)]
    exact back.right
  · intro q bank
    exact (out.preserved.marks q bank).trans
      (back.keep q (by rintro rfl; exact absurd bank.1 (by decide))
        (by rintro rfl; exact absurd bank.1 (by decide)))

structure Continued (m : Mode) (h : Hash) (s x z y : MachineState) (i : Nat) : Prop where
  source : Prepared m h s x z
  run : Runs m h z y i (i+147) 1
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ ∃ k, i = 182+k ∧ Refilled m h s z y k) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ i = 140 ∧ NextGroup m h s x z y)

theorem Continued.cost {i : Nat} (c : Continued m h s x z y i) :
    i = 140 ∨ i = 191 ∨ i = 193 ∨ i = 194 := by
  rcases c.outcome with ⟨_,k,eq,f⟩ | ⟨_,eq,_⟩
  · have charge := f.price
    omega
  · exact .inl eq

theorem Prepared.advance (a : Prepared m h s x z) (r : Loaded m h seed ra sp s) :
    ∃ y i, Continued m h s x z y i := by
  by_cases same : label x 0x3c5790 = label x 0x3c3030
  · obtain ⟨_,_,_,_,_,_,_,d⟩ := a.trace
    obtain ⟨y,path,next⟩ := d.next r same
    exact ⟨y,140,a,path,next.marks,.inr ⟨same,rfl,next⟩⟩
  obtain ⟨y,k,path,out⟩ := a.refill r same
  exact ⟨y,182+k,a,LeafAll.price_eq path rfl (by omega) rfl,out.marks,.inl ⟨same,k,rfl,out⟩⟩

#print axioms Refilled.price
#print axioms Prepared.refill
#print axioms Continued.cost
#print axioms Prepared.advance
end Alias29.U2752.HT3.Launch.Group
