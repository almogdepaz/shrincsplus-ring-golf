import HT3LaunchRefill1282752

/-! From the frame 64 decision through exactly two more HASH blocks.
The miss path reaches the second pair at 128, the hit path the first
new record in the next four-tip group. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i k : Nat}

theorem layout520 : tipAt upperWrites 520 0x4bc690 := by
  unfold tipAt emptyAt slotOK Fits untouched
  decide +kernel

structure AfterAppend (m : Mode) (h : Hash) (s x z t w : MachineState) (i k : Nat) : Prop where
  source : AfterRefill m h s x z t i
  run : Runs m h z w k (k+294) 2
  marks : ∀ q, Retained.Bank q → w.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ ∃ v u, k = i + (43 + scanSteps v 1) + 25 ∧
      Return256 m h s t v u ∧ Pair128 m s u w) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ k = 212 ∧
      NextGroup m h s x z t ∧ Runs m h t w 72 219 1 ∧
      Tip m h s t w upperWrites 520 0x4bc690 ∧
      Waiting w 32 0x321030 (label t 0x321030))

theorem AfterRefill.append (a : AfterRefill m h s x z t i) (r : Loaded m h seed ra sp s) :
    ∃ w k, AfterAppend m h s x z t w i k := by
  rcases a.outcome with ⟨miss,_,pair,y,_,_,_,b⟩ | ⟨hit,eq,next⟩
  · obtain ⟨v,u,ret⟩ := b.append pair a.source
    obtain ⟨w,above⟩ := ret.up r
    have run := LeafAll.join (LeafAll.join a.run ret.append.run) (LeafAll.steps above.steps)
    refine ⟨w,_,a,LeafAll.price_eq run rfl (by omega) rfl,?_,.inl ⟨miss,v,u,rfl,ret,above⟩⟩
    intro q bank
    exact (above.marks q bank).trans ((ret.marks q bank).trans (a.marks q bank))
  · obtain ⟨w,run,tip⟩ := run_tip next.toSeeking r layout520
    have keep := next.pending.move tip.preserved (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;> decide)
    subst i
    exact ⟨w,212,a,LeafAll.join a.run run,
      fun q bank => (tip.preserved.marks q bank).trans (a.marks q bank),
      .inr ⟨hit,rfl,next,run,tip,keep⟩⟩

theorem AfterAppend.cost (a : AfterAppend m h s x z t w i k) :
    k = 212 ∨ k = 293 ∨ k = 295 ∨ k = 296 ∨ k = 297 ∨ k = 298 ∨ k = 299 := by
  rcases a.outcome with ⟨miss,v,_,eq,b,_⟩ | ⟨_,eq,_⟩
  · obtain ⟨_,_,_,_,_,first,_,c⟩ := a.source.outcome.resolve_right (fun hit => miss hit.1)
    have one := c.source.price
    have two := b.append.cost
    omega
  · exact .inl eq

#print axioms layout520
#print axioms AfterRefill.append
#print axioms AfterAppend.cost
end Alias29.U2752.HT3.Launch.Group
