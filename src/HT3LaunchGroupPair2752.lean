import HT3LaunchGroupJoin2752

/-! One reusable iteration for two fresh tips, an empty STEP-zero
draw, and the successful STEP-one join into their parent. -/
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

variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp l r d : Word} {w : List Word} {j : Nat}

def rightWrites (w : List Word) (j : Nat) := across (addr (2*j) :: w) j

def pairWrites (j : Nat) :=
  (parentWrites j ++ [addr (2*j+1)]) ++ [addr j+24] ++ [addr (2*j)]

/-- All side conditions are facts about addresses and the list of
earlier frame stores. No selected label or machine run is an input. -/
def pairOK (w : List Word) (j : Nat) (l r d : Word) : Prop :=
  tipAt w (2*j) l ∧ canCross (addr (2*j) :: w) j ∧ tipAt (rightWrites w j) (2*j+1) r ∧
  survives [addr (2*j+1)] j l r ∧ emptyAt (addr (2*j+1) :: rightWrites w j) j d 1 ∧
  d.toNat ≤ l.toNat ∧ d.toNat ≤ r.toNat

structure PairRun (m : Mode) (h : Hash) (s u v : MachineState) (w : List Word)
    (j : Nat) (l r d : Word) : Prop extends Built m s u v w (pairWrites j) j d where
  zero : TopSeek.label v d = 0
  trace : ∃ a x b t, Runs m h u a 72 219 1 ∧ Tip m h s u a w (2*j) l ∧
    Steps m.image a 39 39 x ∧ Crossed m s a x (addr (2*j) :: w) j l ∧
    Runs m h x b 72 219 1 ∧ Tip m h s x b (rightWrites w j) (2*j+1) r ∧
    Runs m h b v 72 219 1 ∧ LazyJoin m h b t v (addr j) (addr (j/2)) d l r 1

theorem run_pair (a : Seeking m s u w (2*j)) (root : Loaded m h seed ra sp s)
    (ok : pairOK w j l r d) :
    ∃ v, Runs m h u v 255 696 3 ∧ PairRun m h s u v w j l r d := by
  obtain ⟨left,cross,right,keep,table,le,re⟩ := ok
  obtain ⟨z,head,first⟩ := run_tip a root left
  obtain ⟨x,steps,across⟩ := first.cross root first.record.zero cross
  obtain ⟨b,tail,last⟩ := run_tip across.next root right
  have pending := across.pending.move last.preserved keep
  obtain ⟨t,v,run,joined,out⟩ := last.join root pending last.record.zero table
  have cap := cross.2.2.1
  have full := ((out.prepend last.preserved re).prepend
      (across.preserves cap d) le_rfl).prepend first.preserved le
  exact ⟨v,LeafAll.join (LeafAll.join (LeafAll.join head (LeafAll.steps steps)) tail) run,
    full,joined.update.record.zero,z,x,b,t,head,first,steps,across,tail,last,run,joined⟩

#print axioms run_pair
end Alias29.U2752.HT3.Launch.Group
