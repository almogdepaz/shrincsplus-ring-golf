import HT3LaunchGroupPair2752

/-! A four-tip subtree. Both child pairs use the same iteration.
Only the final label can depend on the HASH replies. -/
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
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {j p : Nat}

structure Addresses where
  first : Word
  second : Word
  third : Word
  fourth : Word
  left : Word
  right : Word
  parent : Word

def middle (w : List Word) (j : Nat) := across (pairWrites (2*j) ++ w) j

def groupWrites (j : Nat) :=
  (parentWrites j ++ pairWrites (2*j+1)) ++ [addr j+24] ++ pairWrites (2*j)

def groupOK (w : List Word) (j : Nat) (d : Addresses) (p : Nat) : Prop :=
  pairOK w (2*j) d.first d.second d.left ∧ canCross (pairWrites (2*j) ++ w) j ∧
  openRow (middle w j) (2*j+1) ∧ untouched (middle w j) (addr (2*j+1) + 24) ∧
  pairOK (middle w j) (2*j+1) d.third d.fourth d.right ∧
  survives (pairWrites (2*j+1)) j d.left d.right ∧
  emptyAt (pairWrites (2*j+1) ++ middle w j) j d.parent p ∧
  d.parent.toNat ≤ d.left.toNat ∧ d.parent.toNat ≤ d.right.toNat

structure FourRun (m : Mode) (h : Hash) (s u v : MachineState) (w : List Word)
    (j : Nat) (d : Addresses) (p : Nat) : Prop
    extends Built m s u v w (groupWrites j) j d.parent where
  trace : ∃ a x y b t, Runs m h u a 255 696 3 ∧
    PairRun m h s u a w (2*j) d.first d.second d.left ∧
    Steps m.image a 39 39 x ∧ Crossed m s a x (pairWrites (2*j) ++ w) j d.left ∧
    Steps m.image x 18 18 y ∧ Kept x y ∧ Seeking m s y (middle w j) (2*(2*j+1)) ∧
    Runs m h y b 255 696 3 ∧ PairRun m h s y b (middle w j) (2*j+1) d.third d.fourth d.right ∧
    Runs m h b v 72 219 1 ∧ LazyJoin m h b t v (addr j) (addr (j/2)) d.parent d.left d.right p

theorem run_four {d : Addresses} (a : Seeking m s u w (2*(2*j))) (root : Loaded m h seed ra sp s)
    (ok : groupOK w j d p) : ∃ v, Runs m h u v 639 1668 7 ∧ FourRun m h s u v w j d p := by
  obtain ⟨left,cross,row,cur,right,keep,table,le,re⟩ := ok
  obtain ⟨z,head,first⟩ := run_pair a root left
  obtain ⟨x,steps,both⟩ := first.cross root first.zero cross
  obtain ⟨y,down,next,kept⟩ := both.next.left root row cur
  obtain ⟨b,tail,last⟩ := run_pair next root right
  have pending := (both.pending.descend kept).move last.preserved keep
  obtain ⟨t,v,run,joined,out⟩ := last.join root pending last.zero table
  have bridge : Preserves z y [addr j+24] d.parent := by
    have q := both.preserves cross.2.2.1 d.parent
    exact ⟨fun i lo hi ne => (congrFun kept.mem i).trans (q.keep i lo hi ne),
      fun i hi => (congrFun kept.mem i).trans (q.marks i hi)⟩
  have full := ((out.prepend last.preserved re).prepend bridge le_rfl).prepend first.preserved le
  have front := LeafAll.join head (LeafAll.steps (steps.trans down))
  exact ⟨v,LeafAll.join (LeafAll.join front tail) run,full,
    z,x,y,b,t,head,first,steps,both,down,kept,next,tail,last,run,joined⟩

#print axioms run_four
end Alias29.U2752.HT3.Launch.Group
