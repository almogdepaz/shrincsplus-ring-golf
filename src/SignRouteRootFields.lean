import SignRouteBatchBridge

/-! The two root children use the same row. Read their fixed fields
from the initialized heap. Only eight 32-bit words must persist for
the allocation bounds of both list builders. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : MachineState} {h : Hash} {x : Word} {n : Nat}
open Uniform2752.Digest (Place)
open TopBatch (survivors Items word_read)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)

variable {g : HT3.Loop.Layout} {p : Place} {l : Layer} {a b i j k m r c : Nat}
variable {xs ys : List Nat} {vs : Items}

def cap (l : Layer) := LowerFrames.capacity l 2

def rightBase (l : Layer) := 0xc0000 + 72*cap l
def rightOut (l : Layer) := rightBase l + 64*cap l

theorem profile (l : Layer) : 0 < cap l ∧ rightOut l + 4*cap l ≤ 0xff6000 := by
  cases l <;> decide

structure Roots (l : Layer) (s : MachineState) : Prop where
  kids : TopBatch.read s (0x92040+16) = 0x92080
  leftStart : TopBatch.read s 0x92080 = 0xc0000
  leftLimit : TopBatch.read s (0x92080+8) = 0xc0000+32*cap l
  leftOut : TopBatch.read s (0x92080+48) = 0xc0000+64*cap l
  leftStop : TopBatch.read s (0x92080+56) = 0xc0000+68*cap l
  rightStart : TopBatch.read s 0x920c0 = rightBase l
  start : TopBatch.read s (0x920c0+48) = rightOut l
  rightStop : TopBatch.read s (0x920c0+56) = rightOut l+4*cap l

theorem roots (init : LowerFrames.Ready l s t) : Roots l t := by
  obtain ⟨_,_,heap⟩ := init.heap
  have root := heap.readback 1 le_rfl (by cases l <;> decide)
  have first := heap.readback 2 (by decide) (by cases l <;> decide)
  have last := heap.readback 3 (by decide) (by cases l <;> decide)
  constructor
  · cases l <;> exact congrArg BitVec.toNat root.left
  · cases l <;> exact congrArg BitVec.toNat first.start
  · cases l <;> exact congrArg BitVec.toNat first.limit
  · cases l <;> exact congrArg BitVec.toNat first.out
  · cases l <;> exact congrArg BitVec.toNat first.stop
  · cases l <;> exact congrArg BitVec.toNat last.start
  · cases l <;> exact congrArg BitVec.toNat last.out
  · cases l <;> exact congrArg BitVec.toNat last.stop

def Static (z : Nat) := z ∈ [0x92040+16,0x92080,0x92080+8,0x92080+48,0x92080+56,
  0x920c0,0x920c0+48,0x920c0+56]

theorem Roots.move (q : Roots l s)
    (same : ∀ z, Static z → TopBatch.read t z = TopBatch.read s z) : Roots l t :=
  ⟨(same _ (by unfold Static; decide)).trans q.kids,
    (same _ (by unfold Static; decide)).trans q.leftStart,
    (same _ (by unfold Static; decide)).trans q.leftLimit,
    (same _ (by unfold Static; decide)).trans q.leftOut,
    (same _ (by unfold Static; decide)).trans q.leftStop,
    (same _ (by unfold Static; decide)).trans q.rightStart,
    (same _ (by unfold Static; decide)).trans q.start,
    (same _ (by unfold Static; decide)).trans q.rightStop⟩

theorem Roots.first (q : Roots l s) (input : HT3.Loop.Input g 0x92040 m s)
    (node : g.f = 0x92080) :
    g.a = 0xc0000 ∧ g.d = 0xc0000+64*cap l ∧ g.cap = cap l ∧
      g.d+4*g.cap ≤ rightBase l ∧ g.d+4*g.cap ≤ 0xff6000 := by
  have a := input.start
  have b := input.out
  have c := input.stop
  rw [node] at a b c
  rw [q.leftStart] at a
  rw [q.leftOut] at b
  rw [q.leftStop] at c
  have := (profile l).2
  unfold rightOut rightBase at this
  unfold rightBase
  omega

theorem Roots.last (q : Roots l s) (input : HT3.Loop.Input g 0x92040 m s)
    (node : g.f = 0x920c0) :
    g.a = rightBase l ∧ g.d = rightOut l ∧ g.cap = cap l ∧
      0xc0000 ≤ g.a ∧ g.d+4*g.cap ≤ 0xff6000 := by
  have a := input.start
  have b := input.out
  have c := input.stop
  rw [node] at a b c
  rw [q.rightStart] at a
  rw [q.start] at b
  rw [q.rightStop] at c
  have := (profile l).2
  unfold rightBase at a ⊢
  omega

#print axioms roots
#print axioms Roots.first
#print axioms Roots.last
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
