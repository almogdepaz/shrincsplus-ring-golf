import HT3GrandchildKeygen2752

/-! At full on frame 5, the two input lists belong to frames
10 and 11. Read their bases and the batch bounds from the original
heap. Only the current counts and list contents are dynamic. -/
namespace Alias29.U2752.HT3.FrameFive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read)
open Before (Slots)
open Grandchild (Installed)
open PendingRead (cur Address)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {s : MachineState} {ra : Word}
variable {init before : MachineState}

/-- These fields complement the layout already needed from frame 4. -/
def extra : List Nat :=
  [0x92108,0x92150,0x92154,0x92174,0x92178,0x922b0,0x922f0]

def Same (before s : MachineState) :=
  ∀ q ∈ extra, read s q = read before q

structure Header (s : MachineState) : Prop where
  limit4 : read s 0x92108 = 0x1c82f0
  kids : read s 0x92150 = 0x92280
  parent : read s 0x92154 = 0x92080
  empty : read s 0x92174 = 0x1ee110
  stop : read s 0x92178 = 0x1ef860
  left : read s 0x922b0 = 0x241020
  right : read s 0x922f0 = 0x24a8d8

theorem header (heap : Frames.Heap 823 init before) (same : Same before s) : Header s := by
  have five := heap.readback 5 (by decide) (by decide)
  have h : Header before := ⟨congrArg BitVec.toNat (heap.readback 4 (by decide) (by decide)).limit,
    congrArg BitVec.toNat five.left,congrArg BitVec.toNat five.parent,
    congrArg BitVec.toNat five.used,congrArg BitVec.toNat five.stop,
    congrArg BitVec.toNat (heap.readback 10 (by decide) (by decide)).out,
    congrArg BitVec.toNat (heap.readback 11 (by decide) (by decide)).out⟩
  cases h
  constructor <;> rw [same _ (by decide)] <;> assumption

structure Sizes where
  k : Nat
  r : Nat
  old4 : Nat
  old5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat
  n11 : Nat
  two : k ≤ 7183
  three : r ≤ 7183
  four : old4 ≤ 1492
  five : old5 ≤ 1492
  rows6 : n6 ≤ 1492
  rows7 : n7 ≤ 1492
  rows8 : n8 ≤ 543
  rows9 : n9 ≤ 543
  rows10 : n10 ≤ 543
  rows11 : n11 ≤ 543

variable {z : Sizes}

/-- n5 is determined only when the filter runs. -/
def Sizes.next (z : Sizes) (n5 : Nat) (le : n5 ≤ 1492) : Grandchild.Sizes :=
  ⟨z.k,z.r,z.old4,z.old5,n5,z.n6,z.n7,z.n8,z.n9,z.two,z.three,z.four,z.five,
    le,z.rows6,z.rows7,z.rows8,z.rows9⟩

def Sizes.layout (z : Sizes) : Loop.Layout :=
  ⟨0x92140,0x1d6c10,z.old5,0x1ee110,1492,0x92280,0x241020,z.n10,0x24a8d8,z.n11,
    by decide,by decide,by have := z.five; omega,by decide,
    by have := z.rows10; omega,by have := z.rows11; omega⟩

theorem Sizes.bounds (z : Sizes) : Loop.Bounds z.layout 0x92080 256 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x92140; decide,
    by change 0x92140%8=0 ∧ 0x1d6c10%8=0; decide,
    by change 0x1d6c10+32*(z.old5+1492) ≤ 0x1ee110; have := z.five; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

structure Input (s : MachineState) (z : Sizes) : Prop where
  frame : s.getReg .x4 = 0x92140
  mode : s.getReg .x7 ≠ 0
  count2 : read s 0x92084 = 0xc0000+32*z.k
  count3 : read s 0x920c4 = 0x13e438+32*z.r
  count4 : read s 0x92104 = 0x1bc870+32*z.old4
  count5 : read s 0x92144 = 0x1d6c10+32*z.old5
  used6 : read s 0x921b4 = 0x2084b0+4*z.n6
  used7 : read s 0x921f4 = 0x222850+4*z.n7
  used8 : read s 0x92234 = 0x22deb0+4*z.n8
  used9 : read s 0x92274 = 0x237768+4*z.n9
  used10 : read s 0x922b4 = 0x241020+4*z.n10
  used11 : read s 0x922f4 = 0x24a8d8+4*z.n11
  rows6 : Slots s 0x2084b0 z.n6
  rows7 : Slots s 0x222850 z.n7
  rows8 : Slots s 0x22deb0 z.n8
  rows9 : Slots s 0x237768 z.n9
  rows10 : Slots s 0x241020 z.n10
  rows11 : Slots s 0x24a8d8 z.n11
  bound : PendingRead.step s ≤ 2984
  cursor : cur s = 0 ∨ (PendingRead.step s < 2984 ∧ Address (cur s))

theorem Input.batch (a : Input s z) (p : Installed s ra) (h : Header s) :
    Loop.Input z.layout 0x92080 256 s := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have g := Grandchild.header heap same
  exact ⟨z.bounds,a.frame,by rw [a.frame,p.initial.control.root]; decide,
    a.mode,p.initial.control.ports,Nat.succ_pos _,g.five,a.count5,h.kids,h.parent,
    g.modulus,p.initial.staticWords.out5,h.empty,h.stop,h.left,a.used10,h.right,
    a.used11,a.rows10,a.rows11⟩

abbrev Batch (im : Image) (b : Word) (z : Sizes) (s t : MachineState)
    (ys : Items) (c : ExecCost) := Loop.Batch im b z.layout 0x92080 256 s t ys c

#print axioms header
#print axioms Input.batch
end Alias29.U2752.HT3.FrameFive
