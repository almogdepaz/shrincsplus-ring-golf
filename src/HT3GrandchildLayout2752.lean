import HT3PendingKeygen2752

/-! Start at full on frame 4. Read its layout, both child arrays
and the parent modulus from the actual installed frame table. -/
namespace Alias29.U2752.HT3.Grandchild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (Initial Slots Incoming)
open PendingRead (cur Address Ready)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {init before : MachineState} {n i j : Nat}

def extra : List Nat :=
  [0x9208c,0x920c8,0x92100,0x92110,0x92114,0x92134,0x92138,0x92140,0x92230,0x92270]

def Same (before s : MachineState) :=
  ∀ q ∈ extra, read s q = read before q

structure Header (s : MachineState) : Prop where
  modulus : read s 0x9208c = 256
  limit3 : read s 0x920c8 = 0x176618
  start : read s 0x92100 = 0x1bc870
  kids : read s 0x92110 = 0x92200
  parent : read s 0x92114 = 0x92080
  empty : read s 0x92134 = 0x1d3d70
  stop : read s 0x92138 = 0x1d54c0
  five : read s 0x92140 = 0x1d6c10
  left : read s 0x92230 = 0x22deb0
  right : read s 0x92270 = 0x237768

theorem header (heap : Frames.Heap 823 init before) (same : Same before s) : Header s := by
  have four := heap.readback 4 (by decide) (by decide)
  have original : Header before := ⟨
    congrArg BitVec.toNat (heap.readback 2 (by decide) (by decide)).modulus,
    congrArg BitVec.toNat (heap.readback 3 (by decide) (by decide)).limit,
    congrArg BitVec.toNat four.start,congrArg BitVec.toNat four.left,
    congrArg BitVec.toNat four.parent,congrArg BitVec.toNat four.used,
    congrArg BitVec.toNat four.stop,congrArg BitVec.toNat (heap.readback 5 (by decide) (by decide)).start,
    congrArg BitVec.toNat (heap.readback 8 (by decide) (by decide)).out,
    congrArg BitVec.toNat (heap.readback 9 (by decide) (by decide)).out⟩
  cases original
  constructor <;> rw [same _ (by decide)] <;> assumption

structure Sizes where
  k : Nat
  r : Nat
  old4 : Nat
  old5 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  two : k ≤ 7183
  three : r ≤ 7183
  four : old4 ≤ 1492
  five : old5 ≤ 1492
  rows5 : n5 ≤ 1492
  rows6 : n6 ≤ 1492
  rows7 : n7 ≤ 1492
  rows8 : n8 ≤ 543
  rows9 : n9 ≤ 543

variable {z : Sizes}

def Sizes.pack (z : Sizes) (j : Nat) (le : j ≤ 1492) : Before.Counts :=
  ⟨z.k,z.r,j,z.n5,z.n6,z.n7,z.two,z.three,le,z.rows5,z.rows6,z.rows7⟩

def Sizes.layout (z : Sizes) : Loop.Layout :=
  ⟨0x92100,0x1bc870,z.old4,0x1d3d70,1492,0x92200,0x22deb0,z.n8,0x237768,z.n9,
    by decide,by decide,by have := z.four; omega,by decide,
    by have := z.rows8; omega,by have := z.rows9; omega⟩

theorem Sizes.bounds (z : Sizes) : Loop.Bounds z.layout 0x92080 256 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x92100; decide,
    by change 0x92100%8=0 ∧ 0x1bc870%8=0; decide,
    by change 0x1bc870+32*(z.old4+1492) ≤ 0x1d3d70; have := z.four; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

/-- Pending data for frames 2 and 3, excluding the new frame-4 list. -/
structure Earlier (s : MachineState) (z : Sizes) : Prop where
  count2 : read s 0x92084 = 0xc0000+32*z.k
  count3 : read s 0x920c4 = 0x13e438+32*z.r
  complete5 : read s 0x9216c = 0x1d6c10+32*z.old5
  used5 : read s 0x92174 = 0x1ee110+4*z.n5
  used6 : read s 0x921b4 = 0x2084b0+4*z.n6
  used7 : read s 0x921f4 = 0x222850+4*z.n7
  rows5 : Slots s 0x1ee110 z.n5
  rows6 : Slots s 0x2084b0 z.n6
  rows7 : Slots s 0x222850 z.n7
  bound : PendingRead.step s ≤ 2984
  cursor : cur s = 0 ∨ (PendingRead.step s < 2984 ∧ Address (cur s))

structure Input (s : MachineState) (z : Sizes) : Prop extends Earlier s z where
  frame : s.getReg .x4 = 0x92100
  mode : s.getReg .x7 ≠ 0
  count : read s 0x92104 = 0x1bc870+32*z.old4
  used8 : read s 0x92234 = 0x22deb0+4*z.n8
  used9 : read s 0x92274 = 0x237768+4*z.n9
  rows8 : Slots s 0x22deb0 z.n8
  rows9 : Slots s 0x237768 z.n9

theorem Input.batch (h : Input s z) (p : Initial s ra) (f : Header s) :
    Loop.Input z.layout 0x92080 256 s :=
  ⟨z.bounds,h.frame,by rw [h.frame,p.control.root]; decide,h.mode,p.control.ports,
    Nat.succ_pos _,f.start,h.count,f.kids,f.parent,f.modulus,p.staticWords.out4,f.empty,f.stop,
    f.left,h.used8,f.right,h.used9,h.rows8,h.rows9⟩

/-- The only extra requirement for a read-only dispatch to full on
frame 3. The test uses the same widths and shift as batch_draw. -/
def total (s : MachineState) : Word :=
  ((w (read s 0x921ac) - w (read s 0x92180)) +
    (w (read s 0x921ec) - w (read s 0x921c0))) >>> (5 : Nat)

def Closed (s : MachineState) (z : Sizes) :=
  z.r = 7183 ∨ (read s 0x920dc = 0 ∧ (total s).toNat ≤ (w (read s 0x920d8)).toNat)

#print axioms header
#print axioms Input.batch
end Alias29.U2752.HT3.Grandchild
