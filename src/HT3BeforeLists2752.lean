import HT3BeforeStatic2752

/-! Place the two last internal batches at their installed addresses.
The dynamic inputs are counts, cursors and the readable grandchild
slots at the start of frame 3's full handler. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}

structure Counts where
  k : Nat
  r : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  left : k ≤ 7183
  right : r ≤ 7183
  four : a ≤ 1492
  five : b ≤ 1492
  six : c ≤ 1492
  seven : d ≤ 1492

variable {z : Counts}

def Counts.two (z : Counts) : Loop.Layout :=
  ⟨0x92080,0xc0000,z.k,0x1303c0,7183,0x92100,0x1d3d70,z.a,0x1ee110,z.b,
    by decide,by decide,by have := z.left; omega,by decide,
    by have := z.four; omega,by have := z.five; omega⟩

def Counts.three (z : Counts) : Loop.Layout :=
  ⟨0x920c0,0x13e438,z.r,0x1ae7f8,7183,0x92180,0x2084b0,z.c,0x222850,z.d,
    by decide,by decide,by have := z.right; omega,by decide,
    by have := z.six; omega,by have := z.seven; omega⟩

theorem Counts.leftSpace (z : Counts) : Loop.Bounds z.two 0x92040 524288 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x92080; decide,
    by change 0x92080%8=0 ∧ 0xc0000%8=0; decide,
    by change 0xc0000+32*(z.k+7183) ≤ 0x1303c0; have := z.left; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

theorem Counts.rightSpace (z : Counts) : Loop.Bounds z.three 0x92040 524288 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x920c0; decide,
    by change 0x920c0%8=0 ∧ 0x13e438%8=0; decide,
    by change 0x13e438+32*(z.r+7183) ≤ 0x1ae7f8; have := z.right; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

def Slots (s : MachineState) (d n : Nat) :=
  ∀ i < n, TopHash.Span (w (read s (d+4*i))) 32

structure Pending (s : MachineState) (z : Counts) : Prop where
  count : read s 0x92084 = 0xc0000+32*z.k
  used4 : read s 0x92134 = 0x1d3d70+4*z.a
  used5 : read s 0x92174 = 0x1ee110+4*z.b
  rows4 : Slots s 0x1d3d70 z.a
  rows5 : Slots s 0x1ee110 z.b

structure Incoming (s : MachineState) (z : Counts) : Prop extends Pending s z where
  frame : s.getReg .x4 = 0x920c0
  mode : s.getReg .x7 ≠ 0
  count3 : read s 0x920c4 = 0x13e438+32*z.r
  used6 : read s 0x921b4 = 0x2084b0+4*z.c
  used7 : read s 0x921f4 = 0x222850+4*z.d
  rows6 : Slots s 0x2084b0 z.c
  rows7 : Slots s 0x222850 z.d

theorem Initial.right (h : Initial s ra) (a : Incoming s z) :
    Loop.Input z.three 0x92040 524288 s := by
  have f := h.staticWords
  exact ⟨z.rightSpace,a.frame,by rw [a.frame,h.control.root]; decide,a.mode,h.control.ports,
    Nat.succ_pos _,f.start3,a.count3,f.kids3,f.parent3,f.modulus,f.out3,h.empty3,f.stop3,
    f.out6,a.used6,f.out7,a.used7,a.rows6,a.rows7⟩

theorem Headers.left (f : Headers s) (h : Control s ra) (a : Pending s z)
    (frame : s.getReg .x4 = 0x92080) (mode : s.getReg .x7 ≠ 0) :
    Loop.Input z.two 0x92040 524288 s :=
  ⟨z.leftSpace,frame,by rw [frame,h.root]; decide,mode,h.ports,
    Nat.succ_pos _,f.start2,a.count,f.kids2,f.parent2,f.modulus,f.out2,f.empty2,f.stop2,
    f.out4,a.used4,f.out5,a.used5,a.rows4,a.rows5⟩

#print axioms Initial.right
#print axioms Headers.left
end Alias29.U2752.HT3.Before
