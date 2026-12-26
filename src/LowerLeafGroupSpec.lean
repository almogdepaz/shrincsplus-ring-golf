import LowerLeafFirstMark
import LowerLeafExact

/-! The frame needed to connect consecutive lower signer groups. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

def bufferBase (l : Layer) := 0x800000 + 0x10000*layer l

structure GroupFrame (l : Layer) (s t : MachineState) (g : Nat) (tree : Word) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x6210 ≤ p.toNat) →
    (p.toNat < 0x80000 + 72*(12*g) ∨ 0x80000 + 72*(12*g + size l g) ≤ p.toNat) →
    (p.toNat < bufferBase l ∨ bufferBase l + 24*1134 ≤ p.toNat) → t.getMem p = s.getMem p
  buffer : ((s.getMem (chosen l)).toNat < 12*g ∨ 12*g + size l g ≤ (s.getMem (chosen l)).toNat) →
    ∀ p : Word, bufferBase l ≤ p.toNat → p.toNat < bufferBase l + 24*1134 → t.getMem p = s.getMem p
  next : g+1 < groups l → Ready l t (g+1) tree
  exit : g+1 = groups l → t.pc = s.getReg .x1 &&& ~~~1#64

def groupBlocks (l : Layer) (g : Nat) := calls l g + ((width l - 1)*chains l)*size l g
end Alias29.U2752.LowerLeaf
