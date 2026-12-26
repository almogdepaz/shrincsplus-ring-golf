import SignMenuPayload2752
import SignHistoryToHT2
import SignPathReturn
import SignPathTables

/-! Data needed at the lower tree calls. The decoded fields remain
relative to the state at 0x1b48. Retry and caller-selected retained
words remain relative to the state at the original live scan. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.Owner (Height)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 950000

def row (p : Place) : Layer → Nat
  | .ht2 => p.2.2.1.val
  | .ht1 => p.2.1.val
  | .ht0 => p.1.val

def height (p : Place) : Height :=
  if p.2.1.val < 960 then (if p.2.2.2.val < 312 then .four else .five)
  else (if p.2.2.2.val < 312 then .five else .six)

def shift : Layer → Nat
  | .ht2 => 28
  | .ht1 => 19
  | .ht0 => 9

def depth (p : Place) (l : Layer) := Lower.depth (lower l) (row p l)

def cursor (p : Place) : Layer → Nat
  | .ht2 => HT3.top p.2.2.2.val - 1
  | .ht1 => HT3.top p.2.2.2.val - 1 + depth p .ht2
  | .ht0 => HT3.top p.2.2.2.val - 1 + depth p .ht2 + depth p .ht1

def Fields (x : Word) :=
  (4320 ≤ x.toNat ∧ x.toNat ≤ 4376) ∨ (5120 ≤ x.toNat ∧ x.toNat < 5168) ∨ x = 0x1900

def Counter (x : Word) := x ∈ [0x18d0,0x18d8,0x1910,0x1918,0x1920]

def Keep (A : Word → Prop) (x : Word) :=
  RetryWord x ∨ Bitmap.Region x ∨ A x ∨ Counter x ∨ Fields x

def Frame (A : Word → Prop) (s t : MachineState) :=
  ∀ x, Keep A x → t.getMem x = s.getMem x

structure Saved (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (s : MachineState) : Prop extends Pending old p n b s where
  extra : ∀ x, A x → s.getMem x = old.getMem x
  fields : ∀ x, Fields x → s.getMem x = decoded.getMem x
  coords : Stores.Decoded decoded p
  height : s.getMem 4376 = (Route.height p).value
  parameters : Stores.Menu.Parameters s
  table : PathData.Table s

structure Request (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (l : Layer) (s : MachineState) : Prop extends Saved A old decoded p n b s where
  pc : s.pc = treePC l
  link : s.getReg .x1 = resultPC l
  treeIndex : s.getReg .x11 = s.getMem 4320 >>> shift l
  pad : s.getMem 0x18f8 = 0
  cursor : s.getMem 0x1908 = HT3.dst (Route.cursor p l)

structure Picked (p : Place) (l : Layer) (pairs : Lower.Pairs) (s : MachineState) : Prop where
  left : s.getReg .x17 = (pairs (depth p l)).1
  right : s.getReg .x18 = (pairs (depth p l)).2
  trail : Lower.Trail (lower l) (row p l) pairs s
  digits : ∀ i, i < count l → (Reveal.digit s i).toNat < width l i

structure Report (A : Word → Prop) (p : Place) (l : Layer) (s t : MachineState) : Prop where
  back : t.pc = resultPC l
  tag : t.getReg .x10 = 1 ∨ t.getReg .x10 = 0 ∨ t.getReg .x10 = 4
  base : t.getReg .x2 = 0x18d0
  frame : Frame A s t
  selected : t.getReg .x10 = 1 →
    t.getMem 0x1908 = s.getMem 0x1908 ∧ ∃ pairs, Picked p l pairs t

end Alias29.U2752.Signer.Scan.Attached.Route
