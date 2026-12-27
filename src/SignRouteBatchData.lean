import SignRouteBatchAct
import OwnerLoopSites2752
import TopCombine2752
import OwnerBatch2752

/-! Lower root combination. The two pointer lists and all of the
child links live outside the offer and callback scratch. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (read Kept Valid Row Outer leftMore rightMore pointed)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

variable {l : Layer} {s t u : MachineState} {p : Place} {h : Hash} {x y : Word}

variable {d : MachineState} {a b : Word}

def base (l : Layer) := loc (seekPC l) (matchedIndex (seekPC l))
def atPC (l : Layer) := TopCombine.addrAt true (base l)

theorem flow (l : Layer) : TopCombine.Flow image (base l) true :=
  OwnerLoop.flow (.lower (LowerFrames.site l))

def left (d : MachineState) := read d (0x92080 + 48)
def leftEnd (d : MachineState) := read d (0x92080 + 52)
def right (d : MachineState) := read d (0x92080 + 112)
def rightEnd (d : MachineState) := read d (0x92080 + 116)

structure Range (a b : Word) : Prop where
  low : 0xc0000 ≤ a.toNat
  order : a.toNat ≤ b.toNat
  high : b.toNat ≤ 2^24
  start : a.toNat % 4 = 0
  endAt : b.toNat % 4 = 0

structure Pos (a b x : Word) : Prop where
  low : a.toNat ≤ x.toNat
  high : x.toNat ≤ b.toNat
  align : x.toNat % 4 = 0

def LiveAt (a b x : Word) := Pos a b x ∧ x.toNat < b.toNat

theorem Range.first (r : Range a b) : Pos a b a := ⟨le_rfl,r.order,r.start⟩

theorem LiveAt.span (p : LiveAt a b x) (r : Range a b) : TopCombine.span x 4 := by
  obtain ⟨⟨_,_,al⟩,lt⟩ := p
  obtain ⟨_,_,hi,_,last⟩ := r
  exact ⟨al,by unfold MEMORY_BYTES; omega⟩

theorem LiveAt.plus (p : LiveAt a b x) (r : Range a b) :
    (x+4).toNat = x.toNat + 4 ∧ Pos a b (x+4) := by
  have bound := (p.span r).2
  unfold MEMORY_BYTES at bound
  have eq : (x+4).toNat = x.toNat+4 := by
    rw [BitVec.toNat_add,show (4:Word).toNat = 4 from rfl,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨⟨lo,_,al⟩,lt⟩ := p
  have := r.endAt
  exact ⟨eq,by constructor <;> omega⟩

/-- For a selectable tuple of records the child links supply the
entire requested path. This is independent of register allocation. -/
def Links (p : Place) (l : Layer) (d : MachineState) (a b : Word) :=
  ∃ pairs : Lower.Pairs, a = (pairs (depth p l)).1 ∧ b = (pairs (depth p l)).2 ∧
    Lower.Trail (lower l) (row p l) pairs d ∧
    ∀ i, i < depth p l → 0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1) pairs).toNat

structure Grid (p : Place) (l : Layer) (d : MachineState) : Prop where
  child : read d (0x92040 + 16) = 0x92080
  rows : Range (left d) (leftEnd d)
  cols : Range (right d) (rightEnd d)
  leftSlot : ∀ x, LiveAt (left d) (leftEnd d) x → Entry (read d x)
  rightSlot : ∀ y, LiveAt (right d) (rightEnd d) y → Entry (read d y)
  paths : ∀ x y, LiveAt (left d) (leftEnd d) x → LiveAt (right d) (rightEnd d) y →
    Links p l d (read d x) (read d y)

/-- Compare only memory used by frames and the two lists. -/
def Heap (d s : MachineState) := ∀ x : Word,
  (0x80000 ≤ x.toNat ∧ x.toNat < 0xb2010) ∨ 0xb2070 ≤ x.toNat → s.getMem x = d.getMem x

theorem Heap.read_eq (heap : Heap d s)
    (hx : (0x92000 ≤ x.toNat ∧ x.toNat < 0xb2000) ∨ 0xc0000 ≤ x.toNat) :
    read s x = read d x := by
  unfold TopCombine.read MachineState.getWord32
  rw [heap (alignToDword x) (by rw [alignToDword_toNat]; omega)]

theorem Heap.trail (heap : Heap d s) (h : Links p l d a b)
    (x17 : s.getReg .x17 = a) (x18 : s.getReg .x18 = b) :
    ∃ pairs, Trail p l pairs s := by
  obtain ⟨pairs,first,last,ok,lists⟩ := h
  refine ⟨pairs,x17.trans first,x18.trans last,⟨ok.child,ok.other,?_⟩,lists⟩
  intro i hi
  let q := Lower.chosen (lower l) (row p l) (i+1) pairs
  have low : 0xc0000 ≤ q.toNat := lists i hi
  have bound : q.toNat + 24 ≤ 2^24 := (ok.child (i+1) hi).2.1
  change Lower.children s q = _
  rw [Lower.children,heap (q+16) (.inr (by
    rw [BitVec.toNat_add,show (16:Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega))]
  exact ok.next i hi

structure State (d s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0xb2000
  node : s.getReg .x4 = 0x92040
  root : s.getReg .x6 = 0x92040
  heap : Heap d s

structure Started (l : Layer) (d s : MachineState) : Prop extends State d s where
  pc : s.pc = atPC l 318

structure Column (d s : MachineState) : Prop extends State d s where
  mode : s.getReg .x7 = 2
  kids : s.getReg .x28 = 0x92080
  limit : s.getReg .x30 = leftEnd d

structure Left (l : Layer) (d s : MachineState) : Prop extends Column d s where
  pc : s.pc = atPC l 322
  rowPos : Pos (left d) (leftEnd d) (s.getReg .x29)

structure Inner (l : Layer) (d s : MachineState) : Prop extends Column d s where
  pc : s.pc = atPC l 324
  rowPos : LiveAt (left d) (leftEnd d) (s.getReg .x29)
  colPos : Pos (right d) (rightEnd d) (s.getReg .x31)

theorem State.keep (r : State d s) (w : Kept s t) : State d t :=
  ⟨(w.regs _ (by decide)).trans r.ctrl,(w.regs _ (by decide)).trans r.node,
    (w.regs _ (by decide)).trans r.root,fun x hx => (congrFun w.mem x).trans (r.heap x hx)⟩

theorem Column.keep (r : Column d s) (w : Outer s t) : Column d t :=
  ⟨r.toState.keep w.toKept,w.mode.trans r.mode,w.kids.trans r.kids,w.limit.trans r.limit⟩

theorem keep_transfer (w : Kept s t) : Transfer s t :=
  ⟨w.regs _ (by decide),congrFun w.mem _,congrFun w.mem _,fun x _ => congrFun w.mem x⟩

#print axioms Heap.trail
#print axioms flow
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
