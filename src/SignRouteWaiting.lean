import SignRouteRight

/-! The left child may have filled its first-pass allocation before
the switch to batch mode. Its two child outputs precede both of the
final list builders in execution order. -/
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

def grand (l : Layer) := LowerFrames.capacity l 4
def out4 (l : Layer) := 0xc0000 + 144*cap l + 64*grand l
def out5 (l : Layer) := out4 l + 72*grand l

structure Sizes (l : Layer) where
  four : Nat
  five : Nat
  bound4 : four ≤ grand l
  bound5 : five ≤ grand l


theorem grand_bounds (l : Layer) :
    out4 l%4 = 0 ∧ out5 l%4 = 0 ∧
    rightOut l+4*cap l ≤ out4 l ∧ out4 l ≤ out5 l ∧
    out5 l+4*grand l ≤ 2^24 ∧ 0xc0000+68*cap l ≤ out4 l := by
  cases l <;> decide

def Sizes.layout (d : Sizes l) : HT3.Loop.Layout where
  f := 0x92080
  a := 0xc0000
  r := cap l
  d := 0xc0000+64*cap l
  cap := cap l
  kids := 0x92100
  l := out4 l
  m := d.four
  q := out5 l
  n := d.five
  frame := by decide
  children := by decide
  slots := by cases l <;> decide
  array := by cases l <;> decide
  left := by
    obtain ⟨al,ah,bh,ch,dh,eh⟩ := grand_bounds l
    have := d.bound4
    exact ⟨al,by omega,by omega⟩
  right := by
    obtain ⟨ah,al,bh,ch,dh,eh⟩ := grand_bounds l
    have := d.bound5
    exact ⟨al,by omega,by omega⟩

structure LeftStatic (l : Layer) (s : MachineState) : Prop where
  kids : TopBatch.read s (0x92080+16) = 0x92100
  parent : TopBatch.read s (0x92080+20) = 0x92040
  empty : TopBatch.read s (0x92080+52) = 0xc0000+64*cap l
  first : TopBatch.read s (0x92100+48) = out4 l
  last : TopBatch.read s (0x92100+112) = out5 l

theorem left_static (init : LowerFrames.Ready l s t) : LeftStatic l t := by
  obtain ⟨_,_,heap⟩ := init.heap
  have two := heap.readback 2 (by decide) (by cases l <;> decide)
  have four := heap.readback 4 (by decide) (by cases l <;> decide)
  have five := heap.readback 5 (by decide) (by cases l <;> decide)
  constructor
  · cases l <;> exact congrArg BitVec.toNat two.left
  · cases l <;> exact congrArg BitVec.toNat two.parent
  · cases l <;> exact congrArg BitVec.toNat two.used
  · cases l <;> exact congrArg BitVec.toNat four.out
  · cases l <;> exact congrArg BitVec.toNat five.out

structure Waiting (d : Sizes l) (s : MachineState) : Prop extends LeftStatic l s where
  filled : TopBatch.read s (0x92080+4) = 0xc0000+32*cap l
  end4 : TopBatch.read s (0x92100+52) = out4 l+4*d.four
  end5 : TopBatch.read s (0x92100+116) = out5 l+4*d.five
  row4 : ∀ i < d.four, TopHash.Span (w (TopBatch.read s (out4 l+4*i))) 32
  row5 : ∀ j < d.five, TopHash.Span (w (TopBatch.read s (out5 l+4*j))) 32

variable {bds : Sizes l}

theorem Waiting.move (v : Waiting bds s)
    (keep : ∀ z, TopBatch.Valid z → (0x92080 ≤ z ∧ z < 0x920c0) ∨
      (0x92100 ≤ z ∧ z < 0x92180) ∨ rightOut l+4*cap l ≤ z →
      TopBatch.read t z = TopBatch.read s z) : Waiting bds t := by
  have stay (z : Nat) (ok : TopBatch.Valid z)
      (range : (0x92080 ≤ z ∧ z < 0x920c0) ∨ (0x92100 ≤ z ∧ z < 0x92180)) :=
    keep z ok (range.imp_right Or.inl)
  refine ⟨⟨(stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.kids,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.parent,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.empty,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.first,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.last⟩,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.filled,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.end4,
    (stay _ (by unfold TopBatch.Valid; decide) (by decide)).trans v.end5,?_,?_⟩
  · intro z lt
    have facts := grand_bounds l
    have := bds.bound4
    rw [keep _ ⟨by omega,by omega⟩ (by omega)]
    exact v.row4 z lt
  · intro z lt
    have facts := grand_bounds l
    have := bds.bound5
    rw [keep _ ⟨by omega,by omega⟩ (by omega)]
    exact v.row5 z lt

theorem Waiting.after (v : Waiting bds s) (q : AtRight l g m s)
    (out : Last h l g m s t vs n c) : Waiting bds t := by
  obtain ⟨_,d,limit,lo,_⟩ := q.fixed.last q.input q.node
  have := q.node
  apply v.move
  intro z valid range
  exact out.unchanged z valid (by unfold rightOut rightBase at range; omega)
    (by unfold rightOut rightBase at range; omega) (by unfold rightOut rightBase at range; omega)
    (by unfold rightOut rightBase at range; omega) (by omega)

#print axioms left_static
#print axioms Waiting.after
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
