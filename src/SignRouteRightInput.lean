import SignRouteSiblings

/-! Concrete starting conditions for the right child. The address,
capacity and modulus fields come from the actual installed frames.
The input specifies how many slots are already occupied. -/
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

def out6 (l : Layer) := out5 l + 72*grand l
def out7 (l : Layer) := out6 l + 72*grand l
def radix (l : Layer) := LowerFrames.modulus l 1

structure Installed (l : Layer) (s : MachineState) : Prop extends Roots l s where
  modulus : TopBatch.read s (0x92040+12) = radix l
  children : TopBatch.read s (0x920c0+16) = 0x92180
  parent : TopBatch.read s (0x920c0+20) = 0x92040
  empty : TopBatch.read s (0x920c0+52) = rightOut l
  sixth : TopBatch.read s (0x92180+48) = out6 l
  seventh : TopBatch.read s (0x92180+112) = out7 l

theorem installed (init : LowerFrames.Ready l s t) : Installed l t := by
  obtain ⟨_,_,heap⟩ := init.heap
  have one := heap.readback 1 le_rfl (by cases l <;> decide)
  have three := heap.readback 3 (by decide) (by cases l <;> decide)
  have six := heap.readback 6 (by decide) (by cases l <;> decide)
  have seven := heap.readback 7 (by decide) (by cases l <;> decide)
  refine ⟨roots init,?_,?_,?_,?_,?_,?_⟩
  · cases l <;> exact congrArg BitVec.toNat one.modulus
  · cases l <;> exact congrArg BitVec.toNat three.left
  · cases l <;> exact congrArg BitVec.toNat three.parent
  · cases l <;> exact congrArg BitVec.toNat three.used
  · cases l <;> exact congrArg BitVec.toNat six.out
  · cases l <;> exact congrArg BitVec.toNat seven.out

def Headers (z : Nat) := Static z ∨ z ∈
  [0x92040+12,0x920c0+16,0x920c0+20,0x920c0+52,0x92180+48,0x92180+112]

theorem Installed.move (q : Installed l s)
    (keep : ∀ z, Headers z → TopBatch.read t z = TopBatch.read s z) : Installed l t :=
  ⟨q.toRoots.move (fun z ok => keep z (.inl ok)),
    (keep _ (.inr (by decide))).trans q.modulus,
    (keep _ (.inr (by decide))).trans q.children,
    (keep _ (.inr (by decide))).trans q.parent,
    (keep _ (.inr (by decide))).trans q.empty,
    (keep _ (.inr (by decide))).trans q.sixth,
    (keep _ (.inr (by decide))).trans q.seventh⟩

structure RightSizes (l : Layer) where
  stored : Nat
  six : Nat
  seven : Nat
  limit : stored ≤ cap l
  bound6 : six ≤ grand l
  bound7 : seven ≤ grand l

theorem right_bounds (l : Layer) :
    rightBase l%8 = 0 ∧ 0x92200 ≤ rightBase l ∧
    rightOut l%4 = 0 ∧ rightOut l = rightBase l+64*cap l ∧
    out6 l%4 = 0 ∧ out7 l%4 = 0 ∧ rightOut l+4*cap l ≤ out6 l ∧
    out6 l ≤ out7 l ∧ out7 l+4*grand l ≤ 2^24 := by
  cases l <;> decide

def rightLayout (d : RightSizes l) : HT3.Loop.Layout where
  f := 0x920c0
  a := rightBase l
  r := d.stored
  d := rightOut l
  cap := cap l
  kids := 0x92180
  l := out6 l
  m := d.six
  q := out7 l
  n := d.seven
  frame := by decide
  children := ⟨by decide,(right_bounds l).2.1⟩
  slots := by have := right_bounds l; have := d.limit; constructor <;> omega
  array := by have := right_bounds l; constructor <;> omega
  left := by have := right_bounds l; have := d.bound6; exact ⟨by omega,by omega,by omega⟩
  right := by have := right_bounds l; have := d.bound7; exact ⟨by omega,by omega,by omega⟩

variable {d : RightSizes l}

structure InputRight (d : RightSizes l) (s : MachineState) : Prop extends Installed l s where
  pc : s.pc = fullPC l
  ctrl : s.getReg .x3 = 0xb2000
  cursor : s.getReg .x4 = 0x920c0
  root : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 ≠ 0
  ports : TopHash.Ports s
  stored : TopBatch.read s (0x920c0+4) = rightBase l+32*d.stored
  end6 : TopBatch.read s (0x92180+52) = out6 l+4*d.six
  end7 : TopBatch.read s (0x92180+116) = out7 l+4*d.seven
  row6 : ∀ i < d.six, TopHash.Span (w (TopBatch.read s (out6 l+4*i))) 32
  row7 : ∀ i < d.seven, TopHash.Span (w (TopBatch.read s (out7 l+4*i))) 32

theorem InputRight.atRight (v : InputRight d s) :
    AtRight l (rightLayout d) (radix l) s := by
  have bound : HT3.Loop.Bounds (rightLayout d) 0x92040 (radix l) := by
    refine ⟨?_,?_,?_,?_⟩
    · change 0x2060 ≤ (0x92040 : Nat) ∧ 0x92040%8 = 0 ∧ 0x92040+64 ≤ 0x920c0
      decide
    · change (0x920c0 : Nat)%8 = 0 ∧ rightBase l%8 = 0
      exact ⟨by decide,(right_bounds l).1⟩
    · change rightBase l+32*(d.stored+cap l) ≤ rightOut l
      have := d.limit
      unfold rightOut
      omega
    · unfold Uniform2752.JoinLabel.Fits
      cases l <;> decide
  refine ⟨v.pc,?_,v.ctrl,v.root,rfl,v.toRoots⟩
  exact ⟨bound,v.cursor,by rw [v.cursor,v.root]; decide,v.mode,v.ports,(profile l).1,
    v.rightStart,v.stored,v.children,v.parent,v.modulus,v.start,v.empty,v.rightStop,
    v.sixth,v.end6,v.seventh,v.end7,v.row6,v.row7⟩

theorem InputRight.finish {bds : Sizes l} (v : InputRight d s) (left : Waiting bds s)
    (links : ∀ {t vs}, Entered h l (rightLayout d) (radix l) bds s t vs →
      Linked h p l (Sizes.layout bds) (radix l) (survivors vs) t)
    (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ k ≤ 2*cap l + slots s ∧ End p l s t :=
  v.atRight.finish left links env

#print axioms installed
#print axioms InputRight.atRight
#print axioms InputRight.finish
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
