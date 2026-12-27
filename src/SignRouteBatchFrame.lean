import SignRouteMemory
import SignRouteBatchLists

/-! The last nonroot invocation is the first (left) child. It keeps
the right output and the caller's environment while building its own
filtered list. -/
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
open TopBatch (Output survivors Items word_read)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)

variable {g : HT3.Loop.Layout} {p : Place} {l : Layer} {a b i j k m r c : Nat}
variable {xs ys : List Nat} {vs : Items}

def fullPC (l : Layer) := loc (seekPC l) (matchedIndex (seekPC l)+60)

abbrev Last (h : Hash) (l : Layer) (g : HT3.Loop.Layout) (m : Nat) :=
  OwnerLoop.Batch h (seekPC l) (matchedIndex (seekPC l)) g 0x92040 m

structure Staged (l : Layer) (g : HT3.Loop.Layout) (m a : Nat) (xs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = fullPC l
  input : HT3.Loop.Input g 0x92040 m s
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = 0x92040
  node : g.f = 0x92080
  low : 0xc0000 ≤ g.a
  high : g.d+4*g.cap ≤ 0xff6000
  kids : TopBatch.read s (0x92040+16) = 0x92080
  start : TopBatch.read s (0x92080+112) = a
  endAt : TopBatch.read s (0x92080+116) = a+4*xs.length
  row : Listed s a xs
  sep : g.d+4*g.cap ≤ a

theorem Staged.transfer (q : Staged l g m a xs s)
    (run : RingRows.Run h s t n) (out : Last h l g m s t vs n c) :
    Transfer s t := by
  have keep (x : Word) (ok : x.toNat < 0x2000 ∨
      (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ (0xb2000 ≤ x.toNat ∧ x.toNat < 0xb2020) ∨
      0xff6000 ≤ x.toNat) : t.getMem x = s.getMem x := by
    have node := q.node
    have lo := q.low
    have hi := q.high
    apply mem_of_reads run
    rintro ⟨al,bound⟩
    have same (z : Nat) (az : z%4 = 0) (l : x.toNat ≤ z) (u : z ≤ x.toNat+4) :
        TopBatch.read t z = TopBatch.read s z :=
      out.unchanged z ⟨az,by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨same _ (by omega) le_rfl (by omega),same _ (by omega) (by omega) le_rfl⟩
  exact ⟨out.regs _ (by decide),keep _ (by decide),keep _ (by decide),fun x safe =>
      keep x (by unfold Safe at safe; omega)⟩

theorem Staged.row_after (q : Staged l g m a xs s) (out : Last h l g m s t vs n c) :
    Listed t a xs := by
  refine ⟨q.row.low,q.row.align,q.row.bound,?_,q.row.entry⟩
  apply TopBatch.output_after q.row.data q.row.align q.row.bound
  intro z valid ge
  have := q.row.low
  have := q.node
  have := q.sep
  exact out.unchanged z valid (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Staged.started (q : Staged l g m a xs s) (out : Last h l g m s t vs n c) :
    Started l t t := by
  have ctrl := (out.regs .x3 (by decide)).trans q.ctrl
  have root := (out.regs .x6 (by decide)).trans q.root
  have node : w (g.f-64) = 0x92040 := by rw [q.node]; rfl
  refine ⟨⟨ctrl,out.cursor.trans node,root,fun _ _ => rfl⟩,?_⟩
  rw [out.pc,if_pos (node.trans root.symm)]
  exact (OwnerMatched.shift 79).symm

#print axioms Staged.transfer
#print axioms Staged.row_after
#print axioms Staged.started
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
