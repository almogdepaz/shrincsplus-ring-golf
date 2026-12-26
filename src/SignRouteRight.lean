import SignRouteRootFields

/-! From the right child's full dispatch to seek at its left sibling.
The right output and the two frame headers are concrete machine reads. -/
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

structure Built (l : Layer) (s : MachineState) (xs : List Nat) : Prop where
  fixed : Roots l s
  used : TopBatch.read s (0x920c0+52) = rightOut l+4*xs.length
  row : Listed s (rightOut l) xs
  size : xs.length ≤ cap l

/-- Sufficient 32-bit frame for any left-prefix work between the
completed right child and the left child's full label. -/
def Retain (l : Layer) (s t : MachineState) :=
  ∀ z, Static z ∨ z = 0x920c0+52 ∨
    (z%4 = 0 ∧ rightOut l ≤ z ∧ z < rightOut l+4*cap l) →
    TopBatch.read t z = TopBatch.read s z

private theorem move_output (data : TopBatch.Output s a xs)
    (al : a%4 = 0) (keep : ∀ z, z%4 = 0 → a ≤ z → z < a+4*xs.length →
      TopBatch.read t z = TopBatch.read s z) : TopBatch.Output t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons y ys ih =>
    rw [List.length_cons] at keep
    obtain ⟨head,tail⟩ := data
    exact ⟨(keep a al le_rfl (by omega)).trans head,
      ih tail (by omega) (fun z ok lo hi => keep z ok (by omega) (by omega))⟩

theorem Built.move (v : Built l s xs) (keep : Retain l s t) : Built l t xs := by
  refine ⟨v.fixed.move (fun z hz => keep z (.inl hz)),
    (keep _ (.inr (.inl rfl))).trans v.used,
    ⟨v.row.low,v.row.align,v.row.bound,?_,v.row.entry⟩,v.size⟩
  exact move_output v.row.data v.row.align
    (fun z al lo hi => keep z (.inr (.inr ⟨al,lo,by have := v.size; omega⟩)))

theorem Built.staged (v : Built l s xs) (pc : s.pc = fullPC l)
    (input : HT3.Loop.Input g 0x92040 m s) (ctrl : s.getReg .x3 = 0xb2000)
    (root : s.getReg .x6 = 0x92040) (node : g.f = 0x92080) :
    Staged l g m (rightOut l) xs s := by
  obtain ⟨eq,_,_,sep,hi⟩ := v.fixed.first input node
  exact ⟨pc,input,ctrl,root,node,eq.ge,hi,v.fixed.kids,v.fixed.start,v.used,v.row,
    sep.trans (Nat.le_add_right _ _)⟩

structure AtRight (l : Layer) (g : HT3.Loop.Layout) (m : Nat) (s : MachineState) : Prop where
  pc : s.pc = fullPC l
  input : HT3.Loop.Input g 0x92040 m s
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = 0x92040
  node : g.f = 0x920c0
  fixed : Roots l s

structure AtLeft (l : Layer) (s : MachineState) (xs : List Nat) : Prop extends Built l s xs where
  pc : s.pc = seekPC l
  cursor : s.getReg .x4 = 0x92080
  mode : s.getReg .x7 = 1
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = 0x92040
  ports : TopHash.Ports s

private theorem survives (q : AtRight l g m s) (out : Last h l g m s t vs n c) :
    Roots l t := by
  have lo := (q.fixed.last q.input q.node).2.2.2.1
  have node := q.node
  apply q.fixed.move
  intro z hz
  have ok : TopBatch.Valid z ∧ 0x2060 ≤ z ∧ z < 0xc0000 ∧ z ≠ 0x920c0+4 ∧
      z ≠ 0x920c0+44 ∧ z ≠ 0x920c0+52 := by
    simp only [Static,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold TopBatch.Valid <;> decide
  exact out.unchanged z ok.1 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem AtRight.transfer (q : AtRight l g m s) (run : RingRows.Run h s t n)
    (out : Last h l g m s t vs n c) : Transfer s t := by
  have keep (x : Word) (ok : x.toNat < 0x2000 ∨
      (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ (0xb2000 ≤ x.toNat ∧ x.toNat < 0xb2020) ∨
      0xff6000 ≤ x.toNat) : t.getMem x = s.getMem x := by
    have node := q.node
    obtain ⟨_,_,_,lo,hi⟩ := q.fixed.last q.input node
    apply mem_of_reads run
    rintro ⟨al,bound⟩
    have same (z : Nat) (az : z%4 = 0) (l : x.toNat ≤ z) (u : z ≤ x.toNat+4) :
        TopBatch.read t z = TopBatch.read s z :=
      out.unchanged z ⟨az,by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨same _ (by omega) le_rfl (by omega),same _ (by omega) (by omega) le_rfl⟩
  exact ⟨out.regs _ (by decide),keep _ (by decide),keep _ (by decide),fun x safe =>
      keep x (by unfold Safe at safe; omega)⟩

theorem AtRight.full (h : Hash) (q : AtRight l g m s) :
    ∃ t vs n c, RingRows.Run h s t n ∧ n ≤ cap l ∧ Transfer s t ∧
      Last h l g m s t vs n c ∧ AtLeft l t (survivors vs) := by
  obtain ⟨t,vs,n,c,path,out⟩ := OwnerLoop.full h (.lower (LowerFrames.site l)) q.pc q.input
  have run : RingRows.Run h s t n :=
    path.replay (R := RingRows.Run h) RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans
  obtain ⟨_,d,limit,low,_⟩ := q.fixed.last q.input q.node
  have root := (out.regs .x6 (by decide)).trans q.root
  have addr : w (g.f-64) = 0x92080 := by rw [q.node]; rfl
  have ne : w (g.f-64) ≠ t.getReg .x6 := by rw [addr,root]; decide
  have used := out.used
  rw [q.node,d] at used
  have row := filtered q.input low out
  rw [d] at row
  have p := q.input.ports
  exact ⟨t,vs,n,c,run,out.count.trans_eq limit,q.transfer run out,out,
    ⟨survives q out,used,row,(TopBatch.survivors_length vs).trans (out.size.trans_eq limit)⟩,
    out.pc.trans (if_neg ne),out.cursor.trans addr,out.mode.trans (if_neg ne),
    (out.regs _ (by decide)).trans q.ctrl,root,(out.regs _ (by decide)).trans p.mode,
    (out.regs _ (by decide)).trans p.src,(out.regs _ (by decide)).trans p.bytes,
    (out.regs _ (by decide)).trans p.dst,out.radix⟩

#print axioms Built.move
#print axioms Built.staged
#print axioms AtRight.full
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
