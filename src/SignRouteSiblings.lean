import SignRouteWaiting

/-! A right-child list followed by an already-full left child. The
actual seek branch reuses the stored left list without a new draw.
The root scan starts after these two internal lists. -/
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

variable {d : Sizes l}

theorem AtLeft.jump (a : AtLeft l s xs) (v : Waiting d s) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = fullPC l ∧ t.getReg .x4 = 0x92080 ∧
      TopSeek.Kept s t := by
  have root : TopSeek.root s = false := by rw [TopSeek.root,a.cursor,a.root]; decide
  have full : TopSeek.full s = true := by
    rw [TopSeek.full,TopSeek.field,TopSeek.field,a.cursor]
    change (!(TopCombine.read s (w (0x92080+4))).ult
      (TopCombine.read s (w (0x92080+8)))) = true
    rw [word_read,word_read,v.filled,a.fixed.leftLimit,BitVec.ult]
    simp
  obtain ⟨t,e,pc,cur,keep⟩ := (LowerFrames.site l).seek a.pc
    (by rw [a.cursor]; unfold TopSeek.Span; decide)
  rw [TopSeek.seekCost,if_neg (by rw [root]; decide),if_pos full] at e
  rw [LowerSeek.seekPC,if_neg (by rw [root]; decide),if_pos full] at pc
  exact ⟨t,e,pc.trans (by cases l <;> rfl),cur.trans a.cursor,keep⟩

theorem AtLeft.enter (a : AtLeft l s xs) (v : Waiting d s)
    (fit : Uniform2752.JoinLabel.Fits m) (mod : TopBatch.read s (0x92040+12) = m) :
    ∃ t, Steps image s 4 4 t ∧ Transfer s t ∧ Staged l (Sizes.layout d) m (rightOut l) xs t := by
  obtain ⟨t,e,pc,cur,keep⟩ := a.jump v
  have r := (keep.regs .x6 (by decide)).trans a.root
  have b := (keep.regs .x7 (by decide)).trans a.mode
  have ports : TopHash.Ports t := ⟨(keep.regs _ (by decide)).trans a.ports.mode,
    (keep.regs _ (by decide)).trans a.ports.src,(keep.regs _ (by decide)).trans a.ports.bytes,
    (keep.regs _ (by decide)).trans a.ports.dst,(keep.regs _ (by decide)).trans a.ports.radix⟩
  have same (z : Nat) := TopBatch.read_congr keep.mem z
  have built := a.toBuilt.move (t := t) (fun z _ => same z)
  have next := v.move (t := t) (fun z _ _ => same z)
  have tr : Transfer s t := ⟨keep.regs _ (by decide),congrFun keep.mem _,
    congrFun keep.mem _,fun x _ => congrFun keep.mem x⟩
  refine ⟨t,e,tr,built.staged pc ?_ ((keep.regs _ (by decide)).trans a.ctrl) r rfl⟩
  have bound : HT3.Loop.Bounds (Sizes.layout d) 0x92040 m := by
    refine ⟨?_,?_,?_,fit⟩
    · change 0x2060 ≤ (0x92040 : Nat) ∧ 0x92040%8 = 0 ∧ 0x92040+64 ≤ 0x92080
      decide
    · change (0x92080 : Nat)%8 = 0 ∧ (0xc0000 : Nat)%8 = 0
      decide
    · change 0xc0000+32*(cap l + cap l) ≤ 0xc0000+64*cap l
      omega
  refine ⟨bound,cur,by rw [cur,r]; decide,by rw [b]; decide,ports,(profile l).1,
    built.fixed.leftStart,next.filled,next.kids,next.parent,(same _).trans mod,
    built.fixed.leftOut,next.empty,?_,next.first,next.end4,next.last,next.end5,
    next.row4,next.row5⟩
  change TopBatch.read t (0x92080+56) = 0xc0000+64*cap l+4*cap l
  rw [built.fixed.leftStop]
  omega

structure Entered (h : Hash) (l : Layer) (g : HT3.Loop.Layout) (m : Nat) (d : Sizes l)
    (s t : MachineState) (vs : Items) : Prop where
  previous : ∃ r n c, Last h l g m s r vs n c ∧ Steps image r 4 4 t
  staged : Staged l (Sizes.layout d) m (rightOut l) (survivors vs) t

/-- No child-link assumption is needed to execute the right-hand list
and reach the next full label with the resulting right-hand output. -/
theorem AtRight.enter (h : Hash) (q : AtRight l g m s) (v : Waiting d s) :
    ∃ t vs n, RingRows.Run h s t n ∧ n ≤ cap l ∧ Transfer s t ∧
      Entered h l g m d s t vs := by
  obtain ⟨r,vs,n,c,run,limit,tr,out,a⟩ := q.full h
  have lo := (q.fixed.last q.input q.node).2.2.2.1
  have node := q.node
  have mod := (out.unchanged (0x92040+12) ⟨by decide,by decide⟩ (by decide)
    (by omega) (by omega) (by omega) (by omega)).trans q.input.modulus
  obtain ⟨t,e,w,ready⟩ := a.enter (v.after q out) q.input.fit mod
  exact ⟨t,vs,n,run.trans (.steps e),limit,chain tr w,⟨r,n,c,out,e⟩,ready⟩

theorem AtRight.finish (q : AtRight l g m s) (v : Waiting d s)
    (links : ∀ {t vs}, Entered h l g m d s t vs →
      Linked h p l (Sizes.layout d) m (survivors vs) t)
    (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ k ≤ 2*cap l + slots s ∧ End p l s t := by
  obtain ⟨t,vs,n,run,limit,tr,out⟩ := q.enter h v
  obtain ⟨u,k,rest,le,done⟩ := Batch.finish out.staged (links out) (tr.env env)
  change k ≤ cap l + slots t at le
  rw [tr.slots_eq] at le
  exact ⟨u,n+k,run.trans rest,by omega,done.pre tr.frame⟩

#print axioms AtLeft.enter
#print axioms AtRight.enter
#print axioms AtRight.finish
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
