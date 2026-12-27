import SignRouteBatchFrame

/-! Compose the final nonroot list with the complete root scan.
Search needs one remaining capacity and the actual surviving links. -/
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

def Paths (p : Place) (l : Layer) (t : MachineState) (ys xs : List Nat) :=
  ∀ y ∈ ys, ∀ x ∈ xs, Links p l t (w y) (w x)

theorem Staged.grid (q : Staged l g m a xs s) (out : Last h l g m s t vs n c)
    (paths : Paths p l t (survivors vs) xs) : Grid p l t := by
  have old (z : Nat) (az : z%4 = 0) (lo : 0x92040 ≤ z) (hi : z < 0x92100)
      (a : z ≠ 0x92080+4) (b : z ≠ 0x92080+44) (c : z ≠ 0x92080+52) :
      TopBatch.read t z = TopBatch.read s z := by
    have := q.node
    have := q.low
    exact out.unchanged z ⟨az,by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega)
  have kid : TopCombine.read t (0x92040+16) = 0x92080 := by
    change TopCombine.read t (w (0x92040+16)) = _
    rw [word_read,old _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),q.kids]; rfl
  have lo : left t = w g.d := by
    have start := q.input.out
    rw [q.node] at start
    change TopCombine.read t (w (0x92080+48)) = _
    rw [word_read,old _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),start]
  have hi : leftEnd t = w (g.d+4*(survivors vs).length) := by
    have stop := out.used
    rw [q.node] at stop
    change TopCombine.read t (w (0x92080+52)) = _
    rw [word_read,stop]
  have start : right t = w a := by
    change TopCombine.read t (w (0x92080+112)) = _
    rw [word_read,old _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),q.start]
  have stop : rightEnd t = w (a+4*xs.length) := by
    change TopCombine.read t (w (0x92080+116)) = _
    rw [word_read,old _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),q.endAt]
  have lrow := filtered q.input q.low out
  have rrow := q.row_after out
  constructor
  · exact kid
  · rw [lo,hi]; exact lrow.range
  · rw [start,stop]; exact rrow.range
  · rw [lo,hi]
    intro z good
    obtain ⟨ptr,mem,eq⟩ := lrow.ptr good
    rw [eq]; exact lrow.entry _ mem
  · rw [start,stop]
    intro z good
    obtain ⟨ptr,mem,eq⟩ := rrow.ptr good
    rw [eq]; exact rrow.entry _ mem
  · rw [lo,hi,start,stop]
    intro z z' live live'
    obtain ⟨ptr,mem,eq⟩ := lrow.ptr live
    obtain ⟨ptr',mem',eq'⟩ := rrow.ptr live'
    rw [eq,eq']
    exact paths ptr mem ptr' mem'

/-- Before any hypothesis about child links, the full internal walk
runs for its actual block count and returns the checked root inputs. -/
theorem Staged.full (h : Hash) (q : Staged l g m a xs s) :
    ∃ t vs n c, RingRows.Run h s t n ∧ n ≤ g.cap ∧ Transfer s t ∧
      Last h l g m s t vs n c ∧ Started l t t ∧
      Listed t g.d (survivors vs) ∧ Listed t a xs := by
  obtain ⟨t,vs,n,c,path,out⟩ := OwnerLoop.full h (.lower (LowerFrames.site l)) q.pc q.input
  have run : RingRows.Run h s t n :=
    path.replay (R := RingRows.Run h) RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans
  exact ⟨t,vs,n,c,run,out.count,q.transfer run out,out,q.started out,
    filtered q.input q.low out,q.row_after out⟩

def Linked (h : Hash) (p : Place) (l : Layer) (g : HT3.Loop.Layout) (m : Nat)
    (xs : List Nat) (s : MachineState) :=
  ∀ {t vs n c}, Last h l g m s t vs n c → Paths p l t (survivors vs) xs

def Finishing (h : Hash) (p : Place) (l : Layer) (s : MachineState) (b : Nat) :=
  Pending p l s b ∨ ∃ g m a xs, Staged l g m a xs s ∧ Linked h p l g m xs s ∧ b = g.cap

theorem finishing_search : Search h p l (Finishing h p l) := by
  intro s b ready env
  rcases ready with scanning | ⟨g,m,a,xs,q,links,rfl⟩
  · obtain ⟨u,k,i,e,le,tr,stop,next⟩ := pending_search (h := h) s b scanning env
    exact ⟨u,k,i,e,le,tr,stop,fun t again => .inl (next t again)⟩
  obtain ⟨t,vs,n,c,exec,le,tr,out,start,_⟩ := q.full h
  have init : Pending p l t 0 := ⟨t,q.grid out (links out),rfl,.inl start⟩
  obtain ⟨u,k,i,e,small,w,stop,next⟩ := pending_search (h := h) t 0 init (tr.env env)
  exact ⟨u,n+k,i,exec.trans e,by omega,chain tr w,stop,fun v again => .inl (next v again)⟩

theorem finish (q : Staged l g m a xs s) (links : Linked h p l g m xs s)
    (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ k ≤ g.cap + slots s ∧ End p l s t :=
  loop finishing_search (.inr ⟨g,m,a,xs,q,links,rfl⟩) env

#print axioms Staged.grid
#print axioms Staged.full
#print axioms finishing_search
#print axioms finish
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
