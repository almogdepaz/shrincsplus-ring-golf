import SignRoutePrefixLoop

/-! From the right child's full label to the lower-tree return,
including a partially filled left child. Only the initial allocation
and live memory readings are parameters of the intervening walk. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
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
open TopBatch (read Valid)
open HT3.Loop (field)

variable {v : Counts l} {d : RightSizes l}

/-- COMPLETE counts the original occupied slots. USED counts the
filtered output pointers, which can be a different length. -/
structure Child (s : MachineState) (f a out n k : Nat) : Prop where
  start : read s f = a
  complete : read s (f+44) = a+32*n
  list : Available s out (f+52) k

theorem child {b : Word} (input : HT3.Loop.Input g a m s) (low : 0xc0000 ≤ g.a)
    (out : OwnerLoop.Batch h b r g a m s t vs n c) :
    Child t g.f g.a g.d g.r (survivors vs).length := by
  have := input.parent
  have := g.frame
  have := g.children
  have := g.slots
  have := g.array
  exact ⟨(out.unchanged _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans input.start,out.completeEq,available input low out⟩

theorem Child.move {f out : Nat} (q : Child s f a out n k)
    (words : ∀ z, z = f ∨ z = f+44 ∨ z = f+52 → read t z = read s z)
    (data : ∀ z, Valid z → out ≤ z → read t z = read s z) : Child t f a out n k :=
  ⟨(words _ (.inl rfl)).trans q.start,(words _ (.inr (.inl rfl))).trans q.complete,
    q.list.move (words _ (.inr (.inr rfl))) data⟩

structure Left (v : Counts l) (s : MachineState) (n i : Nat) : Prop extends Rows v s where
  stored : read s (0x92080+4) = 0xc0000+32*n
  step : read s (0x92080+24) = i
  saved : Saved v s i
  limit : n ≤ cap l

/-- In reverse heap order the right list is completed immediately
before the left seek. Its writes exclude the left STEP/CUR and END,
both frames of the left grandchildren and their filtered lists. -/
theorem Left.after (q : Left v s n i)
    (out : Last h l (rightLayout d) (radix l) s t vs k c)
    (atLeft : AtLeft l t (survivors vs)) : State v (survivors vs) t n i := by
  have same (z : Nat) (ok : Valid z) (range :
      (0x92040 ≤ z ∧ z < 0x920c0) ∨ (0x92100 ≤ z ∧ z < 0x92180) ∨
      rightOut l+4*cap l ≤ z) : read t z = read s z := by
    have := right_bounds l
    exact out.unchanged z ok (by omega)
      (by change z ≠ 0x920c0+4; omega) (by change z ≠ 0x920c0+44; omega)
      (by change z ≠ 0x920c0+52; omega) (by change z < rightBase l ∨ rightOut l+4*cap l ≤ z; omega)
  have := grand_bounds l
  have rows : Rows v t := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,q.four.move ?_
      (fun z ok lo => same z ok (by omega)),q.five.move ?_
      (fun z ok lo => same z ok (by omega))⟩
    all_goals rw [same _ (by unfold Valid; decide) (by omega)]
    exacts [q.kids,q.parent,q.empty,q.first,q.last,q.modulus,q.baseL,q.baseR,q.fullL,q.fullR]
  refine ⟨atLeft,rows,(same _ (by unfold Valid; decide) (.inl (by decide))).trans q.stored,
    (same _ (by unfold Valid; decide) (.inl (by decide))).trans q.step,?_,q.limit⟩
  unfold Saved
  rw [same _ (by unfold Valid; decide) (.inl (by decide))]
  exact q.saved

structure Input (d : RightSizes l) (v : Counts l) (s : MachineState) (n i : Nat) : Prop where
  pc : s.pc = fullPC l
  ctrl : s.getReg .x3 = 0xb2000
  cursor : s.getReg .x4 = 0x920c0
  root : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 ≠ 0
  ports : TopHash.Ports s
  right : read s (0x920c0+4) = rightBase l+32*d.stored
  left : read s (0x92080+4) = 0xc0000+32*n
  step : read s (0x92080+24) = i
  saved : Saved v s i
  limit : n ≤ cap l
  four : Child s 0x92100 (base4 l) (out4 l) v.first v.four
  five : Child s 0x92140 (base5 l) (out5 l) v.second v.five
  six : Available s (out6 l) (0x92180+52) d.six
  seven : Available s (out7 l) (0x92180+116) d.seven

theorem Input.setup (q : Input d v u n i) (init : LowerFrames.Ready l s t)
    (same : ∀ z, HeaderWord z → read u z = read t z) :
    InputRight d u ∧ Left v u n i := by
  obtain ⟨fixed,left⟩ := header_words init same
  exact ⟨⟨fixed,q.pc,q.ctrl,q.cursor,q.root,q.mode,q.ports,q.right,q.six.endAt,
    q.seven.endAt,q.six.span,q.seven.span⟩,
    ⟨left,fixed.modulus,q.four.start,q.five.start,q.four.complete,q.five.complete,
      q.four.list,q.five.list⟩,q.left,q.step,q.saved,q.limit⟩

/-- Link correctness is requested only after actual execution of the
right builder and the left seek loop. The right output is computed. -/
def PathsReady (h : Hash) (p : Place) (d : RightSizes l) (v : Counts l)
    (s : MachineState) (n i : Nat) :=
  ∀ {r t vs a b k}, Last h l (rightLayout d) (radix l) s r vs a b →
    (out : Done h v (survivors vs) r t n i k) →
    Linked h p l (v.layout (n+k) out.count) (radix l) (survivors vs) t

theorem Left.finish (q : Left v s n i) (right : InputRight d s)
    (links : PathsReady h p d v s n i) (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ n+k ≤ 3*cap l + slots s ∧ End p l s t := by
  obtain ⟨u,vs,k,c,path,le,tr,out,left⟩ := right.atRight.full h
  have next := q.after out left
  obtain ⟨t,m,rest,price,done⟩ := next.finish (fun d => links out d) (tr.env env)
  rw [tr.slots_eq] at price
  exact ⟨t,k+m,path.trans rest,by omega,done.pre tr.frame⟩

theorem Input.finish (q : Input d v u n i) (init : LowerFrames.Ready l s t)
    (same : ∀ z, HeaderWord z → read u z = read t z)
    (links : PathsReady h p d v u n i) (env : Environment l u) :
    ∃ y k, RingRows.Run h u y k ∧ n+k ≤ 3*cap l + slots u ∧ End p l u y := by
  obtain ⟨right,left⟩ := q.setup init same
  exact left.finish right links env

#print axioms child
#print axioms Left.after
#print axioms Input.finish

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
