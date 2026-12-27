import SignRoutePrefixInsert

/-! Iterate the missing mode-one prefix at frame 2. Each iteration
either increments STEP or consumes one record slot. Both outcomes
reestablish the next seek conditions and retain the right list. -/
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

variable {v : Counts l}

def cost (v : Counts l) (n i : Nat) :=
  26 + (4*grand l+46)*(v.total-i) + (4*grand l+113+7*cap l)*(cap l-n)

structure Done (h : Hash) (v : Counts l) (xs : List Nat) (s t : MachineState)
    (n i k : Nat) : Prop where
  path : RingRows.Run h s t k
  paid : FixedSegment image h (Eq t) s k (cost v n i)
  transfer : Transfer s t
  count : n+k ≤ cap l
  stop : ∃ j ≥ i, read t (0x92080+24) = j ∧ (n+k = cap l ∨ v.total ≤ j)
  staged : Staged l (v.layout (n+k) count) (radix l) (rightOut l) xs t

private theorem terminal (q : State v xs s n i) (e : Steps image s k k t)
    (le : k ≤ 26) (keep : TopSeek.Kept s t) (cur : t.getReg .x4 = 0x92080)
    (pc : t.pc = fullPC l) (stop : n = cap l ∨ v.total ≤ i) :
    Done h v xs s t n i 0 :=
  ⟨.steps e,(FixedSegment.steps e (.next rfl)).weaken le_rfl (by unfold cost; omega),
    ⟨keep.regs _ (by decide),congrFun keep.mem _,congrFun keep.mem _,
      fun x _ => congrFun keep.mem _⟩,q.limit,
    ⟨i,le_rfl,(TopBatch.read_congr keep.mem _).trans q.step,stop⟩,q.stage pc cur keep⟩

private theorem Done.advance (r : Done h v xs u t n (i+1) k)
    (path : Steps image s a a u) (le : a ≤ 4*grand l+46)
    (live : i < v.total) (transfer : Transfer s u) :
    Done h v xs s t n i k := by
  have price : a + cost v n (i+1) ≤ cost v n i := by
    unfold cost
    rw [show v.total-i = (v.total-(i+1))+1 by omega,Nat.mul_succ]
    omega
  obtain ⟨j,hi,eq,stop⟩ := r.stop
  refine ⟨?_,(FixedSegment.steps path r.paid).weaken le_rfl price,
    chain transfer r.transfer,r.count,⟨j,by omega,eq,stop⟩,r.staged⟩
  simpa only [Nat.zero_add] using (RingRows.Run.steps path).trans r.path

private theorem Done.insert {y : MachineState} (r : Done h v xs u t (n+1) i k)
    (path : Steps image s a a y) (le : a ≤ 4*grand l+46)
    (ins : RingRows.Run h y u 1) (paid : FixedSegment image h (Eq u) y 1 (67+7*n))
    (room : n < cap l) (transfer : Transfer s u) :
    Done h v xs s t n i (1+k) := by
  have price : a + (67+7*n + cost v (n+1) i) ≤ cost v n i := by
    unfold cost
    rw [show cap l-n = (cap l-(n+1))+1 by omega,Nat.mul_succ]
    omega
  have tail := paid.bind (final := Eq t) (b' := k) (o' := cost v (n+1) i)
    (by rintro _ rfl; exact r.paid)
  refine ⟨?_,(FixedSegment.steps path tail).weaken le_rfl price,chain transfer r.transfer,
    ?_,?_,?_⟩
  · simpa only [Nat.zero_add] using (RingRows.Run.steps path).trans (ins.trans r.path)
  · rw [← Nat.add_assoc]; exact r.count
  · rw [← Nat.add_assoc]; exact r.stop
  · simpa only [Nat.add_assoc] using r.staged

private theorem walk (h : Hash) (q : State v xs s n i) (fuel : Nat)
    (budget : (cap l-n)+(v.total-i) < fuel) :
    ∃ t k, Done h v xs s t n i k := by
  induction fuel generalizing s n i with
  | zero => omega
  | succ fuel ih =>
    by_cases room : n < cap l
    · obtain ⟨t,k,path,le,keep,cur,done|draw⟩ := q.draw room
      · exact ⟨t,0,terminal q path le keep cur done.2 (.inr done.1)⟩
      have live := draw.live
      obtain ⟨u,b,scan,bound,advance|hit⟩ := draw.search cur
      · obtain ⟨next,tr⟩ := q.advance live keep advance
        obtain ⟨y,w,rest⟩ := ih next (by omega)
        exact ⟨y,w,rest.advance (path.trans scan) (by omega) live tr⟩
      · obtain ⟨node,tr,pair⟩ := q.select live keep hit
        obtain ⟨y,ins,paid,next,tx,_⟩ := node.insert h room hit.1 pair
        obtain ⟨z,w,rest⟩ := ih next (by omega)
        exact ⟨z,1+w,rest.insert (path.trans scan) (by omega) ins paid room (chain tr tx)⟩
    · have eq : n = cap l := by have := q.limit; omega
      have filled : Waiting v.toSizes s :=
        ⟨q.rows.toLeftStatic,by rw [q.stored,eq],q.rows.four.endAt,q.rows.five.endAt,
         q.rows.four.span,q.rows.five.span⟩
      obtain ⟨t,e,pc,cur,keep⟩ := q.toAtLeft.jump filled
      exact ⟨t,0,terminal q e (by decide) keep cur pc (.inl eq)⟩

/-- No hit pattern, row termination or insertion assumption is needed.
The exact number of one-block HASH calls is the increase in occupied
length between the initial seek and the concrete full label. -/
theorem State.run (h : Hash) (q : State v xs s n i) : ∃ t k, Done h v xs s t n i k :=
  walk h q _ (Nat.lt_succ_self _)

theorem State.finish (q : State v xs s n i)
    (links : ∀ {t k}, (d : Done h v xs s t n i k) →
      Linked h p l (v.layout (n+k) d.count) (radix l) xs t)
    (env : Environment l s) :
    ∃ t k, RingRows.Run h s t k ∧ n+k ≤ 2*cap l + slots s ∧ End p l s t := by
  obtain ⟨t,k,d⟩ := q.run h
  obtain ⟨u,m,path,le,out⟩ := Batch.finish d.staged (links d) (d.transfer.env env)
  change m ≤ cap l + slots t at le
  rw [d.transfer.slots_eq] at le
  have := d.count
  exact ⟨u,k+m,d.path.trans path,by omega,out.pre d.transfer.frame⟩

#print axioms State.run
#print axioms State.finish

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
