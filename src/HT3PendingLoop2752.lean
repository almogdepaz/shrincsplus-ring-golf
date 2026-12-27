import HT3PendingScan2752

/-! Loop until the final internal batch starts. A miss increases STEP
and a hit increases the record count. Neither path can run forever. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}
open Keygen.RootPackets (Pair Nodes)
open TopHash

theorem reply_table {i m : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (h : Matched.Table s i m) (bound : i ≤ 7183) (a : BitVec 256) :
    ∃ t k, Steps im (writeHash (pairState s (loc b 206)) a) k (k+18) t ∧
      k ≤ 50318 ∧ Matched.Inserted b s t a i m := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨parse,atStore,parsed⟩ := pair.reply code.hash here a
  obtain ⟨space,pos,md⟩ := h.space.move parsed.toFrame
  have stores := space.steps code.hash atStore
  let r := stored (pairResult s (loc b 206) a) (loc b 206)
  have f : Matched.Fresh s r a i m :=
    Matched.fresh h ⟨_,parsed,pos,parsed.entry space h.fit (md.trans h.modEq) _⟩
  have scan : r.pc = loc b 283 := by
    change loc b 206 + 308 = _
    rw [loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨u,k,twins,le,done⟩ := f.layout.run code.twins scan
  exact ⟨u,29+k,((parse.trans stores).trans twins).of_eq rfl
    (by omega),by omega,Matched.insert h f done⟩

theorem reply (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (v : AtTwo s ra z n) (a : BitVec 256) :
    ∃ t k, Steps im (writeHash (pairState s (loc b 206)) a) k (k+18) t ∧
      k ≤ 50318 ∧ Matched.Inserted b s t a z.k 524288 :=
  reply_table code pc pair (table v).1 z.left a

def budget (r : Nat) := 113175002102 + 26 + 2147530*r

structure Ended (ra : Word) (max : Nat) (t : MachineState) (x : Option Pair)
    (c : ExecCost) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  status : t.getReg .x10 = if x.isSome then 1 else 0
  nodes : Nodes t (x.getD (0,0))
  blocks : c.blocks ≤ max
  calls : c.calls = c.blocks
  price : c.cycles = c.steps + 147*c.blocks

def Run (im : Image) (s : MachineState) (ra : Word) (limit cap : Nat) :=
  ∃ tree : OracleComp HashSpec (Option Pair), SimRun im s tree limit (Ended ra cap)

theorem Run.pre {k bound limit cap : Nat} (st : Steps im s k k t)
    (tail : Run im t ra limit cap) (le : k+limit ≤ bound) : Run im s ra bound cap := by
  obtain ⟨tree,sim⟩ := tail
  refine ⟨tree,(SimRun.steps_then st sim).conseq le ?_⟩
  rintro u x _ ⟨c,p,_,rfl⟩ _
  exact ⟨p.pc,p.status,p.nodes,by simpa only [ExecCost.add,Nat.zero_add] using p.blocks,
    by simp only [ExecCost.add,Nat.zero_add,p.calls],by simp only [ExecCost.add,p.price]; omega⟩

theorem last_limit (z : Counts) (small : n ≤ 7183) :
    Last.limit z.two n ≤ 113175002102 := by
  have count : Loop.comparisons z.two ≤ (1492+1)*1492 :=
    Nat.mul_le_mul (Nat.add_le_add_right z.five _) z.four
  have old : z.two.r ≤ 7183 := z.left
  have cap : z.two.cap = 7183 := rfl
  have init : Loop.setup z.two ≤ 11 := by unfold Loop.setup; split <;> decide
  have turns := Nat.mul_le_mul (show 7*z.two.r+16 ≤ 7*7183+16 by omega) count
  have adds := Nat.mul_le_mul_right 7183 (show 7*(z.two.r+7183)+58 ≤ 7*(7183+7183)+58 by omega)
  have root := Nat.mul_le_mul_right 7183 (show 8*n+6 ≤ 8*7183+6 by omega)
  have sum := Nat.add_le_add (Nat.add_le_add init
    (Nat.add_le_add (Nat.add_le_add turns adds) (Nat.le_refl (8*7183+10))))
    (Nat.add_le_add root (Nat.le_refl 15))
  unfold Last.limit Last.rootCost Loop.budget Loop.price
  rw [cap]
  exact sum

theorem finish (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (v : AtTwo s ra z n) :
    Run im s ra 113175002102 (7183 + (7183-z.k)) := by
  have h := v.headers.left v.control v.pending v.frame (by rw [v.mode]; decide)
  have ctx : Last.Context s z.two ra 0x1ae7f8 n :=
    ⟨rfl,le_rfl,v.control.root,v.control.link,v.headers.root,v.headers.out3,v.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,v.right⟩
  obtain ⟨tree,sim⟩ := Last.reach code ret pc h ctx
  exact ⟨tree,sim.conseq (last_limit z v.size) (fun _ _ _ p _ =>
    ⟨p.pc,p.status,p.nodes,p.blocks.trans (Nat.le_add_right 7183 _),p.calls,p.price⟩)⟩

theorem request_table {i m : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (h : Matched.Table s i m) (pair : PairReady s) (bound : i ≤ 7183) (limit cap : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a i m →
      Run im t ra limit cap) :
    Run im s ra (14+(50318+limit)) (1+cap) := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let post := fun t x (c : ExecCost) => ∃ k d, Ended ra cap t x d ∧
    c = (ExecCost.mk k (k+18) 0 0).add d
  have rest (a : BitVec 256) : ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun im (writeHash (pairState s (loc b 206)) a) tree (50318+limit) post := by
    obtain ⟨t,k,st,le,ins⟩ := reply_table code pc pair h bound a
    obtain ⟨tree,sim⟩ := next a t ins
    refine ⟨tree,(SimRun.steps_then st sim).conseq (Nat.add_le_add_right le _) ?_⟩
    rintro _ _ _ ⟨d,p,_,rfl⟩ _
    exact ⟨k,d,p,rfl⟩
  choose tree run using rest
  have both := SimRun.bind (ideal₂ := tree) (m₂ := 50318+limit)
    (P₂ := fun _ _ _ => post) call.sim (by rintro _ a _ ⟨rfl,_⟩ _; exact run a)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro _ _ _ ⟨_,_,_,_,⟨_,rfl⟩,_,⟨k,d,p,rfl⟩,_,rfl⟩ _
  have := p.blocks
  have := p.calls
  have := p.price
  refine ⟨p.pc,p.status,p.nodes,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

theorem request (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : AtTwo s ra z n) (pair : PairReady s) (room : z.k < 7183) (limit : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a z.k 524288 →
      Run im t ra limit (7183+(7183-(z.k+1)))) :
    Run im s ra (14+(50318+limit)) (7183+(7183-z.k)) := by
  have eq : 7183+(7183-z.k) = 1 + (7183+(7183-(z.k+1))) := by omega
  rw [eq]
  exact request_table code pc (table v).1 pair z.left limit _ next

theorem loop (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (v : AtTwo s ra z n) (a : Ready s) (fuel : Nat)
    (le : rank s z ≤ fuel) : Run im s ra (budget fuel) (7183+(7183-z.k)) := by
  induction fuel using Nat.strong_induction_on generalizing s z with
  | h fuel ih =>
    by_cases closed : Before.Closed s z
    · obtain ⟨t,st,here,two,_⟩ := Before.seek v code pc closed
      have : Before.dispatch z ≤ 25 := by unfold Before.dispatch; split <;> decide
      exact Run.pre st (finish code ret here two) (by unfold budget; omega)
    obtain ⟨lt,room⟩ := need a closed
    obtain ⟨u,k,front,short,f,d,eq,dest⟩ := prepare code pc v a closed
    rcases dest with full|⟨start,r⟩
    · exact Run.pre front (finish code ret full f) (by unfold budget; omega)
    obtain ⟨t,m,scan,bound,two,ready,act⟩ := row code start f d r
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases act with ⟨here,inc⟩|⟨here,same,pair⟩
    · exact Run.pre (front.trans scan)
        (ih _ pos here two ready (by unfold rank; omega)) (by unfold budget; omega)
    refine Run.pre (front.trans scan)
      (request code here two pair room (budget (fuel-1)) ?_) (by unfold budget; omega)
    intro ans q out
    obtain ⟨next,live,data,mark⟩ := inserted two ready room out
    exact ih _ pos next live data (by unfold rank; change 2984-step q + (7183-(z.k+1)) ≤ _; omega)

#print axioms reply_table
#print axioms request_table
#print axioms reply
#print axioms finish
#print axioms request
#print axioms loop
end Alias29.U2752.HT3.PendingRead
