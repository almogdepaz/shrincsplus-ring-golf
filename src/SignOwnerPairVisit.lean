import SignOwnerPrefix
import SignMenuAfterPair

/-! Connect the first two actual menu calls and the optional parent
HASH to the paid visit. The next obligation is at the subsequent
draw, with the callback count unchanged and a measured visit prefix. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached
open Attached.Route (AfterPair Retry Ring)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice seekPrice

variable {entry tree old s d w v t : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b j i limit : Nat} {st : St} {a : BitVec 256}
  {post : MachineState → Prop} {model : PaidLoop St (BitVec 256)}

theorem Transfer.afterPair (r : AfterPair region old d p n b q w v t) :
    Transfer v t :=
  ⟨r.walkFrame.base,r.walkFrame.ctrl,r.walkFrame.link,r.walkFrame.credits,r.walkFrame.frame⟩

theorem Prefix.pair (entry : MachineState) (mark : Mark) :
    Prefix q old d p n b w 99 (AfterPair region old d p n b q w) :=
  Prefix.of_frame (fun _ r => r.afterPair q (supported entry mark).bounds)
    (fun _ _ r => Transfer.afterPair r)

/-- A draw reached from a specific paying path. The integer i measures
only the segment from the initialized seek through the first pair. -/
structure PairVisit (q : Hash) (entry tree old s d w v t : MachineState)
    (mark : Mark) (p : Place) (n b : Nat) (a : BitVec 256) (j i limit : Nat) : Prop where
  hit : AttachedEntry entry q old d n b a p
  prior : Path q s w j
  fits : j + seekPrice p + 99 ≤ limit
  seek : Route.Search region old d p n b w v
  loaded : slots v = 722181
  pair : AfterPair region old d p n b q w v t
  context : Context entry tree mark old d p n b t
  credit : slots t = 722181
  bound : i ≤ 99
  recent : Path q v t i
  path : Path q s t (j + seekPrice p + i)

theorem PairVisit.position
    (visit : PairVisit q entry tree old s d w v t mark p n b a j i limit) :
    t.pc = (site p).seek ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧
      ((t.getReg .x4 = Stores.atByte (Route.height p).firstFrame ∧
        t.getMem ((Route.height p).parentPtr + 24) = 2) ∨
       (t.getReg .x4 = (Route.height p).parentPtr + 64 ∧
        t.getMem ((Route.height p).grand + 24) = 1)) := by
  obtain ⟨_,_,draw⟩ := visit.pair.previous
  refine ⟨draw.pc.trans ?_,draw.root,draw.pass,draw.twin,?_⟩
  · unfold site
    cases Route.height p <;> rfl
  · rcases draw.choice with ⟨_,_,node,step,_⟩|⟨_,_,node,step,_⟩
    · exact .inl ⟨node,step⟩
    · exact .inr ⟨node,step⟩

/-- The plan starts only once both menu calls and the first comparison
have returned. All callback hashes are still available to the plan. -/
def PairFinish (q : Hash) (entry tree old s : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (st : St) (a : BitVec 256) (post : MachineState → Prop)
    (limit : Nat) :=
  ∀ d w v t j i, PairVisit q entry tree old s d w v t mark p n b a j i limit →
    Plan q entry tree old s d t mark p n b st post (j + seekPrice p + i) 722181 limit

theorem from_pair (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (data : Data entry tree old mark) (hit : AttachedEntry entry q old d n b a p)
    (ring : Ring region old d p n b w)
    (path : Path q s w j) (fits : j + seekPrice p + 99 ≤ limit)
    (finish : PairFinish q entry tree old s mark p n b st a post limit) :
    Piece image q post w (limit-j) := by
  apply from_seek live data ring path fits (Prefix.pair entry mark)
  intro v t i seek loaded pair ctx credit bound tail reached
  exact finish d w v t j i
    ⟨hit,path,fits,seek,loaded,pair,ctx,credit,bound,tail,reached⟩

/-- The allowance for the longer owner prefix is needed only on paths
where the three lower selections have already succeeded. -/
def PairDuties (z : MachineState) (q : Hash) (mark : Mark) (model : PaidLoop St (BitVec 256)) :=
  ∀ n b st old, Live z q mark (inv z q mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := q (SaltWire.index z q i)
    let limit := model.charge n b st a - 1
    let post := after z q mark (inv z q mark) n b (model.visit n b st a)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ w : Work, 1 + (w.total + 3316765) ≤ model.charge n b st a ∧
      ∀ s tree, Paying old s i a p → Data z tree old mark →
        Runs q z tree old mark p n b w ∧
        (∀ t j, j ≤ w.total + 3316765 → Path q s t j →
          (∀ l, Retry z q mark (memory z mark) n b st p l t → post t) ∧
          (∀ d, AttachedEntry z q old d n b a p → Ring region old d p n b t →
            j + seekPrice p + 99 ≤ limit)) ∧
        PairFinish q z tree old s mark p n b st a post limit

theorem remaining_of_pair (tasks : PairDuties entry q mark model) :
    Remaining entry q mark model := by
  intro n b st old live i a p selected
  obtain ⟨w,price,work⟩ := tasks n b st old live p selected
  refine ⟨w.budget,by rw [w.price]; exact price,?_⟩
  intro s tree pay start
  obtain ⟨runs,exits,finish⟩ := work s tree pay start
  refine ⟨runs.bodies,?_⟩
  intro t j le path
  rw [w.price] at le
  obtain ⟨retry,fits⟩ := exits t j le path
  exact ⟨retry,fun d hit ring _ => from_pair live start hit ring path (fits d hit ring) finish⟩

#print axioms Prefix.pair
#print axioms PairVisit.position
#print axioms from_pair
#print axioms remaining_of_pair
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
