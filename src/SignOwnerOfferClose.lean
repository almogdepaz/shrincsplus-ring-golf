import SignOwnerBatchLoop
import SignOwnerFunded
import SignVisitOwner

/-! Supply the owner callback allowance from setup, run the repeated
offer proof, then charge only the blocks consumed on the path reaching
the selected opening or the owner retry. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Stores.OwnerOffer
open Attached hiding count
open Attached.Route (First Ring Retry)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {entry tree old s d t : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b j k credit limit : Nat} {a : BitVec 256} {st : St}
  {post : MachineState → Prop} {model : PaidLoop St (BitVec 256)}

/-- The search may depend on the visit, heap and first menu reply.
All work between offers is charged separately from the offer count.
The continuing obligations are a retry correspondence or an opening
after an actual selection. -/
def Plan (q : Hash) (entry tree old s d t : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (st : St) (post : MachineState → Prop)
    (spent credit limit : Nat) :=
  ∃ (h : Tree) (I : MachineState → Nat → Prop) (budget : Nat), h.link = (Route.height p).link ∧
    Search q h I entry tree mark old d p n b ∧ I t budget ∧
    spent + (budget + credit) ≤ limit ∧
    (∀ u j, j ≤ limit → Path q s u j →
      Route.OwnerRetry entry q mark (memory entry mark) n b st p u → post u) ∧
    (∀ u v j, j ≤ limit → Path q s u j →
      Issued entry tree mark old d p n b h q v u →
      Callback.status v (q (query v)) = 1 → ¬ Callback.Veto v →
      Callback.Back h u 1 → Children v (regs v) u → Piece image q post u (limit-j))

theorem Plan.run (plan : Plan q entry tree old s d t mark p n b st post k credit limit)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (ctx : Context entry tree mark old d p n b t)
    (counted : slots t = credit) (path : Path q s t k) :
    Piece image q post t (limit-k) := by
  obtain ⟨h,I,budget,caller,step,start,fits,retry,opening⟩ := plan
  have run := loop live caller step start ctx
  rw [counted] at run
  apply charge run (by omega)
  intro u i done cost suffix
  have reached := path.append suffix
  have bound : k+i ≤ limit := by omega
  rw [Nat.sub_sub]
  rcases done with again|⟨v,issued,yes,ok,back,children⟩
  · exact ⟨0,.weaken (.next (retry u (k+i) bound reached again)) (Nat.zero_le _) le_rfl⟩
  · exact opening u v (k+i) bound reached issued yes ok back children

/-- The generic continuation for a first visit can be established
using the live value of its offer counter. -/
theorem finish (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (plan : ∀ d w v t i, AttachedEntry entry q old d n b a p →
      First region old d p n b q w v t → Data entry tree t mark →
      i ≤ limit → Path q s t i →
      Plan q entry tree old s d t mark p n b st post i (slots t) limit) :
    Finish q entry tree old s mark p n b a post limit := by
  intro d w v t i hit first data bound path
  exact (plan d w v t i hit first data bound path).run live (initial first data) rfl path

/-- The actual ring path installs the count, so the continuation only
needs plans for first visits that still have that exact credit. -/
def Funded (q : Hash) (entry tree old s : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (st : St) (a : BitVec 256) (post : MachineState → Prop)
    (limit : Nat) :=
  ∀ d w v t i, AttachedEntry entry q old d n b a p →
    First region old d p n b q w v t → Data entry tree t mark →
    i ≤ limit → Path q s t i → slots t = 722181 →
    Plan q entry tree old s d t mark p n b st post i 722181 limit

theorem from_ring (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (start : Data entry tree old mark)
    (pay : AttachedEntry entry q old d n b a p)
    (ring : Ring region old d p n b t)
    (path : Path q s t j) (fits : j + menuPrice p ≤ limit)
    (funded : Funded q entry tree old s mark p n b st a post limit) :
    Piece image q post t (limit-j) := by
  have r : Piece image q (fun u => u.getWord32 0x100010 = 722181 ∧
      ∃ v, First region old d p n b q t v u) t (menuPrice p) := by
    unfold menuPrice
    exact ring.first_funded q (supported entry mark).bounds storage
  apply charge r (by omega)
  rintro u i ⟨word,v,first⟩ hi tail
  have left : slots u = 722181 := by
    unfold slots Stores.OwnerOffer.count
    rw [word]
    rfl
  have data := start.move first.extra
  have reached := path.append tail
  have plan := funded d t v u (j+i) pay first data (by omega) reached left
  rw [Nat.sub_sub]
  exact plan.run live (initial first data) left reached

/-- Lower calls only need to finance the ring after three selections.
The owner search is required only at the funded first-menu endpoint. -/
def Duties (z : MachineState) (q : Hash) (mark : Mark) (model : PaidLoop St (BitVec 256)) :=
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
            j + menuPrice p ≤ limit)) ∧
        Funded q z tree old s mark p n b st a post limit

theorem remaining (tasks : Duties entry q mark model) : Remaining entry q mark model := by
  intro n b st old live i a p selected
  obtain ⟨w,price,work⟩ := tasks n b st old live p selected
  refine ⟨w.budget,by rw [w.price]; exact price,?_⟩
  intro s tree pay start
  obtain ⟨runs,exits,funded⟩ := work s tree pay start
  refine ⟨runs.bodies,?_⟩
  intro t j le path
  rw [w.price] at le
  obtain ⟨retry,fits⟩ := exits t j le path
  exact ⟨retry,fun d hit ring _ => from_ring live start hit ring path (fits d hit ring) funded⟩

#print axioms Plan.run
#print axioms finish
#print axioms from_ring
#print axioms remaining
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
