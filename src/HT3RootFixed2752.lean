import HT3FinalPair2752
import LeafTreeCall

/-! The result of the root scan includes the exact cost and either the
first matching pair's indices or exhaustion of both lists. Both images
return to the saved link without changing memory or issuing HASH. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (prepared)
open TopCombine (First NoRows)
open Keygen.RootPackets (Pair)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1350000

variable {mode : Mode} {s t u : MachineState} {ra : Word}
variable {l r k : Nat} {x : Option Pair}

inductive Decision (s t : MachineState) (ra : Word) (l r : Nat) : Option Pair → Nat → Prop where
  | miss (empty : NoRows (prepared s) l r) (out : Root.Returned s t ra 0 (0,0)) :
      Decision s t ra l r none (Root.missCost l r)
  | hit {i j : Nat} (out : Root.Accepted s t ra l r i j) :
      Decision s t ra l r (some (TopCall.pair (Root.chosen s i j))) (Root.successCost r i j)

theorem Decision.pick (d : Decision s t ra l r x k) : Pick s l r x := by
  cases d with
  | miss empty => exact .inl ⟨empty,rfl⟩
  | hit out => exact .inr ⟨_,_,out.first,rfl⟩

theorem Decision.returned (d : Decision s t ra l r x k) :
    Root.Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) := by
  cases d with
  | miss _ out => exact out
  | hit out => exact out.toReturned

/-- The same incoming lists determine both the result and charge. -/
theorem Decision.unique {y : Option Pair} {j : Nat}
    (a : Decision s t ra l r x k) (b : Decision s u ra l r y j) : x = y ∧ k = j := by
  cases a with
  | miss no =>
    cases b with
    | miss => exact ⟨rfl,rfl⟩
    | hit out => exact (no _ out.first.left _ out.first.right out.first.hit).elim
  | hit out =>
    cases b with
    | miss no => exact (no _ out.first.left _ out.first.right out.first.hit).elim
    | hit next =>
      obtain ⟨rfl,rfl⟩ := Root.unique out.first next.first
      exact ⟨rfl,rfl⟩

/-- Even the last possible hit is cheaper than exhausting all rows. -/
theorem Decision.bound (a : Decision s t ra l r x k) : k ≤ Root.missCost l r := by
  cases a with
  | miss => exact le_rfl
  | @hit i j out =>
    have count := Nat.mul_le_mul_left (8*r+6) (show i+1 ≤ l from out.first.left)
    rw [Nat.mul_succ] at count
    have := out.first.right
    unfold Root.successCost Root.missCost TopCombine.pairCost
    omega

theorem Decision.limit (a : Decision s t ra l r x k) (left : l ≤ 7183) (right : r ≤ 7183) :
    k ≤ 412807023 := by
  have cap := Nat.mul_le_mul (show 8*r+6 ≤ 8*7183+6 by omega) left
  have bound := a.bound
  unfold Root.missCost at bound
  omega

theorem Ready.fixed (a : Ready s (LeafAll.caller mode) ra l r) (h : Hash) :
    ∃ t x k, Decision s t ra l r x k ∧ Steps mode.image s k k t ∧ Runs mode h s t k k 0 := by
  have code : TopBatch.BatchImage mode.image (LeafAll.caller mode) := by
    cases mode with
    | keygen => exact TopBatch.keygen_batch
    | sign => exact TopBatch.signer_batch
  have ret : TopCall.Code mode.image (LeafAll.caller mode) := by
    cases mode with
    | keygen => exact TopCall.keygen
    | sign => exact TopCall.signer
  rcases TopCombine.choose (prepared s) l r with empty|⟨i,j,hit⟩
  · obtain ⟨t,st,out⟩ := Root.miss code ret a.toReady empty
    exact ⟨t,_,_,.miss empty out,st,LeafAll.steps st⟩
  · obtain ⟨t,st,out⟩ := Root.accept code ret a.toReady hit (a.aligned i j hit)
    exact ⟨t,_,_,.hit out,st,LeafAll.steps st⟩

#print axioms Decision.pick
#print axioms Decision.returned
#print axioms Decision.unique
#print axioms Decision.bound
#print axioms Decision.limit
#print axioms Ready.fixed
end Alias29.U2752.HT3.Last
