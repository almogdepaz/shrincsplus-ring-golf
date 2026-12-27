import SignPadsScan
import EvaluatedHashStep

/-! Any number of skipped salts followed by the first admissible one.
The digest transcript contributes one block per salt. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index

variable {entry s : MachineState} {h : Hash} {n k r : Nat} {token : Mark}
  {st : St} {p : Place}

/-- A traced scan has a concrete endpoint. Weakening its ordinary budget
does not change the number of single-block queries on the path. -/
private theorem single_blocks {post : MachineState → Prop} {tr : List Query} {b o : Nat}
    (path : TFixed image h post s tr b o) (one : ∀ q ∈ tr, q.blocks = 1) :
    ∃ t i c, Runs .sign h s t i c tr.length ∧ c ≤ o + 130 * tr.length ∧ post t := by
  induction path with
  | @next s done =>
    exact ⟨s,0,0,by intro fuel; simp [Execution.charge],by decide,done⟩
  | steps step _ ih =>
    obtain ⟨t,i,c,run,bound,done⟩ := ih one
    have joined := LeafAll.join (LeafAll.steps (m := .sign) step) run
    rw [Nat.zero_add] at joined
    exact ⟨t,_,_,joined,by omega,done⟩
  | @hash s q tr b o op _ ih =>
    obtain ⟨t,i,c,run,bound,done⟩ := ih (fun q hq => one q (List.mem_cons_of_mem _ hq))
    have call : Runs .sign h s (writeHash s (h q)) 1 130 1 := by
      intro fuel
      have e := evaluated_hash_step h fuel op.op op.mode op.valid
      rw [op.input,one q (by simp)] at e
      exact e
    have joined := LeafAll.join call run
    rw [Nat.add_comm 1 tr.length] at joined
    exact ⟨t,_,_,joined,by rw [List.length_cons]; omega,done⟩
  | weaken _ _ _ ih =>
    obtain ⟨t,i,c,run,bound,done⟩ := ih one
    exact ⟨t,i,c,run,by omega,done⟩

private theorem one_query {i : Nat} :
    ∀ q ∈ [SaltWire.index entry h i], q.blocks = 1 := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  unfold SaltWire.index
  rfl

/-- The old state is the live scan that issued the selected digest.
The history is unchanged by the intervening skips, but the tape has grown. -/
def Admitted (entry : MachineState) (h : Hash) (token : Mark)
    (n k : Nat) (fs : Loop.History Place) (p : Place) (t : MachineState) : Prop :=
  ∃ old tape, Live entry h token (VisitData.inv entry h token) (n+1) (k+1) (fs,tape) old ∧
    ZeroPads old ∧ AttachedEntry entry h old t n k (h (SaltWire.index entry h (2^25 - (n+1)))) p ∧
    ZeroPads t

/-- Count backwards by remaining salt slots. The skipped queries use at
most 248 ordinary cycles each. The final attached prologue costs 424. -/
theorem admitted (live : Live entry h token (paddedInv entry h token) (n+r+1) (k+1) st s)
    (skip : ∀ d, n < d → d ≤ n+r →
      Digest.select token st.1 (h (SaltWire.index entry h (2^25 - (d+1)))) = none)
    (hit : Digest.select token st.1 (h (SaltWire.index entry h (2^25 - (n+1)))) = some p) :
    ∃ t i c, Runs .sign h s t i c (r+1) ∧ c ≤ 378*(r+1)+424 ∧
      Admitted entry h token n k st.1 p t := by
  induction r generalizing st s with
  | zero =>
    obtain ⟨t,i,c,run,bound,res⟩ := single_blocks (scan live) one_query
    unfold scanned at res
    dsimp only at res
    rw [hit] at res
    obtain ⟨hit,zero⟩ := res
    obtain ⟨plain,pads⟩ := unpad live
    exact ⟨t,i,c,run,bound,s,st.2,plain,pads,hit,zero⟩
  | succ d ih =>
    have left : Live entry h token (paddedInv entry h token) (n+d+1+1) (k+1) st s := live
    obtain ⟨u,i,c,run,bound,res⟩ :=
      single_blocks (left.tscan (records_withMemory _ _ _)) one_query
    have miss := skip (n+d+1) (by omega) le_rfl
    unfold Scanned at res
    dsimp only at res
    rw [miss] at res
    dsimp only at res
    rw [if_neg (by omega)] at res
    obtain ⟨t,j,e,tail,le,done⟩ := ih res (fun x lo hi => skip x lo (by omega)) hit
    have all := LeafAll.join run tail
    change Runs .sign h s t (i+j) (c+e) (1+(d+1)) at all
    rw [Nat.add_comm 1 (d+1)] at all
    change c ≤ 378 at bound
    exact ⟨t,_,_,all,by omega,done⟩

#print axioms admitted
end Alias29.U2752.Signer.Scan.PathWire
