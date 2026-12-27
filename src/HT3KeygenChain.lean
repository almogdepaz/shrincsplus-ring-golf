import HT3KeygenRound
import HT3MarksLeaf

/-! Connect the keygen chain steps to the ideal list of nodes.
Each completed endpoint supplies operands for later chains. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark
open Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

variable {s t u : MachineState} {f d k n X : Nat} {x : Node} {es : List Node} {h : Hash}

private def Final (s : MachineState) (d : Nat) (xs : List Node) :=
  xs ≠ [] ∧ End s d (xs.getLastD 0)

private theorem prepend {xs : List Node} (endAt : Final s d xs) : Final s d (x :: xs) := by
  cases xs with
  | nil => exact (endAt.1 rfl).elim
  | cons y ys => exact ⟨by simp,endAt.2⟩

private theorem suffix (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    ∃ t c, Runs .keygen h s t (Fold.total (price d) k n + 10) c n ∧
      Final t d (evalWithAnswerFn h (Top.chain f d es k n x)) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,st,last⟩ := terminal a hf hd
    rw [Top.chain,evalWithAnswerFn_pure]
    exact ⟨t,_,LeafAll.steps st,by simp,last⟩
  | succ n ih =>
    obtain ⟨u,_,su,next⟩ := round a hf hd (by omega) h
    obtain ⟨t,_,ut,tail⟩ := ih next (by omega)
    have run := LeafAll.join su ut
    rw [← Nat.add_assoc,Nat.add_comm 1 n] at run
    refine ⟨t,_,run,?_⟩
    simp only [Top.chain,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact prepend tail

private theorem prices : ∀ i : Fin 22, Fold.total (price i.val) 0 (LeafMark.last i.val) + 10 =
    (chainPrice .keygen i).1 := by
  decide +kernel

/-- Identify the endpoint at the very state already used in the
generic instruction, cycle and block count. -/
theorem from_table (q : LeafAll.Chain .keygen h s u f n d t)
    (hd : d < 22) (a : Inputs s f n X) (ends : Ends s d es) :
    End u d ((evalWithAnswerFn h
      (Top.chain f d es 0 (Top.width d - 1) (startOf (coefsOf n X) f d))).getLastD 0) := by
  have ready : Active t f d 0 es (startOf (coefsOf n X) f d) :=
    ⟨q.ready,a.context_mode q hd ends,a.initial_mode q hd⟩
  obtain ⟨v,_,run,last⟩ := suffix ready a.bound hd h (Nat.zero_add _)
  have cost : Fold.total (price d) 0 (LeafMark.last d) + 10 = LeafAll.instr .keygen d := by
    rw [LeafAll.instr,dif_pos hd]
    exact prices ⟨d,hd⟩
  rw [cost] at run
  have eq : v = u := congrArg Execution.state ((run 0).symm.trans (q.body 0))
  subst v
  rw [← Signer.HT3Disclose.last_eq]
  exact last.2

theorem chains {count : Nat} (path : LeafAll.Via .keygen h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    let ys := evalWithAnswerFn h (Top.chains f (coefsOf n X) count d es)
    Ends t 22 (es ++ Top.endpoints ys) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count
    change Ends u 22 (es ++ [])
    rwa [List.append_nil]
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have endpoint := from_table q hd a ends
      have tail := ih (show d+1+count = 22 by omega)
        (a.next_mode q hd) (ends.extend_mode q hd endpoint)
      simp only [Top.chains,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      dsimp only at tail
      rw [List.append_assoc] at tail
      exact tail

#print axioms from_table
#print axioms chains
end Alias29.U2752.Keygen.HT3Triple
