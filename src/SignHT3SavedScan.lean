import SignHT3SavedPaid
import SignHistoryTrace
import EvaluatedHashStep
import StepsVerificationPaths

/-! Count digest calls, including all skipped salts, on the way from
the successful tree branch to the first HT2 entry. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.Contest Alias29.SignRetry OracleComp
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s : MachineState} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {h : Hash} {n k r : ℕ} {st : St}

/-- A traced path charges the actual block sum even if its budget has
been weakened. Each HASH adds one instruction to the ordinary bound. -/
theorem priced {im : Image} {post : MachineState → Prop} {tr : List Query} {b o : ℕ}
    (path : TFixed im h post s tr b o) :
    ∃ u j c, post u ∧ j ≤ o + tr.length ∧ c ≤ o + 130 * (tr.map Query.blocks).sum ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + j) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel u)).charge c (tr.map Query.blocks).sum := by
  induction path with
  | @next s done =>
    exact ⟨s, 0, 0, done, le_rfl, le_rfl, by intro fuel; simp⟩
  | @steps s t j c tr b o step _ ih =>
    obtain ⟨u, i, d, done, bound, cost, run⟩ := ih
    have := step.le_cycles
    refine ⟨u, i+j, c+d, done, by omega, by omega, fun fuel => ?_⟩
    rw [← Nat.add_assoc, step.execute, evalWithAnswerFn_map, run, charge_charge, Nat.zero_add]
  | @hash s q tr b o op _ ih =>
    obtain ⟨u, i, d, done, bound, cost, run⟩ := ih
    refine ⟨u, i+1, 130*q.blocks+d, done, by rw [List.length_cons]; omega,
      by rw [List.map_cons, List.sum_cons]; omega, fun fuel => ?_⟩
    have call := evaluated_hash_step h (fuel + i) op.op op.mode op.valid
    rw [op.input] at call
    rw [← Nat.add_assoc, call, run, charge_charge, List.map_cons, List.sum_cons]
    rfl
  | weaken _ _ _ ih =>
    obtain ⟨u, i, c, done, bound, cost, run⟩ := ih
    exact ⟨u, i, c, done, by omega, by omega, run⟩

private theorem scan {q : Node × Node}
    (live : Live entry h (TopTokens.mark q) (withMemory entry h (projection tree q))
      (n+1) (k+1) st s) :
    ∃ d j c, Scanned entry h (TopTokens.mark q) (withMemory entry h (projection tree q))
        n k st s d ∧ j ≤ 249 ∧ c ≤ 378 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel d)).charge c 1 := by
  obtain ⟨d, j, c, out, lim, cost, run⟩ := priced (live.tscan (records_withMemory _ _ _))
  have one : (SaltWire.index entry h (2^25 - (n+1))).blocks = 1 := by
    unfold SaltWire.index
    rfl
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one] at cost run
  exact ⟨d, j, c, out, lim, cost, run⟩

/-- The scan issuing this query still contains the original records,
the tables and the stored quotient pairs after all earlier skips. -/
def Admitted (entry tree v : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n k : ℕ) (fs : Loop.History Place) (p : Place) : Prop :=
  let q := S.pair t.out
  ∃ old tape, Live entry h (TopTokens.mark q) (withMemory entry h (projection tree q))
      (n+1) (k+1) (fs, tape) old ∧
    Paid entry tree old v S t h n k (h (SaltWire.index entry h (2^25 - (n+1)))) p

theorem Roots.admitted (roots : Roots tree (S.chosen t.out))
    (live : Live entry h (TopTokens.mark (S.pair t.out))
      (withMemory entry h (projection tree (S.pair t.out))) (n+r+1) (k+1) st s)
    (skip : ∀ d, n < d → d ≤ n+r →
      Digest.select (TopTokens.mark (S.pair t.out)) st.1
        (h (SaltWire.index entry h (2^25 - (d+1)))) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) st.1
      (h (SaltWire.index entry h (2^25 - (n+1)))) = some p) :
    ∃ v j c, Admitted entry tree v S t h n k st.1 p ∧
      j ≤ 249*(r+1)+5833 ∧ c ≤ 378*(r+1)+6058 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+1) := by
  induction r generalizing st s with
  | zero =>
    obtain ⟨d, i, b, out, hi, hb, run⟩ := scan live
    unfold Scanned at out
    dsimp only at out
    rw [hit] at out
    obtain ⟨v, j, c, _, hj, hc, done, path⟩ := roots.paid live hit (d := d) out
    refine ⟨v, j+i, b+c, ⟨s, st.2, live, done⟩, by omega, by omega, fun fuel => ?_⟩
    rw [← Nat.add_assoc, run, path, evalWithAnswerFn_map, charge_charge]
  | succ r ih =>
    obtain ⟨d, i, b, out, hi, hb, run⟩ := scan live
    have miss := skip (n+(r+1)) (by omega) le_rfl
    unfold Scanned at out
    dsimp only at out
    rw [miss] at out
    dsimp only at out
    rw [if_neg (by omega)] at out
    obtain ⟨v, j, c, done, hj, hc, path⟩ :=
      ih out (fun x lo up => skip x lo (by omega)) hit
    refine ⟨v, j+i, b+c, done, by omega, by omega, fun fuel => ?_⟩
    rw [← Nat.add_assoc, run, path, charge_charge, Nat.add_comm 1 (r+1)]

/-- Start with the original records and loader frame at the successful
top-tree branch. Count the seed, all skipped digests and the admitted
digest, stopping at HT2 before its first instruction. -/
theorem Roots.first {input : ShrincsGolf.Input images2752.sizes .sign}
    (roots : Roots tree (S.chosen t.out)) (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState images2752 .sign input).getMem a)
    (limit : r < 2^25)
    (skip : ∀ i, i < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h i)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h r)) = some p) :
    let z := initialState images2752 .sign input
    ∃ v j c, Admitted z tree v S t h (2^25 - (r+1)) 25 [] p ∧
      j ≤ 61340 + 249*(r+1) ∧ c ≤ 61712 + 378*(r+1) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+2) := by
  obtain ⟨s, i, b, hi, hb, live, run⟩ := roots.start state frame h
  have slots : 2^25 - (r+1) + r + 1 = 2^25 := by omega
  have path := roots.admitted (n := 2^25 - (r+1)) (r := r) (k := 25) (s := s)
    (entry := initialState images2752 .sign input) (h := h) (p := p) (st := ([], fun _ => 0))
    (by rw [slots]; exact live)
    (fun d lo up => skip _ (by omega))
    (by rw [show 2^25 - (2^25 - (r+1) + 1) = r by omega]; exact hit)
  obtain ⟨v, j, c, done, hj, hc, through⟩ := path
  exact ⟨v, j+i, b+c, done, by omega, by omega, fun fuel => by
    rw [← Nat.add_assoc, run, through, charge_charge, Nat.add_comm 1 (r+1)]⟩

#print axioms priced
#print axioms Roots.admitted
#print axioms Roots.first
end Alias29.U2752.Signer.Scan.HT3.Opening
