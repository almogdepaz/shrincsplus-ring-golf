import SignImageAgree
import SignHistoryPath

/-! Discharge the history-filter hypothesis of select_route using the
actual coordinates call, bitmap loads and retry path. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {st : St} {n k : Nat}

/-- The paid join point retains the originating live state, index and
answer, the successful selection and the actual arguments at 0x13c0. -/
def AtPaid (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (p : Place) (u : MachineState) : Prop :=
  ∃ (n k : Nat) (st : St) (s : MachineState),
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    Live entry h mark inv (n+1) (k+1) st s ∧ 0 < n ∧
      Digest.select mark st.1 a = some p ∧ Paying s u i a p

/-- M1. Both branches after the jump are query-free. On a blocked
place the seven-instruction restore re-enters the next live scan. -/
theorem history_filter (record : Records inv) :
    HistoryFilter entry h mark inv (AtPaid entry h mark inv) := by
  intro n k st s l hn a p picked t pc f mem
  obtain ⟨j, d, u, run, _, _, out⟩ := l.history record picked pc f mem
  rcases out with ⟨miss, dest, adv⟩ | ⟨hit, paid⟩
  · refine ⟨fun _ => ?_, fun clear => ?_⟩
    · have upper := l.fuel.2
      have ix : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
        rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
      have tail := restore_steps dest (Nat.sub_le _ _) ix
        ((adv.keep _ (by decide)).trans l.ready.limit)
      exact ⟨d + 7 + 0, .steps (run.trans tail)
        (.next (l.markedNext hn ix adv.keep adv.outside))⟩
    · simp [Digest.select, picked, clear] at miss
  · refine ⟨fun blocked => ?_, fun _ => ?_⟩
    · simp [Digest.select, picked, blocked] at hit
    · exact ⟨d + 0, .steps run (.next ⟨n, k, st, s, l, hn, hit, paid⟩)⟩

/-- The concrete bitmap invariant gives the one-query route directly. -/
theorem Live.select_recorded (l : Live entry h mark recorded (n+1) (k+1) st s) (hn : 0 < n) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    (Digest.select mark st.1 a = none →
      TPiece image h (Live entry h mark recorded n (k+1) (stored st n a)) s
        [SaltWire.index entry h (2^25 - (n+1))] 1) ∧
    (∀ p, Digest.select mark st.1 a = some p →
      TPiece image h (AtPaid entry h mark recorded p) s
        [SaltWire.index entry h (2^25 - (n+1))] 1) :=
  select_route l hn (history_filter records_recorded)

#print axioms history_filter
#print axioms Live.select_recorded
end Alias29.U2752.Signer.Scan
