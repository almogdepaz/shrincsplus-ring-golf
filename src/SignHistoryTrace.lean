import SignGateTrace
import SignImagePlan2752
import SignHistoryPath

/-! A traced scan through the history decision, including the jump
on a token match. A blocked answer may pay for the coordinate call
without consuming a paid slot. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
open DigestGate (ticks nextPC)
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index

variable {entry s t : MachineState} {h : Hash} {n k : Nat}
  {mark : Mark} {st : St} {inv : Invariant}

/-- A skipped salt either exhausts the counter or returns to the scan
with the tape extended. An admitted place supplies the paid arguments. -/
def Scanned (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s t : MachineState) : Prop :=
  let i := 2^25 - (n+1)
  let a := h (SaltWire.index entry h i)
  match Digest.select mark st.1 a with
  | none =>
    if n = 0 then t.pc = 0x136c else
      Live entry h mark inv n (k+1) (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) t
  | some place => Paying s t i a place

/-- The skipped and paid paths share the same one-query trace.
At the last salt a skipped answer stops just before the failure tail. -/
theorem Live.tscan (l : Live entry h mark inv (n+1) (k+1) st s) (record : Records inv) :
    TFixed image h (Scanned entry h mark inv n k st s)
      s [SaltWire.index entry h (2^25 - (n+1))] 1 248 := by
  let i := 2^25 - (n+1)
  let a := h (SaltWire.index entry h i)
  have upper := l.fuel.2
  have cap := Plan.ticks_le a
  have beginRun := l.ready.tsegment l.target
  refine ((beginRun.bind (tr' := []) (b' := 0) (o' := 145) ?_).weaken le_rfl ?_)
  · rintro t ⟨pc,f,mem⟩
    cases picked : pick mark a with
    | none =>
      have miss : Digest.select mark st.1 a = none := by rw [Digest.select, picked]
      have loc : t.pc = 0x1364 := by rw [pc, nextPC, picked]; rfl
      have run := l.ready.skip (by omega) loc f
      refine (TFixed.steps run (.next ?_)).weaken le_rfl (by decide)
      unfold Scanned
      dsimp only
      rw [miss]
      dsimp only
      split
      · exact if_neg (by omega)
      · exact l.more (by omega) f
    | some place =>
      have loc : t.pc = 0x1360 := by rw [pc, nextPC, picked]; rfl
      obtain ⟨j,c,u,run,_,hc,out⟩ :=
        l.history record picked (t := t.setPC 0x1378) rfl (f.setPC _) mem
      have visit := (jump loc).trans run
      rcases out with ⟨miss,dest,adv⟩|⟨hit,paid⟩
      · have ix : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
          rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
        have tail := restore_steps dest (Nat.sub_le _ _) ix
          ((adv.keep _ (by decide)).trans l.ready.limit)
        refine (TFixed.steps (visit.trans tail) (.next ?_)).weaken le_rfl (by omega)
        unfold Scanned
        dsimp only
        rw [miss]
        dsimp only
        split
        · exact if_neg (by omega)
        · exact l.markedNext (by omega) ix adv.keep adv.outside
      · refine (TFixed.steps visit (.next ?_)).weaken le_rfl (by omega)
        unfold Scanned
        dsimp only
        rw [hit]
        exact paid
  · change 101 + ticks a + 145 ≤ 248
    omega

#print axioms Live.tscan
end Alias29.U2752.Signer.Scan


namespace Alias29.U2752.Signer.Plan
open ShrincsGolf Alias29.U2752.SignLoop
set_option autoImplicit false

/-- Include the coordinates, bitmap decision and the reload on a
blocked mark in each scan. This leaves the same two spare cycles
for the prefix as in the price of the unmarked route. -/
def withHistory (finish attB attO : Nat) : Plan :=
  let p := plan finish attB attO
  { p with ordinary := { p.ordinary with scan := 250 } }

theorem history_fits (finish attB attO : Nat) :
    248 + 2 ≤ (withHistory finish attB attO).ordinary.scan ∧
    1 ≤ (withHistory finish attB attO).blocks.scan := ⟨le_rfl,le_rfl⟩

theorem extra (finish attB attO n k : Nat) :
    (withHistory finish attB attO).cycles n k =
      (plan finish attB attO).cycles n k + 130 * n := by
  unfold Plan.cycles Prices.total Prices.rest withHistory plan
  dsimp only
  omega

/-- Even if every scan uses the marked route, the cycle limit still
has room under the same hypotheses on setup and paid attempt prices. -/
theorem history_room {finish attB attO : Nat} (hf : finish ≤ Cycles.onceAux)
    (hb : attB ≤ Cycles.attempt) (ho : attO ≤ Cycles.attemptAux) :
    (withHistory finish attB attO).cycles (2^25) 26 ≤ 63829990818 ∧
      (withHistory finish attB attO).cycles (2^25) 26 < CYCLE_LIMIT := by
  have le := cycles_mono finish attB attO (2^25) 26 hb ho
  rw [(reference_limits hf).2.1] at le
  rw [extra]
  exact ⟨by omega, lt_of_le_of_lt (Nat.add_le_add_right le _) (by decide)⟩

#print axioms history_room
end Alias29.U2752.Signer.Plan
