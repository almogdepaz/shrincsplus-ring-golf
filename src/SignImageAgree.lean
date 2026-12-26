import SignGateTrace

/-!
# The 2,752 signer's scan agrees with the digest selection (item 1i)

Statement.

* `TFixed.mono`: a traced segment to `post` is one to any weaker `post'`.
* `scan_agrees`: from `Ready entry h i s` and `TargetReady s mark`, the scan is a traced segment
  with exactly one query, `SaltWire.index entry h i`, one block and `101 + ticks a` cycles
  (`a` its answer), ending at a state `t` with `Frame s t` and the reply memory, at `0x1364`
  (the counter increment, a skip) when `pick mark a = none` and at `0x1360` (the jump to the
  history check) when `pick mark a = some p`. So the image tests exactly `Digest.pick mark`.
* `HistoryFilter entry h mark inv coord` is the history check after the jump (obligation M1 of
  docs, not proved here): from a live state, for a picked place `p` and the state `t` at
  `0x1378` after the scan, a place blocked by the failure history (`Digest.blocked st.1 p`)
  reaches the next live state (`Live … n (k+1)` with the answer stored in the tape) with no
  query, and an unblocked one reaches `coord p` with no query.
* `select_route`: given `HistoryFilter`, from `Live … (n+1) (k+1) st s` with `0 < n`, the
  machine reaches the next live state with trace `[SaltWire.index entry h (2^25 - (n+1))]` and one block
  when `Digest.select mark st.1 a = none`, and reaches `coord p` with the same trace and one
  block when `Digest.select mark st.1 a = some p`. This is `SignerSpec.run_eq` for this image,
  modulo M1 and the coordinates routine (which `coord` stands for).

What is tied to the image: the scan facts from `SignGateRoute`, `SignGateBranch`,
`SignGatePaid` (main). M1 and the coordinates routine at 0x1564 are hypotheses.
-/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
open DigestGate (ticks nextPC)
set_option autoImplicit false

variable {im : Image} {h : Hash} {post post' : MachineState → Prop} {s : MachineState}
  {tr : List Query} {b o : Nat}

theorem TFixed.mono (run : TFixed im h post s tr b o) (w : ∀ t, post t → post' t) :
    TFixed im h post' s tr b o := by
  induction run with
  | next hp => exact .next (w _ hp)
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

variable {entry t : MachineState} {i : Nat} {mark : Mark}

theorem scan_agrees (r : Ready entry h i s) (target : TargetReady s mark) :
    let a := h (SaltWire.index entry h i)
    TFixed image h (fun t => Frame s t ∧ (∀ p, t.getMem p = (reply s a).getMem p) ∧
        (pick mark a = none → t.pc = 0x1364) ∧ (∀ q, pick mark a = some q → t.pc = 0x1360))
      s [SaltWire.index entry h i] 1 (101 + ticks a) := by
  intro a
  refine (r.tsegment target).mono ?_
  rintro t ⟨pc, f, mem⟩
  refine ⟨f, mem, fun none' => ?_, fun q some' => ?_⟩
  · rw [pc, nextPC, none']; rfl
  · rw [pc, nextPC, some']; rfl

/-- The tape after storing the answer of scan `n` (as in `Live.more`). -/
def stored (st : St) (n : Nat) (a : BitVec 256) : St :=
  (st.1, Function.update st.2 (Refresh.pos (2^25) n) a)

/-- M1: the history check after the jump, as a hypothesis. -/
def HistoryFilter (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (coord : Place → MachineState → Prop) : Prop :=
  ∀ n k st s, Live entry h mark inv (n+1) (k+1) st s → 0 < n →
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∀ p, pick mark a = some p → ∀ t : MachineState, t.pc = 0x1378 → Frame s t →
      (∀ q, t.getMem q = (reply s a).getMem q) →
      (Digest.blocked st.1 p →
        ∃ o, TFixed image h (Live entry h mark inv n (k+1) (stored st n a)) t [] 0 o) ∧
      (¬ Digest.blocked st.1 p → ∃ o, TFixed image h (coord p) t [] 0 o)

theorem select_route {inv : Invariant} {coord : Place → MachineState → Prop} {n k : Nat}
    {st : St} (l : Live entry h mark inv (n+1) (k+1) st s) (hn : 0 < n)
    (M1 : HistoryFilter entry h mark inv coord) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    (Digest.select mark st.1 a = none →
      TPiece image h (Live entry h mark inv n (k+1) (stored st n a)) s
        [SaltWire.index entry h (2^25 - (n+1))] 1) ∧
    (∀ p, Digest.select mark st.1 a = some p →
      TPiece image h (coord p) s [SaltWire.index entry h (2^25 - (n+1))] 1) := by
  intro a
  have upper := l.fuel.2
  have live : 2^25 - (n+1) < 2^25 := by omega
  have scan : TPiece image h _ s _ 1 := ⟨_, scan_agrees l.ready l.target⟩
  have jumpTo : ∀ t : MachineState, t.pc = 0x1360 → Frame s t →
      (∀ q, t.getMem q = (reply s a).getMem q) →
      ∀ (P : MachineState → Prop), (∃ o, TFixed image h P (t.setPC 0x1378) [] 0 o) →
        TPiece image h P t [] 0 := by
    rintro t pc _ _ P ⟨o, r⟩
    exact ⟨1 + o, .steps (jump pc) r⟩
  refine ⟨fun hsel => ?_, fun p hsel => ?_⟩
  · cases picked : pick mark a with
    | none =>
      have e := scan.bind (final := Live entry h mark inv n (k+1) (stored st n a))
        (tr' := []) (b' := 0) fun t ⟨f, _, isNone, _⟩ =>
          ⟨2 + 0, .steps (l.ready.skip live (isNone picked) f) (.next (l.more hn f))⟩
      simpa using e
    | some p =>
      have hb : Digest.blocked st.1 p := by
        unfold Digest.select at hsel
        rw [picked] at hsel
        by_contra nb
        simp [nb] at hsel
      have e := scan.bind (final := Live entry h mark inv n (k+1) (stored st n a))
        (tr' := []) (b' := 0) fun t ⟨f, mem, _, isSome⟩ =>
          jumpTo t (isSome p picked) f mem _
            ((M1 n k st s l hn p picked (t.setPC 0x1378) rfl (f.setPC _) mem).1 hb)
      simpa using e
  · have picked : pick mark a = some p ∧ ¬ Digest.blocked st.1 p := by
      unfold Digest.select at hsel
      cases pk : pick mark a with
      | none => rw [pk] at hsel; cases hsel
      | some q =>
        rw [pk] at hsel
        by_cases bq : Digest.blocked st.1 q
        · simp [bq] at hsel
        · simp only [bq, if_false, Option.some.injEq] at hsel
          subst hsel
          exact ⟨rfl, bq⟩
    have e := scan.bind (final := coord p) (tr' := []) (b' := 0) fun t ⟨f, mem, _, isSome⟩ =>
      jumpTo t (isSome p picked.1) f mem _
        ((M1 n k st s l hn p picked.1 (t.setPC 0x1378) rfl (f.setPC _) mem).2 picked.2)
    simpa using e

#print axioms TFixed.mono
#print axioms scan_agrees
#print axioms select_route
end Alias29.U2752.Signer.Scan
