import Uniform2752TraceImage
import SignGateTrace

/-!
# A counter-free signing loop, with costs, outcome and trace

Statement. A twin of the `SignLoop.Counter` results (`Bodies.close`, `Run.cost`,
`Run.none_iff`, `BodiesT.trace_end`, `trace_end_calls`) in which the loop counters are not
fixed registers: the caller gives a predicate `live n k x s` (`n` scans and `k` paid slots
left, abstract state `x`), so a counter may sit in memory, as the 2,752 signer's PAID count does.

* `LiveMachine im h p fuel slots step issued st0 entry` (outside any key event, for one hash):
  - `live : ℕ → ℕ → S → MachineState → Prop`;
  - `head`: from `entry` a `Counter.Prefix` reaches `live fuel slots st0` within
    `p.blocks.entry` blocks and `p.ordinary.entry` cycles;
  - `body`: for `n < fuel`, `k < slots` and a `live (n+1) (k+1) x s` state, the visit with
    decision `d = step n k x ()` is a traced segment (`TFixed`) with trace exactly
    `issued n k x`, within budgets that fit `d` (`fitsLive`: a skip within the scan price, a
    retry within scan + attempt, an issue within scan + attempt with one cycle left for its HALT),
    ending at the issuing HALT (`Halt`), at `live n (k+1) y` (skip) or at `live n k y` (retry);
  - `exit`: from a `live n k x s` state with `n = 0` or `k = 0` the machine reaches the rejecting
    HALT (`HaltOne`) with no query and at most `p.ordinary.finish - 1` cycles.
* `LiveMachine.close`: from any `live n k x s` (`n ≤ fuel`, `k ≤ slots`) the machine reaches the
  HALT of `exhausted step n k x` within `p.blocks.rest n k` and `p.ordinary.rest n k`.
* `LiveMachine.cost`: `compressions ≤ p.blocks.total fuel slots` and
  `cycles ≤ p.cycles fuel slots` for the run of `sub.run .sign i` from `initialState`.
* `LiveMachine.none_iff`: with `p.cycles fuel slots < CYCLE_LIMIT`, the run has no output iff
  `exhausted step fuel slots st0 = true`.
* `LiveMachine.trace_end`: from `live n k x s`, the path to that HALT has trace exactly
  `Counter.trace step issued n k x`.
* `LiveMachine.loop_iff`, `LiveMachine.calls`: for the seeded 2,752 loop
  (`step = visitAt J m base fuel h`, `issued = issuedOf`), no output iff the loop gives up, and
  from the first live state the machine trace is `Asked.calls h (loop J m base fuel slots fuel 0 fs)`.

What is tied to an image: nothing; the 2,752 signer has to supply `LiveMachine`.
-/

namespace Alias29.U2752.SignLoop.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open Alias29.SignRetry Alias29.SignRetry.Machine
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignLoop.Counter (Prefix Ends TEnd TPrefix trace HaltOne)
open Alias29.U2752.Signer.Scan (TFixed)
set_option autoImplicit false

variable {S : Type}

/-- Prices of one visit including its own return to the loop. -/
def fitsLive (p : Plan) (b o : Nat) : Decision S → Prop
  | .skip _ => b ≤ p.blocks.scan ∧ o ≤ p.ordinary.scan
  | .retry _ => b ≤ p.blocks.scan + p.blocks.attempt ∧ o ≤ p.ordinary.scan + p.ordinary.attempt
  | .issue => b ≤ p.blocks.scan + p.blocks.attempt ∧ o + 1 ≤ p.ordinary.scan + p.ordinary.attempt

/-- Where a visit ends: the issuing HALT, or the next live state. -/
def boundLive (im : Image) (live : Nat → Nat → S → MachineState → Prop) (n k : Nat) :
    Decision S → MachineState → Prop
  | .issue => Halt im
  | .skip y => live n (k+1) y
  | .retry y => live n k y

structure LiveMachine (im : Image) (h : Hash) (p : Plan) (fuel slots : Nat) (step : Visit S Unit)
    (issued : Nat → Nat → S → List Query) (st0 : S) (entry : MachineState) where
  live : Nat → Nat → S → MachineState → Prop
  head : Prefix im h (live fuel slots st0) entry p.blocks.entry p.ordinary.entry
  body : ∀ n < fuel, ∀ k < slots, ∀ x s, live (n+1) (k+1) x s →
    ∃ b o, fitsLive p b o (step n k x ()) ∧
      TFixed im h (boundLive im live n k (step n k x ())) s (issued n k x) b o
  exit : ∀ n k x s, (n = 0 ∨ k = 0) → live n k x s →
    ∃ o, o + 1 ≤ p.ordinary.finish ∧ TFixed im h (HaltOne im) s [] 0 o

variable {im : Image} {h : Hash} {post : MachineState → Prop} {s : MachineState}
  {tr : List Query} {b o : Nat}

theorem tfixed_tprefix (run : TFixed im h post s tr b o) : TPrefix im h post s tr b o := by
  induction run with
  | next hp => exact .next hp
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

theorem tfixed_finish {fail : Bool} {B O : Nat} (run : TFixed im h post s tr b o)
    (tail : ∀ t, post t → Ends im h fail t B O) : Ends im h fail s (b + B) (o + O) :=
  (tfixed_tprefix run).toPrefix.finish tail

variable {p : Plan} {fuel slots : Nat} {step : Visit S Unit} {issued : Nat → Nat → S → List Query}
  {st0 : S} {entry : MachineState}

theorem exit_ends (M : LiveMachine im h p fuel slots step issued st0 entry) {n k : Nat} {x : S}
    (z : n = 0 ∨ k = 0) (hs : M.live n k x s) : Ends im h true s 0 p.ordinary.finish := by
  obtain ⟨o, ho, run⟩ := M.exit n k x s z hs
  exact (tfixed_finish run fun _ bad => Ends.reject bad).weaken (le_refl _) (by omega)

theorem exhausted_zero (n k : Nat) (x : S) (z : n = 0 ∨ k = 0) :
    exhausted step n k x (fun _ => ()) = true := by
  rcases z with rfl | rfl
  · rfl
  · cases n <;> rfl

theorem LiveMachine.close (M : LiveMachine im h p fuel slots step issued st0 entry) :
    ∀ (n k : Nat), n ≤ fuel → k ≤ slots → ∀ (x : S) (s : MachineState), M.live n k x s →
      Ends im h (exhausted step n k x (fun _ => ())) s (p.blocks.rest n k) (p.ordinary.rest n k)
  | 0, k, _, _, x, s, hs => by
    rw [exhausted_zero 0 k x (Or.inl rfl)]
    exact (exit_ends M (Or.inl rfl) hs).weaken (Nat.zero_le _) (by unfold Prices.rest; omega)
  | n + 1, 0, _, _, x, s, hs => by
    rw [exhausted_zero (n+1) 0 x (Or.inr rfl)]
    exact (exit_ends M (Or.inr rfl) hs).weaken (Nat.zero_le _) (by unfold Prices.rest; omega)
  | n + 1, k + 1, hn, hk, x, s, hs => by
    obtain ⟨b, o, pay, run⟩ := M.body n hn k hk x s hs
    rw [exhausted, Prices.visit, Prices.visit]
    cases d : step n k x () with
    | issue =>
      rw [d] at pay run
      obtain ⟨hb, ho⟩ := pay
      exact (tfixed_finish run fun _ halt => Ends.issue halt).weaken (by omega) (by omega)
    | skip y =>
      rw [d] at pay run
      obtain ⟨hb, ho⟩ := pay
      have blocks := p.blocks.skip n k
      have cost := p.ordinary.skip n k
      exact (tfixed_finish run fun t ht =>
        M.close n (k+1) (by omega) hk y t ht).weaken (by omega) (by omega)
    | retry y =>
      rw [d] at pay run
      obtain ⟨hb, ho⟩ := pay
      exact (tfixed_finish run fun t ht =>
        M.close n k (by omega) (by omega) y t ht).weaken (by omega) (by omega)

theorem LiveMachine.run (M : LiveMachine im h p fuel slots step issued st0 entry) :
    Ends im h (exhausted step fuel slots st0 (fun _ => ())) entry
      (p.blocks.total fuel slots) (p.ordinary.total fuel slots) :=
  M.head.finish fun t ht => M.close fuel slots le_rfl le_rfl st0 t ht

variable {sub : Submission} {i : ShrincsGolf.Input sub.sizes .sign}

theorem LiveMachine.cost (M : LiveMachine (sub.image .sign) h p fuel slots step issued st0
    (initialState sub .sign i)) :
    let e := evalWithAnswerFn h (sub.run .sign i)
    e.compressions ≤ p.blocks.total fuel slots ∧ e.cycles ≤ p.cycles fuel slots := by
  obtain ⟨hb, ho⟩ := M.run.cost.sound CYCLE_LIMIT
  have hc := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at hc
  dsimp only
  rw [sub.run_compressions, sub.run_cycles]
  exact ⟨hb, hc⟩

private theorem rejected {im : Image} {entry : MachineState}
    (path : Path h im False (HaltOne im) entry) : Path h im True (fun _ => False) entry := by
  induction path with
  | next endAt =>
    exact .stop trivial endAt.call (by rw [endAt.mode]; simp)
      (fun _ => by rw [endAt.code]; decide)
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss allow _ | fault allow _ _ _ | stop allow _ _ _ => exact allow.elim

theorem LiveMachine.none_iff (M : LiveMachine (sub.image .sign) h p fuel slots step issued st0
    (initialState sub .sign i)) (room : p.cycles fuel slots < CYCLE_LIMIT) :
    (evalWithAnswerFn h (sub.run .sign i)).output = none ↔
      exhausted step fuel slots st0 (fun _ => ()) = true := by
  have cost := lt_of_le_of_lt M.cost.2 room
  rw [sub.run_cycles] at cost
  have done := fun unfinished => (not_le_of_gt cost)
    (execute_unfinished_steps_le _ h _ _ unfinished)
  have path := M.run.path
  rw [sub.run_output_eq_none_iff]
  cases d : exhausted step fuel slots st0 (fun _ => ()) <;> rw [d] at path
  · have no := (path.sound (P := fun _ => True) (fun _ ok => ⟨ok, trivial⟩) CYCLE_LIMIT).2
    cases e : (evalWithAnswerFn h (execute (sub.image .sign) CYCLE_LIMIT
        (initialState sub .sign i))).exit with
    | success => simp
    | failure => exact (no e).elim
    | unfinished => exact (done e).elim
  · have no := ((rejected path).sound (P := fun _ => False)
      (fun _ bad => bad.elim) CYCLE_LIMIT).1
    exact ⟨fun _ => rfl, fun _ => no⟩

theorem LiveMachine.trace_end (M : LiveMachine im h p fuel slots step issued st0 entry) :
    ∀ (n k : Nat), n ≤ fuel → k ≤ slots → ∀ (x : S) (s : MachineState), M.live n k x s →
      TEnd im h (exhausted step n k x (fun _ => ())) s (trace step issued n k x)
  | 0, k, _, _, x, s, hs => by
    rw [exhausted_zero 0 k x (Or.inl rfl)]
    obtain ⟨o, _, run⟩ := M.exit 0 k x s (Or.inl rfl) hs
    have e := TEnd.of_prefix (tfixed_tprefix run) fun _ bad => TEnd.reject (h := h) bad
    simpa [trace] using e
  | n + 1, 0, _, _, x, s, hs => by
    rw [exhausted_zero (n+1) 0 x (Or.inr rfl)]
    obtain ⟨o, _, run⟩ := M.exit (n+1) 0 x s (Or.inr rfl) hs
    have e := TEnd.of_prefix (tfixed_tprefix run) fun _ bad => TEnd.reject (h := h) bad
    simpa [trace] using e
  | n + 1, k + 1, hn, hk, x, s, hs => by
    obtain ⟨b, o, _, run⟩ := M.body n hn k hk x s hs
    rw [exhausted, trace]
    cases d : step n k x () with
    | issue =>
      rw [d] at run
      have e := TEnd.of_prefix (tr₂ := []) (tfixed_tprefix run) fun _ halt => TEnd.issue halt
      simpa using e
    | skip y =>
      rw [d] at run
      exact TEnd.of_prefix (tfixed_tprefix run) fun t ht =>
        M.trace_end n (k+1) (by omega) hk y t ht
    | retry y =>
      rw [d] at run
      exact TEnd.of_prefix (tfixed_tprefix run) fun t ht =>
        M.trace_end n k (by omega) (by omega) y t ht

/-! ### The seeded 2,752 loop -/

theorem LiveMachine.loop_iff {Pl Out : Type} {J : Uniform2752.Loop.Job Pl Out} {sk : SecretKey}
    {m : Message} {iss : Nat → Nat → Uniform2752.Loop.History Pl → List Query}
    (M : LiveMachine (sub.image .sign) h p fuel slots
      (Uniform2752.Loop.visitAt J m (Alias29.Contest.SaltWire.start (h (Alias29.Contest.SaltWire.seed (initialState sub .sign (sk,m))))) fuel h)
      iss [] (initialState sub .sign (sk,m)))
    (room : p.cycles fuel slots < CYCLE_LIMIT) :
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none ↔
      (evalWithAnswerFn h (Uniform2752.Loop.loop J m (Alias29.Contest.SaltWire.start (h (Alias29.Contest.SaltWire.seed (initialState sub .sign (sk,m)))))
        fuel slots fuel 0 [])).isNone = true :=
  M.none_iff room |>.trans
    (Uniform2752.Loop.gaveUp_iff J m _ fuel slots h fuel 0 [] (Nat.zero_le _)).symm

theorem LiveMachine.calls {Pl Out : Type} {J : Uniform2752.Loop.Job Pl Out} {m : Message}
    {base : Alias29.Contest.SaltWire.Salt} {fs : Uniform2752.Loop.History Pl}
    (M : LiveMachine im h p fuel slots (Uniform2752.Loop.visitAt J m base fuel h)
      (fun n _ fs => Uniform2752.Loop.issuedOf J m base fuel h n fs) fs entry)
    {s : MachineState} (ok : M.live fuel slots fs s) :
    ∃ tr, TEnd im h (exhausted (Uniform2752.Loop.visitAt J m base fuel h) fuel slots fs
        (fun _ => ())) s tr ∧
      tr = Uniform2752.Asked.calls h (Uniform2752.Loop.loop J m base fuel slots fuel 0 fs) := by
  refine ⟨_, M.trace_end fuel slots le_rfl le_rfl fs s ok, ?_⟩
  rw [Uniform2752.Loop.calls_loop J m base fuel slots h fuel 0 fs (Nat.zero_le _), Nat.sub_zero]

#print axioms tfixed_tprefix
#print axioms tfixed_finish
#print axioms exit_ends
#print axioms exhausted_zero
#print axioms LiveMachine.close
#print axioms LiveMachine.run
#print axioms LiveMachine.cost
#print axioms LiveMachine.none_iff
#print axioms LiveMachine.trace_end
#print axioms LiveMachine.loop_iff
#print axioms LiveMachine.calls
end Alias29.U2752.SignLoop.Live
