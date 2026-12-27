import SignPadsFirst
import SignVisitRoute

/-! Path padding through all four failure handlers, the paid slot test and
the counter reload. Continuing retries retain the scan data and padding. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index

variable {entry old t u : MachineState} {h : Hash} {token : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}

/-- The paid body supplies these facts at its own failure site, before
the common retry code writes either bitmap or reloads the counter. -/
structure Failure (n k : Nat) (p : Place) (f : Stage) (old t : MachineState) : Prop where
  site : FailureAt t p f
  base : t.getReg .x2 = 0x18d0
  paid : (t.getMem 0x18d8).toNat + k = 26
  index : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x ∨ VisitData.region x → t.getMem x = old.getMem x
  pads : SamePads old t

def retryState (entry : MachineState) (h : Hash) (n : Nat) (st : St)
    (p : Place) (f : Stage) : St :=
  ((p,f)::st.1,Function.update st.2 (Refresh.pos (2^25) n)
    (h (SaltWire.index entry h (2^25 - (n+1)))))

def writeSteps : Stage → Nat
  | .third => 4
  | .second => 5
  | .first | .owner => 0

/-- Ordinary steps until the next scan or the failure branch at 0x136c. -/
def retrySteps (f : Stage) (k : Nat) := writeSteps f + if k = 0 then 3 else 32

private theorem write {fs : Loop.History Place} (miss : Failure n k p f old t)
    (ok : Bitmap.inv fs (Bitmap.mem old)) :
    ∃ u, Steps image t (writeSteps f) (writeSteps f) u ∧ Bitmap.Written fs p f t u := by
  have data := Bitmap.preserve (t := t) ok (fun a ha => miss.keep a (.inr (.inl ha)))
  have site := miss.site
  cases f with
  | third => exact Bitmap.failed3 data site.1 miss.base site.2
  | second => exact Bitmap.failed2 data site.1 miss.base site.2.1 site.2.2
  | owner | first =>
    exact ⟨t,Steps.refl _,site,miss.base,fun _ => rfl,fun _ _ => rfl,Bitmap.update data p _⟩

private theorem pad_frame (miss : Failure n k p f old t)
    {fs : Loop.History Place} (w : Bitmap.Written fs p f t u) : SamePads old u := by
  apply miss.pads.trans
  intro i
  apply w.frame
  unfold Bitmap.Region
  rw [pad_nat]
  omega

private theorem resume_data
    (live : Live entry h token (VisitData.inv entry h token) (n+1) (k+1) st old)
    (zero : ZeroPads old) (miss : Failure n k p f old t)
    (w : Bitmap.Written st.1 p f t u) :
    ResumeData entry h token (paddedInv entry h token) n k (retryState entry h n st p f) u := by
  have kept (x : Word) (hx : RetryWord x) :=
    (w.frame x hx.away).trans (miss.keep x (.inl hx))
  have data := (saved_iff.mp live.tables.1).1.keep kept
  refine ⟨?_,?_,data.message,data.lo,data.hi,?_,?_,?_⟩
  · change ((p,f)::st.1).length + k = 26
    rw [List.length_cons]
    have := live.length
    omega
  · intro i hi
    change Function.update st.2 (Refresh.pos (2^25) n) _ i = _
    by_cases same : i = Refresh.pos (2^25) n
    · rw [same,Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
      exact live.tape i (by omega)
  · intro i hi
    refine Eq.trans ?_ (live.target.table i hi)
    unfold MachineState.getWord32
    rw [kept _ (.inr ?_)]
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [kept _ (.inl (by split <;> decide))]
    exact live.target.tokens x
  · intro m eq
    refine ⟨⟨u,data,w.tables,eq⟩,?_,?_⟩
    · have stable := VisitData.supported entry token
      apply stable.keep _ _ live.tables.2
      intro x hx
      have hr := stable.bounds _ hx
      unfold Retained at hr
      exact (eq x (.inr (by omega))).trans
        ((w.frame x.val (by unfold Bitmap.Region; omega)).trans
          (miss.keep x.val (.inr (.inr hx))))
    · intro i
      refine (eq _ (.inr ?_)).trans ((pad_frame miss w).zero zero i)
      change 4160 ≤ (pad i).toNat
      rw [pad_nat]
      omega

/-- The final slot needs only the PAID test. With another slot, the
counter test decides whether to reject or continue with the updated tape. -/
theorem failed_steps
    (live : Live entry h token (VisitData.inv entry h token) (n+1) (k+1) st old)
    (zero : ZeroPads old) (miss : Failure n k p f old t) :
    ∃ v, Steps image t (retrySteps f k) (retrySteps f k) v ∧
      SamePads old v ∧ ZeroPads v ∧
      if k = 0 ∨ n = 0 then v.pc = 0x136c else
        Live entry h token (paddedInv entry h token) n k (retryState entry h n st p f) v := by
  obtain ⟨u,front,w⟩ := write miss (saved_iff.mp live.tables.1).2
  have paid : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact miss.paid
  have pads := pad_frame miss w
  unfold retrySteps
  by_cases hk : k = 0
  · rw [if_pos hk]
    refine ⟨_,front.trans (slot_steps w.pc w.state),pads,pads.zero zero,?_⟩
    rw [if_pos (.inl hk)]
    exact if_neg (by omega)
  · rw [if_neg hk]
    have index : u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
      rw [w.frame _ (by unfold Bitmap.Region; decide)]
      exact miss.index (by omega)
    have tail := retry_steps w.pc w.state (by omega) (Nat.sub_le _ _) index
    have frame : SamePads old (tested (resumed (atResume u)) (2^25 - n)) :=
      pads.trans fun i => resumed_mem (atResume u) _ (pad i) (.inr (by rw [pad_nat]; omega))
    refine ⟨_,front.trans tail,frame,frame.zero zero,?_⟩
    split
    · exact if_neg (by omega)
    · have bound := live.fuel.2
      exact (resume_data live zero miss w).live w.state (fun _ => rfl) paid index
        ⟨by omega,by omega⟩ (by omega)

/-- The usual paid continuation, with the padded invariant at every
continuing endpoint. The failure exit takes three more ordinary cycles. -/
theorem failed
    (live : Live entry h token (VisitData.inv entry h token) (n+1) (k+1) st old)
    (zero : ZeroPads old) (miss : Failure n k p f old t) :
    FixedSegment image h
      (after entry h token (paddedInv entry h token) n k (.retry (retryState entry h n st p f)))
      t 0 (retrySteps f k + if k = 0 ∨ n = 0 then 3 else 0) := by
  obtain ⟨v,run,_,_,result⟩ := failed_steps live zero miss
  by_cases stop : k = 0 ∨ n = 0
  · rw [if_pos stop] at result ⊢
    refine .steps (o := 3) run ?_
    exact (reject (h := h) result).bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  · rw [if_neg stop] at result ⊢
    exact .steps run (.next result)

/-- Exhausting either counter produces the actual failure result with no
further HASH blocks, and the halt registers leave the path words alone. -/
theorem failed_halt
    (live : Live entry h token (VisitData.inv entry h token) (n+1) (k+1) st old)
    (zero : ZeroPads old) (miss : Failure n k p f old t)
    (stop : k = 0 ∨ n = 0) :
    ∃ v, SamePads old v ∧ ZeroPads v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (retrySteps f k + 3)) t) =
        ⟨.failure,v,retrySteps f k + 3,0⟩ := by
  obtain ⟨v,run,same,pads,result⟩ := failed_steps live zero miss
  rw [if_pos stop] at result
  refine ⟨halt v,same,pads,fun fuel => ?_⟩
  rw [show fuel + (retrySteps f k + 3) = fuel + 3 + retrySteps f k by omega,
    run.execute,evalWithAnswerFn_map,failure result]
  rfl

/-- A continuing retry followed by any number of skips and a new
admission. All digest decisions now use the updated failure history. -/
theorem retry_admitted {r : Nat} {next : Place}
    (live : Live entry h token (VisitData.inv entry h token) (n+r+2) (k+2) st old)
    (zero : ZeroPads old) (miss : Failure (n+r+1) (k+1) p f old t)
    (skip : ∀ d, n < d → d ≤ n+r →
      Digest.select token ((p,f)::st.1) (h (SaltWire.index entry h (2^25 - (d+1)))) = none)
    (hit : Digest.select token ((p,f)::st.1) (h (SaltWire.index entry h (2^25 - (n+1)))) =
      some next) :
    ∃ v i c, Runs .sign h t v i c (r+1) ∧ c ≤ writeSteps f + 32 + (378*(r+1) + 424) ∧
      Admitted entry h token n k ((p,f)::st.1) next v := by
  obtain ⟨u,run,_,_,result⟩ := failed_steps live zero miss
  rw [if_neg (by omega)] at result
  obtain ⟨v,i,c,rest,bound,out⟩ := admitted result skip hit
  have all := LeafAll.join (LeafAll.steps (m := .sign) run) rest
  rw [Nat.zero_add,retrySteps,if_neg (by omega)] at all
  exact ⟨v,_,_,all,by omega,out⟩

#print axioms failed_steps
#print axioms failed
#print axioms failed_halt
#print axioms retry_admitted
end Alias29.U2752.Signer.Scan.PathWire
