import SignOwnerOfferClose

/-! Compose finite first-pass segments between owner offers. A segment
may be a menu or combine call, a pure control path, or a handoff into
the verified second-pass scan. Resumption after an offer may choose
a new finite length as the offer credit has already decreased. -/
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
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {entry tree old d s t u : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b budget work left rank : Nat} {h : Tree}
  {I : MachineState → Nat → Nat → Prop}

theorem Transfer.refl (s : MachineState) : Transfer s s :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Transfer.of_seek (keep : TopSeek.Kept s t) : Transfer s t :=
  ⟨keep.regs _ (by decide),keep.regs _ (by decide),congrFun keep.mem _,
    congrFun keep.mem _,fun _ _ => congrFun keep.mem _⟩

theorem Transfer.trans (a : Transfer s t) (b : Transfer t u) : Transfer s u :=
  ⟨b.base.trans a.base,b.ctrl.trans a.ctrl,b.link.trans a.link,
    b.credits.trans a.credits,fun x hx => (b.frame x hx).trans (a.frame x hx)⟩

theorem Transfer.symm (a : Transfer s t) : Transfer t s :=
  ⟨a.base.symm,a.ctrl.symm,a.link.symm,a.credits.symm,fun x hx => (a.frame x hx).symm⟩

theorem Context.move (a : Context entry tree mark old d p n b s) (f : Transfer s t) :
    Context entry tree mark old d p n b t :=
  ⟨a.toSaved.move f.frame (f.base.trans a.base),
    a.data.move (fun x hx => f.frame x (.inr (.inr (.inl hx)))),
    f.ctrl.trans a.control.ctrl,f.link.trans a.control.link⟩

/-- Keep the particular endpoint of a fixed-answer execution. A closed
execution has no further obligation. -/
private theorem endpoint {post : MachineState → Prop} {k : Nat}
    (r : FixedSegment image q post s work k) :
    FixedSegment image q (fun _ => False) s work k ∨
    ∃ t, post t ∧ FixedSegment image q (Eq t) s work k := by
  induction r with
  | next hp => exact .inr ⟨_,hp,.next rfl⟩
  | closed run => exact .inl (.closed run)
  | steps run _ ih =>
    rcases ih with endRun|⟨t,out,next⟩
    · exact .inl (.steps run endRun)
    · exact .inr ⟨t,out,.steps run next⟩
  | hash op mode valid _ ih =>
    rcases ih with endRun|⟨t,out,next⟩
    · exact .inl (.hash op mode valid endRun)
    · exact .inr ⟨t,out,.hash op mode valid next⟩
  | weaken _ hb ho ih =>
    rcases ih with endRun|⟨t,out,next⟩
    · exact .inl (.weaken endRun hb ho)
    · exact .inr ⟨t,out,.weaken next hb ho⟩

def Active (h : Tree) (I : MachineState → Nat → Nat → Prop)
    (s : MachineState) (budget : Nat) :=
  (∃ rank, I s budget rank) ∨ Batch.Ready h s

/-- The rank only measures first-pass segments between offers. A free
segment may decrease rank without consuming any HASH allowance. -/
inductive Checkpoint (q : Hash) (h : Tree) (I : MachineState → Nat → Nat → Prop)
    (s t : MachineState) (left rank : Nat) : Prop where
  | found (out : Frontier q h (Active h I) s t left)
  | scan (keep : Transfer s t) (ready : Batch.Ready h t)
  | next {smaller : Nat} (keep : Transfer s t) (go : I t left smaller) (lt : smaller < rank)

theorem Checkpoint.miss (keep : Transfer s t) (pc : t.pc = h.pc 55) :
    Checkpoint q h I s t left rank := by
  have ne : t.pc ≠ h.base := by rw [pc]; cases h <;> decide
  exact .found ⟨keep,.inl pc,fun eq => (ne eq).elim,fun eq => (ne eq).elim⟩

theorem Checkpoint.offer (keep : Transfer s t) (pc : t.pc = h.base)
    (valid : count t ≠ 0 → Pair (regs t))
    (resume : count t ≠ 0 → ∀ u, Callback.Done h t u (q (query t)) →
      Callback.Resume h t u → Active h I u left) :
    Checkpoint q h I s t left rank :=
  .found ⟨keep,.inr pc,fun _ => valid,fun _ => resume⟩

def Progress (q : Hash) (h : Tree) (I : MachineState → Nat → Nat → Prop)
    (entry tree : MachineState) (mark : Mark) (old d : MachineState)
    (p : Place) (n b : Nat) :=
  ∀ s budget rank, I s budget rank → Context entry tree mark old d p n b s →
    ∃ work, work ≤ budget ∧ Piece image q
      (fun t => ∃ left, work + left ≤ budget ∧ Checkpoint q h I s t left rank) s work

private def Reaches (q : Hash) (h : Tree) (I : MachineState → Nat → Nat → Prop)
    (s : MachineState) (budget : Nat) :=
  ∃ work, work ≤ budget ∧ Piece image q
    (fun t => ∃ left, work + left ≤ budget ∧ Frontier q h (Active h I) s t left) s work

private theorem Reaches.prepend (run : Piece image q (Eq t) s work)
    (keep : Transfer s t) (fits : work + left ≤ budget)
    (tail : Reaches q h I t left) : Reaches q h I s budget := by
  obtain ⟨cost,le,next⟩ := tail
  refine ⟨work+cost,by omega,run.bind ?_⟩
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 0) next ?_
  rintro u ⟨l,price,f⟩
  exact ⟨0,.next ⟨l,by omega,keep.trans f.toTransfer,f.site,f.valid,f.more⟩⟩

private theorem scan (ready : Batch.Ready h s) (ctx : Context entry tree mark old d p n b s) :
    Reaches q h I s budget := by
  obtain ⟨cost,le,run⟩ := batch_search (q := q) s budget ready ctx
  refine ⟨cost,le,PaidSign.Piece.bind (c := 0) run ?_⟩
  rintro t ⟨l,price,f⟩
  exact ⟨0,.next ⟨l,price,f.toTransfer,f.site,f.valid,
    fun a b u done go => .inr (f.more a b u done go)⟩⟩

private theorem traverse (step : Progress q h I entry tree mark old d p n b)
    (start : I s budget rank) (ctx : Context entry tree mark old d p n b s) :
    Reaches q h I s budget := by
  induction rank using Nat.strong_induction_on generalizing s budget with
  | h rank ih =>
    obtain ⟨cost,le,k,r⟩ := step s budget rank start ctx
    rcases endpoint r with closed|⟨t,⟨l,price,res⟩,run⟩
    · refine ⟨cost,le,PaidSign.Piece.bind (c := 0) ⟨k,closed⟩ ?_⟩
      exact fun _ bad => bad.elim
    cases res with
    | found f =>
      have move : Piece image q (Eq t) s cost := ⟨k,run⟩
      refine ⟨cost,le,move.bind (c := 0) ?_⟩
      rintro _ rfl
      exact ⟨0,.next ⟨l,price,f⟩⟩
    | scan keep ready =>
      exact Reaches.prepend ⟨k,run⟩ keep price (scan ready (ctx.move keep))
    | next keep go lt =>
      exact Reaches.prepend ⟨k,run⟩ keep price (ih _ lt go (ctx.move keep))

theorem Progress.search (step : Progress q h I entry tree mark old d p n b) :
    Search q h (Active h I) entry tree mark old d p n b := by
  intro s budget start ctx
  rcases start with ⟨rank,first⟩|second
  · exact traverse step first ctx
  · exact scan second ctx

def site (p : Place) : Tree :=
  match Route.height p with
  | .four => .four
  | .five => .five
  | .six => .six

theorem site_link (p : Place) : (site p).link = (Route.height p).link := by
  unfold site
  cases Route.height p <;> rfl

theorem Progress.run {st : St} (step : Progress q (site p) I entry tree mark old d p n b)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (start : I t budget rank) (ctx : Context entry tree mark old d p n b t) :
    Piece image q (End entry tree mark old d p n b (site p) q st) t (budget + slots t) :=
  loop live (site_link p) step.search (.inl ⟨rank,start⟩) ctx

theorem Plan.of_progress {spent credit limit : Nat} {st : St} {post : MachineState → Prop}
    (step : Progress q (site p) I entry tree mark old d p n b)
    (start : I t budget rank) (fits : spent + (budget + credit) ≤ limit)
    (retry : ∀ u j, j ≤ limit → Path q s u j →
      Route.OwnerRetry entry q mark (memory entry mark) n b st p u → post u)
    (opening : ∀ u v j, j ≤ limit → Path q s u j →
      Issued entry tree mark old d p n b (site p) q v u →
      Callback.status v (q (query v)) = 1 → ¬ Callback.Veto v →
      Callback.Back (site p) u 1 → Children v (regs v) u → Piece image q post u (limit-j)) :
    Plan q entry tree old s d t mark p n b st post spent credit limit :=
  ⟨site p,Active (site p) I,budget,site_link p,step.search,.inl ⟨rank,start⟩,
    fits,retry,opening⟩

#print axioms Context.move
#print axioms Progress.search
#print axioms Progress.run
#print axioms Plan.of_progress
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
