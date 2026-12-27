import SignOwnerLazyFork
import TopSeekZero

/-! Execute all three continuations after the third owner visit.
The two direct seeks take a fresh right child. A successful insertion
first returns its record to the grandparent, whose range is empty. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {x : Word} {k f z len o : Nat}
variable {A : Word → Prop} {old d v w y : MachineState} {p : Place} {n b : Nat} {q : Hash}
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price
open Owner (OpenNode Fork framePtr)
open Owner.Lazy (source)

structure NextDraw (h : Height) (s t : MachineState) (k : Nat) : Prop where
  steps : Steps image s k k t
  pc : t.pc = h.seek
  regs : RegsPreserved scratch s t
  route :
    (k = 18 ∧ s.pc = h.seek ∧ t.mem = s.mem ∧
      ((s.getReg .x4 = h.parentPtr ∧ t.getReg .x4 = h.secondPtr) ∨
        (s.getReg .x4 = h.parentPtr+64 ∧ t.getReg .x4 = h.thirdPtr+64))) ∨
    (k = 39 ∧ s.pc = loc h.seek 18 ∧ t.getReg .x4 = h.parentPtr+64 ∧
      word t h.grand 24 = 1 ∧ word t h.grand 28 = 0 ∧
      ∀ x, x ≠ h.grand+24 → t.getMem x = s.getMem x)

theorem NextDraw.outside (a : NextDraw h s t k) (x : Word)
    (away : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  rcases a.route with ⟨_,_,mem,_⟩|⟨_,_,_,_,_,keep⟩
  · exact congrFun mem x
  · apply keep
    intro eq
    rw [eq] at away
    cases h <;> revert away <;> decide

theorem ThirdJoined.next (r : ThirdJoined h q s t) {pos : Word} (a : ThirdCall h q pos s)
    (fork : Fork h s) (root : t.getReg .x6 = 0x101040) :
    ∃ u, NextDraw h t u 39 := by
  have parent : field t 20 = h.grand := by
    rw [field,r.node,word,r.inserted.mem _ (by cases h <;> decide)
      (by rw [a.frame]; cases h <;> decide) (by rw [r.dst]; cases h <;> decide)
      (by intro i hi; omega)]
    exact a.data.parent
  have step : word t h.grand 24 = 0 := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
      r.inserted.mem _ (by cases h <;> decide) (by rw [a.frame]; cases h <;> decide)
        (by rw [r.dst]; cases h <;> decide) (by intro i hi; omega),fork.step]
    rfl
  have start : word t (t.getReg .x4) 0 = h.parentRecord := by
    have saved := r.inserted.startEq
    rw [TopHash.start,TopHash.start,a.frame] at saved
    rw [← first_eq]
    exact saved.trans ((first_eq _ _).trans a.data.start)
  obtain ⟨u,up,pc,c⟩ := h.site.shared.zero_draw r.pc r.pass parent step
    (by rw [r.node]; exact h.parentSpan) h.grandSpan
    (by rw [r.node]; cases h <;> unfold Span <;> decide)
    (by rw [start]; cases h <;> unfold Span <;> decide)
  have room : OpenNode u h.grand h.parentPtr := by
    apply fork.outer.keep
    intro d le
    have bounds : 0x2060 ≤ h.grand.toNat ∧ h.grand.toNat+24 < h.parentPtr.toNat ∧
        h.parentPtr.toNat < h.parentRecord.toNat ∧ h.parentRecord.toNat < 2^64 :=
      by cases h <;> decide
    have val : (h.grand+d).toNat = h.grand.toNat+d.toNat := BitVec.toNat_add_of_lt (by omega)
    have ne : h.grand+d ≠ h.grand+24 := by
      rw [ne_eq,BitVec.add_right_inj]
      rintro rfl
      exact absurd le (by decide)
    rw [c.keep _ ne]
    exact r.inserted.mem _ (.inr (by omega))
      (by rw [a.frame]; intro e; rw [e] at val; omega)
      (by rw [r.dst]; omega) (by intro i hi; omega)
  obtain ⟨y,down,seek,node,keep⟩ :=
    choose_fresh (j := parentIndex h / 2) (i := 1) (dest := h.parentPtr+64)
      room pc c.frame ((c.regs _ (by decide)).trans root) c.mode
      (by rw [c.step]; rfl) c.cursor (by cases h <;> decide) (by cases h <;> rfl)
      (by cases h <;> rfl) (by cases h <;> rfl)
  refine ⟨y,up.trans down,seek,c.regs.trans keep.regs (fun _ h => h) (fun _ h => h),
    .inr ⟨rfl,r.pc,node,?_,?_,fun x hx => (congrFun keep.mem x).trans (c.keep x hx)⟩⟩
  · rw [word,MachineState.getMem,keep.mem]; exact c.step
  · rw [word,MachineState.getMem,keep.mem]; exact c.cursor

theorem ThirdFinished.draw (a : ThirdFinished A old d p n b q s v t u) :
    ∃ y k, NextDraw (height p) u y k := by
  rcases a.outcome with ⟨o,c,pc⟩|⟨_,c,call,_,out⟩
  · obtain ⟨y,steps,here,ptr,keep⟩ := c.next_tip pc
    refine ⟨y,18,steps,here,keep.regs,.inl ⟨rfl,pc,keep.mem,?_⟩⟩
    have old := c.decision.parent
    by_cases again : o = 0
    · rw [thirdParent,if_pos again] at old
      rw [nextTip,if_pos again] at ptr
      exact .inl ⟨old,ptr⟩
    · rw [thirdParent,if_neg again] at old
      rw [nextTip,if_neg again] at ptr
      exact .inr ⟨old,ptr⟩
  · obtain ⟨y,next⟩ := out.next call (c.nodes.1 rfl) a.root
    exact ⟨_,_,next⟩

structure AfterThird (A : Word → Prop) (old d : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t u y : MachineState) (k : Nat) : Prop
    extends ThirdState A old d p n b v y where
  before : ThirdFinished A old d p n b q s v t u
  next : NextDraw (Route.height p) u y k

theorem ThirdFinished.next (a : ThirdFinished A old d p n b q s v t u)
    (support : ∀ x, A x → Retained x) :
    ∃ y k, AfterThird A old d p n b q s v t u y k := by
  obtain ⟨y,k,next⟩ := a.draw
  have frame := WalkFrame.outside support next.regs next.outside
  have saved := a.toSaved.move frame.frame (frame.base.trans a.base)
  refine ⟨y,k,⟨saved,a.walkFrame.trans frame,
    a.owner_inputs.trans (fun x hx => next.outside x (by omega)),
    (next.outside _ (by decide)).trans a.cursor,?_,(next.regs _ (by decide)).trans a.root,
    (next.regs _ (by decide)).trans a.pass,(next.regs _ (by decide)).trans a.radix⟩,a,next⟩
  intro i pos lim j hj
  have count : (height p).count ≤ 64 := by cases height p <;> decide
  refine (next.outside _ (.inl ?_)).trans (a.remaining i pos lim j hj)
  rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
    (show 0x80000 + 64*(128*i+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem AfterThird.path (a : AfterThird A old d p n b q s v t u y k) :
    ∃ j c, OwnerLoop.Run q t y j c ∧ OwnerInputs t y ∧
      ((j = 0 ∧ (c = 39 ∨ c = 43)) ∨ (j = 1 ∧ c = 128)) := by
  have ne : (height p).seek ≠ loc (height p).seek 18 := by cases height p <;> decide
  have tail : OwnerInputs u y := fun x hx => a.next.outside x (by omega)
  have last := OwnerLoop.Run.steps q a.next.steps
  rcases a.before.outcome with ⟨o,m,pc⟩|⟨w,m,_,run,out⟩
  · have cost : k = 18 := by
      rcases a.next.route with ⟨c,_⟩|⟨_,other,_⟩
      · exact c
      · exact False.elim (ne (pc.symm.trans other))
    have keep : OwnerInputs t u := fun x hx => m.decision.outside x (by omega)
    refine ⟨_,_,(OwnerLoop.Run.steps q m.steps).trans last,keep.trans tail,.inl ⟨rfl,?_⟩⟩
    rw [cost,thirdSteps]
    split <;> decide
  · have cost : k = 39 := by
      rcases a.next.route with ⟨_,pc,_⟩|⟨c,_⟩
      · exact False.elim (ne (pc.symm.trans out.pc))
      · exact c
    have keep : OwnerInputs t u := fun x hx =>
      (out.keep x (by omega)).trans (m.decision.outside x (by omega))
    exact ⟨_,_,((OwnerLoop.Run.steps q m.steps).trans run).trans last,
      keep.trans tail,.inr ⟨rfl,by rw [cost]; rfl⟩⟩

theorem AfterThird.run (a : AfterThird A old d p n b q s v t u y k) :
    ∃ j ≤ 1, RingRows.Run q t y j ∧ OwnerInputs t y := by
  obtain ⟨j,c,run,keep,cost⟩ := a.path
  exact ⟨j,by omega,run.replay RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans,keep⟩

theorem Search.after_third (r : Search A old d p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (fun y => ∃ t u k, AfterThird A old d p n b q s v t u y k) v 149 := by
  refine PaidSign.Piece.bind (c := 0) (r.third_finished q support) ?_
  rintro u ⟨t,out⟩
  obtain ⟨y,k,res⟩ := out.next support
  exact ⟨_,.steps res.next.steps (.next ⟨t,u,k,res⟩)⟩

#print axioms ThirdJoined.next
#print axioms ThirdFinished.draw
#print axioms ThirdFinished.next
#print axioms AfterThird.path
#print axioms AfterThird.run
#print axioms Search.after_third
end Alias29.U2752.Signer.Scan.Attached.Route
