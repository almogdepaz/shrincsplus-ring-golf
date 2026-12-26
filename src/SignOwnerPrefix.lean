import SignOwnerProgress

/-! A first-pass continuation can start at a proved seek prefix of
any length. The ring has an exact block count, and only the measured
prefix is subtracted from the remaining visit charge. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {entry tree old s d w v t : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b work j limit : Nat} {st : St}
  {post : MachineState → Prop} {E : MachineState → MachineState → Prop}

def seekPrice (p : Place) := RingRows.price (Route.height p).value.toNat 44

theorem pair_price (p : Place) :
    seekPrice p + 99 = match Route.height p with
      | .four => 780242
      | .five => 794073
      | .six => 807392 := by
  unfold seekPrice
  cases Route.height p <;> decide +kernel

attribute [local irreducible] seekPrice

theorem run_path (run : RingRows.Run q s t work) : Path q s t work := by
  induction run with
  | steps e => exact .steps .refl e
  | hash op mode valid price =>
    have r := Path.hash (h := q) .refl op mode valid
    rw [Nat.zero_add,price] at r
    exact r
  | trans _ _ front back => exact front.append back

theorem funded_seek (ring : Route.Ring region old d p n b w) (q : Hash) :
    ∃ v, RingRows.Run q w v (seekPrice p) ∧
      Route.Search region old d p n b w v ∧ slots v = 722181 := by
  obtain ⟨v,path,credit,inst,seek,frame⟩ :=
    Stores.Menu.to_seek_funded q ring.parameters ring.pc ring.base ring.height
  have next := ring.toSaved.move (Route.Frame.seek storage seek frame) seek.state
  unfold seekPrice
  refine ⟨v,path,⟨next,ring,inst,seek,?_,frame⟩,?_⟩
  · exact (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans ring.cursor
  · unfold slots Stores.OwnerOffer.count
    rw [credit]
    rfl

/-- E describes the actual return of the prefix, starting at the
initialized root seek. Keep the prefix's own control and data facts. -/
def Prefix (q : Hash) (old d : MachineState) (p : Place) (n b : Nat) (w : MachineState)
    (work : Nat) (E : MachineState → MachineState → Prop) :=
  ∀ v, Route.Search region old d p n b w v →
    Piece image q (fun t => E v t ∧ slots t = slots v ∧
      Route.Saved region old d p n b t ∧ Route.Control p t) v work

theorem Prefix.of_frame
    (run : ∀ v, Route.Search region old d p n b w v → Piece image q (E v) v work)
    (keep : ∀ v t, E v t → Transfer v t) :
    Prefix q old d p n b w work E := by
  intro v r
  refine PaidSign.Piece.bind (c := 0) (run v r) ?_
  intro t out
  have f := keep v t out
  exact ⟨0,.next ⟨out,f.slots,r.toSaved.move f.frame (f.base.trans r.base),
    f.ctrl.trans r.control.ctrl,f.link.trans r.control.link⟩⟩

theorem Prefix.first (entry : MachineState) (mark : Mark) :
    Prefix q old d p n b w 49 (Route.First region old d p n b q w) := by
  intro v r
  refine PaidSign.Piece.bind (c := 0) (r.first_count q (supported entry mark).bounds) ?_
  rintro t ⟨same,first⟩
  refine ⟨0,.next ⟨first,?_,first.toSaved,first.control⟩⟩
  change (extractWord32 (t.getMem 0x100010) 0).toNat =
    (extractWord32 (v.getMem 0x100010) 0).toNat
  rw [same]

/-- The first pass can enter the offer loop after any verified prefix
that preserved the count. The caller receives paths from both the
root seek and the original paying visit. -/
theorem from_seek (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (data : Data entry tree old mark) (ring : Route.Ring region old d p n b w)
    (path : Path q s w j) (fits : j + seekPrice p + work ≤ limit)
    (beginRun : Prefix q old d p n b w work E)
    (plan : ∀ v t i, Route.Search region old d p n b w v → slots v = 722181 →
      E v t → Context entry tree mark old d p n b t → slots t = 722181 →
      i ≤ work → Path q v t i → Path q s t (j + seekPrice p + i) →
      Plan q entry tree old s d t mark p n b st post (j + seekPrice p + i) 722181 limit) :
    Piece image q post w (limit-j) := by
  obtain ⟨v,run,r,loaded⟩ := funded_seek ring q
  have prior := path.append (run_path run)
  rw [show limit-j = seekPrice p + (limit - (j + seekPrice p)) by omega]
  refine (run.piece (post := Eq v) rfl).bind ?_
  rintro _ rfl
  apply charge (beginRun v r) (by omega)
  rintro t i ⟨out,same,saved,control⟩ bound tail
  have counted := same.trans loaded
  have ctx : Context entry tree mark old d p n b t := ⟨saved,data.move saved.extra,control⟩
  have reached := prior.append tail
  have ready := plan v t i r loaded out ctx counted bound tail reached
  rw [Nat.sub_sub]
  exact ready.run live ctx counted reached

#print axioms pair_price
#print axioms run_path
#print axioms funded_seek
#print axioms Prefix.of_frame
#print axioms Prefix.first
#print axioms from_seek
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
