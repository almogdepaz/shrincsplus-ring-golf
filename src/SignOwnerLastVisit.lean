import SignOwnerRootFrame
import SignOwnerBatchLoop

/-! The last child execution preserves the pending visit and leads to
an actual retry or a selected owner pair. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {s t entry tree old decoded : MachineState} {q : Hash}
    {p : Place} {mark : Mark} {n b : Nat} {h : Tree} {st : St}
    {g : HT3.Loop.Layout} {parent modulus r blocks cycles : Nat} {ys : TopBatch.Items}

/-- The root receives the same context and offer allowance after
the final nonroot batch. -/
theorem Transfer.of_last (w : Batch.Last h g parent modulus r s)
    (out : Alias29.U2752.OwnerLoop.Batch q h.seek 90 g parent modulus s t ys blocks cycles) :
    Transfer s t :=
  ⟨out.regs _ (by decide),out.regs _ (by decide),
    w.word out 0x100000 (by decide) (by decide) (by decide),
    w.word out 0x100010 (by decide) (by decide) (by decide),w.frame out (by
      have := w.high
      have := w.input.space
      omega)⟩

/-- Charge internal HASHes to the output capacity and callbacks to
the live 32-bit counter. The same hash function applies throughout. -/
theorem last_visit (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (caller : h.link = (Route.height p).link)
    (w : Batch.Last h g parent modulus r s) (ctx : Context entry tree mark old decoded p n b s) :
    Piece image q (End entry tree mark old decoded p n b h q st) s (g.cap + slots s) := by
  obtain ⟨u,_,blocks,_,pre,out,_,ready⟩ := Batch.ready w q
  have flow := Transfer.of_last w out
  have next : Context entry tree mark old decoded p n b u :=
    ⟨ctx.toSaved.move flow.frame (flow.base.trans ctx.base),
      ctx.data.move (fun x hx => flow.frame x (.inr (.inr (.inl hx)))),
      flow.ctrl.trans ctx.control.ctrl,flow.link.trans ctx.control.link⟩
  have finish := batch live caller ready next
  rw [flow.slots] at finish
  obtain ⟨c,start⟩ := pre.piece (post := Eq u) rfl
  have run : Piece image q (Eq u) s g.cap := ⟨c,start.weaken out.count le_rfl⟩
  refine run.bind ?_
  rintro _ rfl
  exact finish

#print axioms Transfer.of_last
#print axioms last_visit
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
