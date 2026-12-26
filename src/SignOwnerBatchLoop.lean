import SignOwnerOfferLoop
import SignOwnerRootSearch

/-! The second-pass owner root uses a complete search to the next
matched offer or miss. Scanning labels needs no additional HASH. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {s t entry tree old decoded : MachineState} {q : Hash}
  {p : Place} {mark : Mark} {n b budget : Nat} {h : Tree} {st : St}

theorem Transfer.of_kept (keep : TopCombine.Kept s t) : Transfer s t :=
  ⟨keep.regs _ (by decide),keep.regs _ (by decide),congrFun keep.mem _,
    congrFun keep.mem _,fun _ _ => congrFun keep.mem _⟩

theorem batch_search :
    Search q h (fun x _ => Batch.Ready h x) entry tree mark old decoded p n b := by
  intro s budget ok _
  obtain ⟨t,run,keep,stop⟩ := Batch.search ok q
  refine ⟨0,Nat.zero_le _,run.piece ⟨0,Nat.zero_le _,Transfer.of_kept keep,?_,?_,?_⟩⟩
  · exact stop.elim (fun c => .inr c.pc) Or.inl
  · intro pc _
    rcases stop with candidate|miss
    · exact candidate.pair
    · exact absurd (pc.symm.trans miss) (by cases h <;> decide)
  · intro pc _ u done go
    rcases stop with candidate|miss
    · exact candidate.resume done go
    · exact absurd (pc.symm.trans miss) (by cases h <;> decide)

/-- A complete second pass from the first left label or a resumed
right scan. The budget is exactly the number of offers left. -/
theorem batch (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (caller : h.link = (Route.height p).link)
    (ready : Batch.Ready h s) (ctx : Context entry tree mark old decoded p n b s) :
    Piece image q (End entry tree mark old decoded p n b h q st) s (slots s) := by
  have r := loop live caller batch_search (s := s) (budget := 0) ready ctx
  rw [Nat.zero_add] at r
  exact r

#print axioms batch_search
#print axioms batch
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
