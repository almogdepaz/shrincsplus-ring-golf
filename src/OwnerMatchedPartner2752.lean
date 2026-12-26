import OwnerMatched2752
import HT3MatchedSeek2752

/-! Enter through the partner loop at the first equal label. Child
selection and the HASH request refer to the state before the cursor store. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open HT3.Matched TopHash
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopTwins (charge)
variable {j : Nat}

theorem Site.partnerEntry (site : Site b i) (pc : s.pc = loc b 39)
    (h : Table s n m) (src : Sources s j) (no : TopSeek.Skipped s j)
    (present : TopSeek.Present s j)
    (eq : s.getReg .x21 = TopSeek.label s (TopSeek.slot s j)) :
    ∃ u, Steps Signer.image s (4*j+9) (4*j+9) u ∧ u.pc = loc b i ∧
      TopSeek.Write s u (cursorWord s j) ∧ u.getReg .x17 = left s j ∧
      u.getReg .x18 = right s j ∧ Table u n m ∧ PairReady u ∧
      request u = request (arranged s j) := by
  have valid := h.space.nodeFrame
  have shared : TopSeek.Shared Signer.image b := by
    cases site with
    | owner owner => exact owner.shared
    | lower lower => exact lower.shared
  have matched : TopSeek.Matched Signer.image b i := by
    cases site with
    | owner owner => exact owner.matched
    | lower lower => exact lower.matched
  obtain ⟨u,steps,next,save,l,r⟩ := shared.found (j := i) matched pc
    ⟨valid.align,valid.hi⟩ no present eq
  exact ⟨u,steps,next,save,l,r,h.moved save src.separate,src.ready h save l r,
    congrArg packet (src.packet h save l r)⟩

def Chosen (b : Word) (i : Nat) (s t : MachineState) (j : Nat)
    (a : BitVec 256) (n m : Nat) : Prop :=
  ∃ u, TopSeek.Write s u (cursorWord s j) ∧ u.getReg .x17 = left s j ∧
    u.getReg .x18 = right s j ∧ Table u n m ∧ OwnerMatched.Inserted b i u t a n m

theorem partner (site : Site b i) (pc : s.pc = loc b 39)
    (h : Table s n m) (src : Sources s j) (no : TopSeek.Skipped s j)
    (present : TopSeek.Present s j)
    (eq : s.getReg .x21 = TopSeek.label s (TopSeek.slot s j)) :
    SimRun Signer.image s (hQuery (request (arranged s j)))
      (4*j+9 + (43+(7*n+2+charge (s.getReg .x7))))
      (fun t a cost => Chosen b i s t j a n m ∧
        ∃ k ≤ 7*n+2, cost = ⟨4*j+9+(43+(k+charge (s.getReg .x7))),
          4*j+9+(190+(k+charge (s.getReg .x7))),1,1⟩) := by
  obtain ⟨u,steps,next,save,l,r,table,pair,query⟩ := site.partnerEntry pc h src no present eq
  have sim := OwnerMatched.run site next pair table
  rw [query,save.regs .x7 (by decide)] at sim
  refine (SimRun.steps_then steps sim).conseq le_rfl ?_
  rintro t a cost ⟨_,⟨out,k,le,rfl⟩,_,rfl⟩ _
  exact ⟨⟨u,save,l,r,table,out⟩,k,le,rfl⟩

theorem partner_fixed (q : Hash) (site : Site b i) (pc : s.pc = loc b 39)
    (h : Table s n m) (src : Sources s j) (no : TopSeek.Skipped s j)
    (present : TopSeek.Present s j)
    (eq : s.getReg .x21 = TopSeek.label s (TopSeek.slot s j)) :
    ∃ t k, k ≤ 7*n+2 ∧ FixedSegment Signer.image q (Eq t) s 1
      (4*j+9+(60+(k+charge (s.getReg .x7)))) ∧
      Chosen b i s t j (q (request (arranged s j))) n m := by
  obtain ⟨u,steps,next,save,l,r,table,pair,query⟩ := site.partnerEntry pc h src no present eq
  obtain ⟨t,k,le,path,out⟩ := OwnerMatched.fixed q site next pair table
  rw [query] at out
  rw [save.regs .x7 (by decide)] at path
  exact ⟨t,k,le,.steps steps path,⟨u,save,l,r,table,out⟩⟩

#print axioms partner
#print axioms partner_fixed

end Alias29.U2752.OwnerMatched
