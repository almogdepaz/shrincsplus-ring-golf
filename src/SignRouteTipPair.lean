import LowerLeafSibling
import SignLoadedVisits

/-! Charge both initial tips before handing the lower search back to
its continuation. A declined offer still uses the resumed invariant. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r : MachineState} {h : Hash}
open Uniform2752.Digest (Place)

variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

/-- At the second insertion site the two HASH paths have already
been charged. The state for later resumes is unchanged. -/
def AfterTwo (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (y : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u s t z v, L u ∧ TwoTips h l r u s t z v y) ∨ I y k

theorem include_two (later : Search h p l (AfterTwo h l r L price I)) :
    Search h p l (AtSecond h l r L (blocks l + price) (AfterTwo h l r L price I)) := by
  intro v budget entry env
  rcases entry with ⟨rfl,u,s,t,z,loaded,init,out,saved,next⟩|resume
  · obtain ⟨y,run,sib⟩ := next.reduce saved out init
    have both : AfterTwo h l r L price I y price :=
      .inl ⟨rfl,u,s,t,z,v,loaded,init,out,saved,next,sib⟩
    have f := sib.transfer
    obtain ⟨x,k,m,path,lim,g,stop,more⟩ := later y price both (f.env env)
    exact ⟨x,blocks l+k,m,run.trans path,by omega,
      ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩,
      stop,fun w again => .inr (more w again)⟩
  · obtain ⟨x,k,m,path,lim,g,stop,more⟩ := later v budget resume env
    exact ⟨x,k,m,path,lim,g,stop,fun w again => .inr (more w again)⟩

theorem piece_two {budget : Nat} (req : Request A old decoded p n b l r)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l r L leafPrice)
    (later : Search h p l (AfterTwo h l r L price I))
    (fits : leafPrice + blocks l + blocks l + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l r) r budget :=
  piece_second req ok covers tab leaves (include_two later) (by omega)

#print axioms include_two
#print axioms piece_two
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AfterTwo blocks include_save include_second include_two)
set_option autoImplicit false

theorem Searches.of_two {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AfterTwo h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => blocks l + seek l) := by
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_save (include_second (include_two search))⟩

theorem two_tip_price (seek : Layer → Nat) :
    lowerPrice (fun l => blocks l + seek l) = 5375275 + seek .ht2 + seek .ht1 + seek .ht0 := by
  simp only [lowerPrice,blocks,LowerFrames.choose]
  omega

#print axioms Searches.of_two
#print axioms two_tip_price
end Alias29.U2752.Signer.Scan.VisitData
