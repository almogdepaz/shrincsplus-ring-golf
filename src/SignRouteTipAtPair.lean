import SignRouteTipMatched
import SignRouteTipPair

/-! The lower search now starts at the first matched nonroot pair.
Resume states after a declined offer keep their previous budget. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {l : Layer} {r u s t z v y x m : MachineState} {h : Hash}
  {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

theorem PairEntry.slots_eq (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    slots m = (LowerFrames.offers l).toNat := a.transfer.slots_eq.trans d.slots_eq

theorem PairEntry.index (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    m.getMem 0x2008 = r.getReg .x11 := by
  rw [a.fixed _ (by decide),d.sibling.index,
    ←d.init.ready.mem _ (by decide) (by decide) (.inr (by cases l <;> decide))]
  exact d.init.saved

theorem PairEntry.read (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y)
    (loaded : Loaded l h r u) {f : Nat} (hf : f < LowerLeaf.count l) : Readback l h r u m f :=
  loaded.read (a.available d) hf

theorem loaded_pair (h : Hash) (req : Request A old decoded p n b l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s m (blocks l + blocks l) ∧ Loaded l h r u ∧
      TwoTips h l r u s t z v y ∧ PairEntry h l u y x m := by
  obtain ⟨u,s,t,z,v,y,k,first,bound,path,loaded,d⟩ := loaded_tips h req tab
  obtain ⟨x,m,_,step,_,pair⟩ := d.pair
  exact ⟨u,s,t,z,v,y,x,m,k,first,bound,path.trans (.steps step),loaded,d,pair⟩

def AtPair (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (m : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u s t z v y x, L u ∧ TwoTips h l r u s t z v y ∧
    PairEntry h l u y x m) ∨ I m k

theorem include_pair (later : Search h p l (AtPair h l r L price I)) :
    Search h p l (AfterTwo h l r L price (AtPair h l r L price I)) := by
  intro y budget entry env
  rcases entry with ⟨rfl,u,s,t,z,v,loaded,d⟩|resume
  · obtain ⟨x,m,_,step,_,pair⟩ := d.pair
    have both : AtPair h l r L budget I m budget :=
      .inl ⟨rfl,u,s,t,z,v,y,x,loaded,d,pair⟩
    have f := pair.transfer
    obtain ⟨w,k,left,path,lim,g,stop,more⟩ := later m budget both (f.env env)
    exact ⟨w,0+k,left,Run.trans (.steps step) path,by omega,
      ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩,
      stop,fun q again => .inr (more q again)⟩
  · obtain ⟨w,k,left,path,lim,g,stop,more⟩ := later y budget resume env
    exact ⟨w,k,left,path,lim,g,stop,fun q again => .inr (more q again)⟩

theorem piece_pair {budget : Nat} (req : Request A old decoded p n b l r)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l r L leafPrice)
    (later : Search h p l (AtPair h l r L price I))
    (fits : leafPrice + blocks l + blocks l + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l r) r budget :=
  piece_two req ok covers tab leaves (include_pair later) fits

#print axioms PairEntry.index
#print axioms PairEntry.read
#print axioms loaded_pair
#print axioms include_pair
#print axioms piece_pair
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AtPair blocks include_pair)
set_option autoImplicit false

theorem Searches.of_pair {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AtPair h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => blocks l + seek l) := by
  apply Searches.of_two
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_pair search⟩

#print axioms Searches.of_pair
end Alias29.U2752.Signer.Scan.VisitData
