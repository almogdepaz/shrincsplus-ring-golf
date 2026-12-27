import SignRouteTipNext
import LowerLeafTip

/-! The second tip still reads the exports of the same lower leaf run.
Relate its packet and reduced reply to leaf one's actual endpoints. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y : MachineState} {h : Hash}
open LowerLeaf (difference digits ResultLeaf Via Dispatched AtChain)
open LowerLeaf.All (Available Segment)
open Uniform2752.Digest (Place)

structure TwoTips (h : Hash) (l : Layer) (r u s t z v y : MachineState) : Prop where
  init : Initial l r u s
  first : Landed h l u s t
  saved : Saved l (firstAnswer l h u) t z
  next : Second l z v
  sibling : Sibling h l u v y

theorem TwoTips.transfer (d : TwoTips h l r u s t z v y) : Transfer s y := by
  have join {a b c : MachineState} (f : Transfer a b) (g : Transfer b c) : Transfer a c :=
    ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩
  exact join (join d.first.transfer d.saved.transfer) (join d.next.transfer d.sibling.transfer)

theorem TwoTips.slots_eq (d : TwoTips h l r u s t z v y) :
    slots y = (LowerFrames.offers l).toNat := by
  rw [d.transfer.slots_eq,initialized d.init.ready]

theorem TwoTips.record (d : TwoTips h l r u s t z v y) :
    y.getMem (headSlot l) = (firstAnswer l h u).extractLsb' 0 64 ∧
    y.getMem (headSlot l + 8) = high l (firstAnswer l h u) ∧
    y.getMem (headSlot l + 16) = 0 ∧ y.getMem (headSlot l + 24) = 0 := by
  have keep (x : Word) (lo : 0xc0000 ≤ x.toNat) : y.getMem x = z.getMem x :=
    (d.sibling.frame.mem _ (.inr (by omega))).trans
      (d.next.mem _ (by rintro rfl; cases l <;> exact absurd lo (by decide)))
  obtain ⟨lo,hi,_⟩ := head_span l
  have high (x : Word) (hx : x.toNat < 32) : 0xc0000 ≤ (headSlot l + x).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact ⟨(keep _ lo).trans d.saved.lo,(keep _ (high _ (by decide))).trans d.saved.hi,
    (keep _ (high _ (by decide))).trans d.saved.links,
    (keep _ (high _ (by decide))).trans d.saved.flags⟩

theorem TwoTips.available (d : TwoTips h l r u s t z v y) : Available l u y := by
  have start := d.first.available d.init
  have keep (x : Word) (lo : 0x80000 ≤ x.toNat)
      (bound : x.toNat < 0x92000 ∨ 0x800000 ≤ x.toNat) : y.getMem x = t.getMem x :=
    (d.sibling.frame.mem x (.inr (by omega))).trans (d.next.fixed d.saved x bound)
  constructor
  · intro f hf j hj
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    refine (keep _ ?_ ?_).trans (start.triple f hf j hj)
    all_goals rw [LowerLeaf.All.triple_addr (by omega) hj]; omega
  · intro x lo hi
    have bound : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (keep _ (by omega) (.inr (by omega))).trans (start.marks x lo hi)

theorem TwoTips.read (d : TwoTips h l r u s t z v y) (loaded : Loaded l h r u)
    {f : Nat} (hf : f < LowerLeaf.count l) : Readback l h r u y f :=
  loaded.read d.available hf

private theorem same_words {a b : Nat → Word} (index : Word) (eq : ∀ j, j < 9 → a j = b j) :
    secondWords l index a = secondWords l index b := by
  funext j
  match j with
  | 0 => rw [secondWords,secondWords,secondHeader,secondHeader,eq 2 (by decide),
      eq 5 (by decide),eq 8 (by decide)]
  | 1 => rfl
  | 2 => exact eq 0 (by decide)
  | 3 => exact eq 1 (by decide)
  | 4 => exact eq 3 (by decide)
  | 5 => exact eq 4 (by decide)
  | 6 => exact eq 6 (by decide)
  | 7 => exact eq 7 (by decide)
  | _+8 => rfl

/-- The same pre-export state supplies the endpoints used in the
actual ECALL and the layer-specific reply reduction. -/
theorem TwoTips.endpoint (d : TwoTips h l r u s t z v y) (loaded : Loaded l h r u) :
    ∃ a p q x w, LowerFrames.Leaf l (resultPC l) r a ∧ Segment h a p ∧
      ResultLeaf l h p q (r.getMem 24 ++ r.getMem 16) (r.getReg .x11) 0 1 ∧
      Segment h q u ∧ Steps image p 5 5 x ∧
      AtChain l x (difference l p) (digits l 0) 0 ∧
      Via l h (difference l p) (digits l 0) 0 x w ∧ Dispatched l w q 0 1 ∧
      let limbs := fun j => w.getMem (LowerLeaf.source l j)
      ∃ b, Steps image v 30 30 b ∧
        Issued.QueryAt image (TopHash.packet (secondWords l (r.getReg .x11) limbs)) b ∧
        Parsed l y (secondResult l h (r.getReg .x11) limbs) := by
  obtain ⟨a,p,q,x,w,enter,before,leaf,after,setup,start,via,dispatch,values,_⟩ :=
    d.read loaded (f := 1) (by cases l <;> decide)
  have call := Draw.issue d.next.pc (d.next.ready d.saved d.first)
  have index : u.getMem 0xb2008 = r.getReg .x11 := by
    rw [←d.init.ready.mem _ (by decide) (by decide) (.inr (by cases l <;> decide))]
    exact d.init.saved
  let limbs := fun j => w.getMem (LowerLeaf.source l j)
  have inputs : secondWords l (r.getReg .x11) (secondLimb u) =
      secondWords l (r.getReg .x11) limbs := by
    apply same_words
    intro j hj
    exact (d.available.triple 1 (by cases l <;> decide) j hj).symm.trans (values j hj)
  have tag : secondHeader l (secondLimb u) = secondHeader l limbs := congrFun inputs 0
  have packet := call.input
  rw [d.next.words d.saved d.first d.init,index,inputs] at packet
  refine ⟨a,p,q,x,w,enter,before,leaf,after,setup,start,via,dispatch,_,call.prep,
    ⟨call.op,call.ports.mode,call.valid,packet⟩,?_⟩
  have parsed := d.sibling.parsed
  rw [secondAnswer,secondResult,tag,index,inputs] at parsed
  exact parsed

theorem loaded_tips (h : Hash) {A : Word → Prop} {old decoded : MachineState}
    {p : Place} {n b : Nat} (req : Request A old decoded p n b l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s y (blocks l + blocks l) ∧ Loaded l h r u ∧ TwoTips h l r u s t z v y := by
  obtain ⟨u,s,k,path,price,loaded,init⟩ := initial req tab (leaves h l req.base)
  obtain ⟨t,z,v,y,run,out,saved,next,sib⟩ := two_tips h init
  exact ⟨u,s,t,z,v,y,k,path,price,run,loaded,init,out,saved,next,sib⟩

#print axioms TwoTips.transfer
#print axioms TwoTips.slots_eq
#print axioms TwoTips.record
#print axioms TwoTips.available
#print axioms TwoTips.read
#print axioms TwoTips.endpoint
#print axioms loaded_tips
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
