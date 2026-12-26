import LowerLeafVisit
import SignRouteTipFirst

/-! The first lower tip query in terms of leaf zero's live chain
endpoints. Retain every leaf's triple and the selected mark buffer
through the first HASH, optional second HASH and reply reduction. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open LowerFrames (choose joins)
open LowerLeaf (difference digits ResultLeaf Via Dispatched AtChain)
open LowerLeaf.All (Available Segment)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

variable {l : Layer} {s u z t y : MachineState} {h : Hash}

/-- y is the state just before copying the endpoints of leaf zero.
s is the original tree call and u is the leaf routine's return. -/
structure Source (l : Layer) (h : Hash) (s u y : MachineState) : Prop where
  index : u.getMem 0xb2008 = s.getReg .x11
  limbs : ∀ j : Nat, j < 9 → LowerFrames.Packet.limb u j = y.getMem (LowerLeaf.source l j)
  trace : ∃ a p q x, LowerFrames.Leaf l (resultPC l) s a ∧ Segment h a p ∧
    ResultLeaf l h p q (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) 0 0 ∧
    Segment h q u ∧ Steps image p 5 5 x ∧
    AtChain l x (difference l p) (digits l 0) 0 ∧
    Via l h (difference l p) (digits l 0) 0 x y ∧ Dispatched l y q 0 0

theorem first_source (out : Loaded l h s u) : ∃ y, Source l h s u y := by
  have kept : Available l u u := ⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,p,q,x,y,enter,first,r,rest,setup,chains,path,done,values,_⟩ :=
    out.read (f := 0) kept (by cases l <;> decide)
  obtain ⟨_,_,_,call,_,_,built⟩ := out
  have index := (built.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans call.index
  exact ⟨y,index,values,a,p,q,x,enter,first,r,rest,setup,chains,path,done⟩

def endpointTag (l : Layer) (y : MachineState) : Word :=
  choose l 0x100 0x1100 0x2100 ||| (y.getMem (LowerLeaf.source l 2) <<< (40 : Nat)) |||
    (y.getMem (LowerLeaf.source l 5) <<< (41 : Nat)) |||
    (y.getMem (LowerLeaf.source l 8) <<< (42 : Nat))

def endpointWords (l : Layer) (y : MachineState) (index : Word) : Nat → Word
  | 0 => endpointTag l y
  | 1 => index
  | 2 => y.getMem (LowerLeaf.source l 0)
  | 3 => y.getMem (LowerLeaf.source l 1)
  | 4 => y.getMem (LowerLeaf.source l 3)
  | 5 => y.getMem (LowerLeaf.source l 4)
  | 6 => y.getMem (LowerLeaf.source l 6)
  | _ => y.getMem (LowerLeaf.source l 7)

def endpointQuery (l : Layer) (y : MachineState) (index : Word) :=
  mkQuery 1 le_rfl (endpointWords l y index)

theorem Source.header (a : Source l h s u y) :
    LowerFrames.Packet.tag l u = endpointTag l y := by
  rw [LowerFrames.Packet.tag,endpointTag,a.limbs 2 (by decide),a.limbs 5 (by decide),
    a.limbs 8 (by decide)]

theorem Source.query (a : Source l h s u y) :
    LowerFrames.Packet.query l u = endpointQuery l y (s.getReg .x11) := by
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 => exact a.header
  | 1 => exact a.index
  | 2 => exact a.limbs 0 (by decide)
  | 3 => exact a.limbs 1 (by decide)
  | 4 => exact a.limbs 3 (by decide)
  | 5 => exact a.limbs 4 (by decide)
  | 6 => exact a.limbs 6 (by decide)
  | _+7 => exact a.limbs 7 (by decide)

theorem Source.issue (a : Source l h s u y) (init : Initial l s u z) :
    ∃ v, Steps image z (18*joins l + 6 + 30) (18*joins l + 6 + 30) v ∧
      Issued.QueryAt image (endpointQuery l y (s.getReg .x11)) v := by
  obtain ⟨v,walk,pc,ptr,keep⟩ := LowerFrames.to_tip init.ready init.pc init.node
  have f := LowerFrames.first (init.ready.keep keep) pc ptr
  rw [← a.query]
  exact ⟨_,walk.trans (LowerFrames.Packet.run f),LowerFrames.Packet.at_hash f⟩

theorem Landed.available (land : Landed h l u z t) (init : Initial l s u z) :
    Available l u t := by
  have start := LowerLeaf.All.available init.ready
  constructor
  · intro f hf j hj
    refine (land.mem _ ?_).trans (start.triple _ hf _ hj)
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    unfold Away
    rw [LowerLeaf.All.triple_addr (by omega) hj]
    omega
  · intro p lo hi
    have bound : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (land.mem _ (.inr (by omega))).trans (start.marks _ lo hi)

theorem Landed.read (land : Landed h l u z t) (init : Initial l s u z)
    (out : Loaded l h s u) {f : Nat} (hf : f < LowerLeaf.count l) : Readback l h s u t f :=
  out.read (land.available init) hf

def endpointAnswer (l : Layer) (h : Hash) (y : MachineState) (index : Word) :=
  reply l h (endpointTag l y) index (h (endpointQuery l y index))

theorem Landed.endpoint (land : Landed h l u z t) (a : Source l h s u y) :
    Parsed l t (endpointAnswer l h y (s.getReg .x11)) := by
  have parsed := land.parsed
  rw [firstAnswer,a.header,a.query,a.index] at parsed
  exact parsed

open Uniform2752.Digest (Place)

/-- From a lower tree request, run the prologue, all leaves, the
initial descent, the first tip query and its layer-specific reply. -/
theorem opening (h : Hash) {A : Word → Prop} {old decoded : MachineState}
    {p : Place} {n b : Nat} (req : Request A old decoded p n b l s)
    (tab : allCounts (Bitmap.mem s)) :
    ∃ u z t y k, Run h s t k ∧ k ≤ LowerLeaf.All.blocks l + blocks l ∧
      Loaded l h s u ∧ Initial l s u z ∧ Landed h l u z t ∧ Source l h s u y ∧
      Parsed l t (endpointAnswer l h y (s.getReg .x11)) ∧
      ∀ f, f < LowerLeaf.count l → Readback l h s u t f := by
  obtain ⟨u,z,j,r,price,out,init⟩ := initial req tab (leaves h l req.base)
  obtain ⟨t,w,land⟩ := descend h init
  obtain ⟨y,a⟩ := first_source out
  exact ⟨u,z,t,y,_,r.trans w,Nat.add_le_add price le_rfl,out,init,land,a,
    land.endpoint a,fun _ hf => land.read init out hf⟩

#print axioms Source.issue
#print axioms Landed.read
#print axioms opening
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
