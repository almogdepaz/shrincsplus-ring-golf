import SignOwnerLazyWalk

/-! Recover the active parent directly from the third visit. A revisit
starts with the original fork after a miss, and the first visit to
owner two starts with the previously unused sibling frame. -/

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

private theorem sameOwner {x' : Word} {k' f' z' len' o' : Nat}
    (a : Target h x k f z len o) (b : Target h x' k' f' z' len' o')
    (same : atByte f = atByte f') : o = o' := by
  cases a <;> cases b
  all_goals first | rfl | cases h <;> revert same <;> decide

private theorem firstTarget (a : Target h x k f z len o) (again : o = 0) :
    x = atByte h.firstFrame := by
  cases a
  · rfl
  · contradiction

private theorem beforeTarget (a : Target h x k f z len o) :
    h.firstFrame ≤ f ∧ h.firstFrame < z := by cases a <;> cases h <;> decide

private theorem AfterPair.original (r : AfterPair A old d p n b q s v t)
    (ptr : t.getReg .x4 = atByte (height p).firstFrame) : Fork (height p) t := by
  obtain ⟨m,pair,draw⟩ := r.previous
  rcases draw.choice with ⟨pc,_,_,_,mem⟩|⟨_,_,other,_⟩
  · rcases pair.outcome with ⟨comp,_⟩|⟨_,_,_,_,_,_,joined⟩
    · exact comp.fork.keep (fun x _ => congrFun mem x)
    · exact False.elim ((show (height p).seek ≠ loc (height p).seek 18 by
        cases height p <;> decide) (pc.symm.trans joined.pc))
  · exact False.elim ((show (height p).parentPtr+64 ≠ atByte (height p).firstFrame by
      cases height p <;> decide) (other.symm.trans ptr))

private theorem innerKeep (target : Target h x k f z len o)
    (entry : OwnerMenu.Entry s h.tip f z len) (out : OwnerMenu.Result q s w t h.tip f z len)
    (c : ThirdDecision h o t u) (a : Word) (lo : 0x101000 ≤ a.toNat)
    (hi : a.toNat < h.firstFrame) (ne : a ≠ thirdParent h o+24) : u.getMem a = s.getMem a := by
  have bounds := beforeTarget target
  refine (c.mem a ne).trans (out.frame a (entry.outside a (by omega)) (by omega)
    (.inl (by omega)) ?_)
  intro i found
  have lower := (OwnerTip.search_found found).1
  omega

theorem ThirdDispatch.nodes (a : ThirdDispatch A old d p n b q s v t o u) :
    (o = 0 → Fork (height p) u) ∧
    (o = 2 → OpenNode u ((height p).parentPtr+64) (height p).thirdPtr) := by
  obtain ⟨m,l,y,k,f,z,len,i,prior,visit,_,_,_,out,back⟩ := a.source.trace
  obtain ⟨_,_,_,_,_,target,ret⟩ := a.returned
  have owner : i = o := sameOwner visit.target target (back.ptr.symm.trans ret.ptr)
  subst i
  have keep := innerKeep visit.target visit.entry out a.decision
  constructor
  · intro again
    have fork := prior.original (firstTarget visit.target again)
    refine fork.keep ?_
    rintro x ⟨lo,hi,ne⟩
    exact (keep x lo hi (by rw [thirdParent,if_pos again]; exact ne)).trans (congrFun visit.mem x)
  · intro fresh
    have node : OpenNode l ((height p).parentPtr+64) (height p).thirdPtr :=
      ⟨visit.ready.right,visit.ready.child⟩
    apply node.keep
    intro r small
    have bounds : 0x101000 ≤ ((height p).parentPtr+64).toNat ∧
        ((height p).parentPtr+64).toNat+24 < (height p).firstFrame ∧
        (height p).firstFrame < 2^64 := by cases height p <;> decide
    have eq : ((height p).parentPtr+64+r).toNat = ((height p).parentPtr+64).toNat+r.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    apply keep _ (by omega) (by omega)
    rw [thirdParent,if_neg (by omega),ne_eq,BitVec.add_right_inj]
    rintro rfl
    exact absurd small (by decide)

def parentIndex : Height → Nat
  | .four => 8
  | .five => 16
  | .six => 32

theorem choose_fresh {j i : Nat} {node left dest : Word} (a : OpenNode s node left)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = node)
    (ref : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (step : (word s node 24).toNat = i) (fresh : word s node 28 = 0)
    (bound : 1 < j ∧ j < 64) (addr : node = framePtr j) (kids : left = framePtr (2*j))
    (next : framePtr (source j i) = dest) :
    ∃ t, Steps image s 18 18 t ∧ t.pc = h.seek ∧ t.getReg .x4 = dest ∧ Kept s t := by
  rw [addr] at ptr a step fresh
  rw [kids] at a
  rw [← next]
  have parent : Owner.Lazy.Parent s j i := ⟨by omega,bound.2,ref,mode,a.left,step⟩
  have path := parent.descend pc ptr (.inr a.room) fresh
  rw [Owner.Lazy.tests,if_neg (by omega)] at path
  exact path

def nextTip (h : Height) (o : Nat) := if o = 0 then h.secondPtr else h.thirdPtr+64

theorem ThirdDispatch.next_tip (a : ThirdDispatch A old d p n b q s v t o u)
    (pc : u.pc = (height p).seek) :
    ∃ y, Steps image u 18 18 y ∧ y.pc = (height p).seek ∧
      y.getReg .x4 = nextTip (height p) o ∧ Kept u y := by
  have ptr := a.decision.parent
  rcases a.decision.branch with ⟨fresh,_,step⟩|⟨again,_,_,step⟩|⟨_,_,matched,_⟩
  · subst o
    apply choose_fresh (j := parentIndex (height p)+1) (i := 1) (a.nodes.2 rfl) pc ptr a.root a.pass
    · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,step]; rfl
    · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,step]; rfl
    all_goals cases height p <;> decide
  · subst o
    apply choose_fresh (j := parentIndex (height p)) (i := 3) (a.nodes.1 rfl).parent pc ptr a.root a.pass
    · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,step]; rfl
    · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,step]; rfl
    all_goals cases height p <;> decide
  · exact False.elim ((show (height p).seek ≠ loc (height p).seek 90 by
      cases height p <;> decide) (pc.symm.trans matched))

#print axioms ThirdDispatch.nodes
#print axioms ThirdDispatch.next_tip
end Alias29.U2752.Signer.Scan.Attached.Route
