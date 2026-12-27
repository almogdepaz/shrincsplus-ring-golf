import HT3LaunchLazyExecute2752
import HT3LaunchAfterAppendLoaded2752

/-! Use the general lazy transition on the actual second draw at 128
after the frame 64 miss, including the scan of the older record. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x y u t v z : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def draw128 : Draw := ⟨128,1,false,0,0x48f470,0x48f7f8⟩

theorem inputs128 (d : Return256 m h s x y u) :
    Entry m u draw128 16 ∧ Layout u draw128 ∧ Output u refilledWrites draw128.j 1 16 := by
  have a := d.resume
  refine ⟨.inl ⟨rfl,a.pc,a.frame,a.parent,rfl⟩,
    ⟨by decide,by decide,a.mode,a.step,a.drawn,a.other,a.left,by decide,by decide,
      by decide,by decide⟩,⟨by unfold untouched refilledWrites draw128; decide,
        by unfold untouched refilledWrites draw128; decide,by unfold Fits; decide,by decide +kernel,
        ?_,?_,?_,?_⟩⟩
  all_goals
    simp only [draw128,d.waiting.start,d.waiting.finish]
    decide

private theorem same {im : Image} {n p q : Nat}
    (a : Steps im u n p t) (b : Steps im u n q z) : t = z := by
  induction a generalizing q with
  | refl => cases b; rfl
  | step hf hs _ ih =>
    cases b with
    | step hf' hs' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases Option.some.inj (hs.symm.trans hs')
      exact ih tail

/-- Identify the previous 25-step cut by determinism. The newly
executed HASH starts at exactly that machine state. -/
theorem emit128 (d : Return256 m h s x y u) (a : Pair128 m s u t)
    (r : Loaded m h seed ra sp s) :
    ∃ v z, Returned m h s u t v z draw128 refilledWrites 1 16 0 ∧
      Runs m h t z (43+scanSteps v 1) (190+scanSteps v 1) 1 ∧
      (word z (addr 128) 4).toNat = 0x3c3070 ∧
      ∀ q, Retained.Bank q → z.getMem q = t.getMem q := by
  obtain ⟨entry,l,o⟩ := inputs128 d
  obtain ⟨z,k,b,out⟩ := entry.run l r d.live (by unfold refilledWrites; decide) o
  rcases out.result with ⟨_,_,miss,_⟩|⟨_,i,f,v,_,steps,back⟩
  · exact False.elim (miss.skipped 0 (by decide) (d.zero.trans d.waiting.zero.symm))
  have hi : i < 1 := back.choice.lt
  have zero : i = 0 := by omega
  subst i
  have eq := same a.steps steps
  subst f
  refine ⟨v,z,back,back.append.run,?_,?_⟩
  · have endEq : (word z (addr 128) 4).toNat = (word u (addr 128) 4).toNat + 32 := back.finish
    rw [endEq,d.waiting.finish]
  · intro q bank
    exact (back.marks q bank).trans (a.marks q bank).symm

#print axioms inputs128
#print axioms emit128
end Alias29.U2752.HT3.Launch.Group.Lazy
