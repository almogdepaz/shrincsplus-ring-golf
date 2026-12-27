import Uniform2754StatusCleanFront
/-!
# Status §2.3, per-hash route: the first insertion front, down to one header word

Two generic facts about `Runs` remove the need to match existential step counts:

* `runs_sub`: two runs from the same state subtract (`charge` cancels).
* `zero_path`, `zero_clean`: a run that charges no compression makes no HASH, so it is clean for
  every `P`.

With them, `third_clean` proves the named input `ThirdClean` of `Uniform2754StatusCleanFront`
from a narrower one.

NAMED INPUT `FirstHeader m h s`: `Loaded.first_table`'s conclusion, with the frame header word at
the first pair having low twelve bits 512 (frame 256 is inner, `Frames.header` gives `…|0x3200`).
On main the memory fact behind it is the private `BeforeInsert` of `HT3LaunchInsertFrame2752`.

`Loaded.fifth_clean_header`: from the loaded state to the fifth seek is clean, from `FirstHeader`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (PathAll CleanRuns Clean retarget pathAll_hQuery clean_of_sim pathAll_bind
  path_split)
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses.HT3Words (hash_outside)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v w x : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem charge_cancel {a b : Execution} {c d : Nat} (e : a.charge c d = b.charge c d) : a = b := by
  cases a; cases b
  simp only [Execution.charge, Execution.mk.injEq, Nat.add_left_cancel_iff] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  rfl

theorem runs_sub {a c b k d e : Nat} (p : Runs m h s u a c b) (q : Runs m h s v (a+k) (c+d) (b+e)) :
    Runs m h u v k d e := by
  intro fuel
  have x := p (fuel + k)
  rw [show fuel + k + a = fuel + (a + k) by omega, q fuel, ← charge_charge] at x
  exact (charge_cancel x).symm

theorem runs_cast {a c b a' c' b' : Nat} (p : Runs m h s u a c b) (ha : a = a') (hc : c = c')
    (hb : b = b') : Runs m h s u a' c' b' := by
  subst ha hc hb; exact p

/-- An execution path that charges no compression makes no HASH. -/
theorem zero_path (im : Image) (h : Hash) (P : Query → Prop) :
    ∀ n s, (evalWithAnswerFn h (Riscv.execute im n s)).compressions = 0 →
      PathAll h P (Riscv.execute im n s) := by
  intro n
  induction n with
  | zero => intro s _; trivial
  | succ n ih =>
    intro s
    unfold Riscv.execute
    split
    · intro _; trivial
    · split
      · intro hz
        exfalso
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hz
        change ((evalWithAnswerFn h (Riscv.execute im n _)).charge _
          (hashInput s).blocks).compressions = 0 at hz
        simp only [Execution.charge, Query.blocks] at hz
        omega
      · split <;> intro _ <;> trivial
    · split
      · intro _; trivial
      · rename_i next _
        intro hz
        rw [pathAll_bind]
        refine ⟨ih next ?_, trivial⟩
        rw [evalWithAnswerFn_bind] at hz
        change ((evalWithAnswerFn h (Riscv.execute im n next)).charge _ 0).compressions = 0 at hz
        simp only [Execution.charge] at hz
        omega

theorem zero_clean {k d : Nat} (r : Runs m h u v k d 0) (P : Query → Prop) :
    CleanRuns m.image h P u v k := by
  have e := r 0
  rw [Nat.zero_add] at e
  intro fuel hv
  rw [Nat.add_comm]
  apply path_split k u fuel
  · apply zero_path
    rw [e]
    rfl
  · intro y _ ey
    rw [e] at ey
    change v = y at ey
    subst ey
    exact hv

theorem Loaded.right_clean (r : Loaded m h seed ra sp s) : Clean m.image h Off s 86 := by
  obtain ⟨_,_,_,t,steps,tip,_,_⟩ := r.right_entry
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signer
  have sim := tip.ready.saved code tip.pc tip.space (m := 1) (by unfold Fits; decide) tip.modulus
  have hoff : Off (TopHash.packet (TopHash.tipWords t)) := hash_outside t _ (.inr rfl)
    (by rw [tip.header]; exact .inr (.inr (.inl (by decide))))
  obtain ⟨_,clean,_,_⟩ := clean_of_sim (h := h) (cost := ⟨62,209,1,1⟩)
    (Post := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a (TopHash.nonce t) 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) (pathAll_hQuery _ hoff)
  exact Uniform2754.StatusPath.Clean.steps steps clean.clean

/-- NAMED INPUT. `Loaded.first_table`, with the header word of the first pair outside. -/
def FirstHeader (m : Mode) (h : Hash) (s : MachineState) : Prop :=
  ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w ∧
    TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.header w).toNat % 4096 = 512

theorem third_clean (r : Loaded m h seed ra sp s) (hf : FirstHeader m h s) : ThirdClean m h s := by
  intro v i run _
  obtain ⟨u0,right,_⟩ := r.right_entry
  obtain ⟨w,k,first,hk,pair,ports,space,hd⟩ := hf
  have c1 : CleanRuns m.image h Off s u0 86 := retarget r.right_clean right
  have c2 : CleanRuns m.image h Off u0 w (19+k) :=
    zero_clean (runs_sub (d := 19+k) (e := 0) right (runs_cast first (by omega) (by omega) rfl)) _
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : w.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pair.pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  have hoff : Off (TopHash.packet (TopHash.pairWords w)) := hash_outside w _ (.inl rfl)
    (.inr (.inr (.inr (.inr (.inl hd)))))
  obtain ⟨x,c3,ex,_⟩ := clean_of_sim (h := h) (cost := ⟨43,190,1,1⟩)
    (Post := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved w v a (w.getReg .x17) (w.getReg .x18) 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) (pathAll_hQuery _ hoff)
  have sx : Runs m h s x (148+k) (442+k) 2 :=
    runs_cast (LeafAll.join first (show Runs m h w x 43 190 1 from ex)) (by omega) (by omega) rfl
  have c4 : CleanRuns m.image h Off x v (57+i-k) :=
    zero_clean (runs_sub (d := 57+i-k) (e := 0) sx (runs_cast run (by omega) (by omega) rfl)) _
  have all := ((c1.trans c2).trans c3).trans c4
  have e : 86 + (19 + k) + 43 + (57 + i - k) = 205 + i := by omega
  exact (e ▸ all).clean

theorem Loaded.fifth_clean_header (r : Loaded m h seed ra sp s) (hf : FirstHeader m h s) :
    ∃ v t u z k, Runs m h s z (603+k) (1485+k) 6 ∧ k ≤ 30 ∧
      FourthSeek m h s v k ∧ SecondInsertion m h s v t u ∧ FifthSeek m h s t u z ∧
      CleanRuns m.image h Off s z (603+k) :=
  r.fifth_clean (third_clean r hf)

#print axioms charge_cancel
#print axioms runs_sub
#print axioms zero_path
#print axioms zero_clean
#print axioms Loaded.right_clean
#print axioms third_clean
#print axioms Loaded.fifth_clean_header
end Alias29.U2752.HT3.Launch
