import VerifierPlainLoader

/-! Uniform and profile-specific budgets from the loaded verifier to
the end of the plain HT0 chains. The exact run and the continuation
lemmas retain the split between the plain and remaining calls. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

theorem ht0 :
    1 + newV 0 = 436 ∧ budget 0 (newV 0) = 21926 ∧
    LayerDraw.rankAllowance 0 + 142 + Plain.instructions (layer 0).plain (newV 0) = 21147 ∧
    LayerDraw.rankAllowance 0 + 184 = 12308 := by decide +kernel

theorem prices : ∀ k : Fin 4,
    let i := LoadedPath.maxSteps k + 21147
    let o := LoadedPath.maxOrdinary k + 21926
    let b := LoadedPath.blocks k + 436
    (i,o,b,o + ORACLE_QUERY_RISCV_CYCLES * b) =
      [(99937,136713,985,264763), (99999,136786,986,264966),
       (99999,136786,986,264966), (100061,136859,987,265169)].getD k.val (0,0,0,0) := by
  decide +kernel

theorem AtPlain.bounds {z s u : MachineState} {input : ShrincsGolf.Input size .verify}
    {a : Accepted} {w : Wire.Sig2752 (profileIndex a)} {h : Hash} {v : Draw.Entry 0}
    (d : AtPlain z s u input a w h v) :
    let x := first h a w
    steps 0 x v ≤ 21147 ∧ ordinary 0 x v ≤ 21926 ∧ 1 + calls 0 v ≤ 436 := by
  have total : calls 0 v ≤ newV 0 := Nat.le.intro d.pass.total
  obtain ⟨hi,ho⟩ := d.toDone.cost
  refine ⟨hi.trans ?_,ho.trans ?_,(Nat.add_le_add_left total 1).trans_eq ht0.1⟩
  · rw [← ht0.2.2.1, show (0 : Fin 4).val = 0 by rfl]
    unfold Plain.instructions
    omega
  · rw [← ht0.2.1]
    unfold budget
    omega

/-- Both draw and post-decoder HALTs use only their own prefix.
This variant keeps the profile-specific owner charges. -/
theorem parsed (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let k := profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
      FixedSegment image h (fun u => ∃ s v, AtPlain z s u input a w h v) z
        (LoadedPath.blocks k + 436) (LoadedPath.maxOrdinary k + 21926) := by
  intro a k z w ok
  obtain ⟨s,i,o,r,_,ho,front⟩ := LoadedPath.from_loader kg sg input h g w ok
  refine (front.segment.weaken le_rfl ho).bind (b' := 436) (o' := 21926) ?_
  rintro _ rfl
  have tail := (segment (entry r) r.records h).weaken ht0.1.le ht0.2.1.le
  refine tail.bind (b' := 0) (o' := 0) ?_
  rintro u ⟨v,d⟩
  exact .next ⟨s,v,d,r⟩

def Ready (z : MachineState) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (u : MachineState) : Prop :=
  ∃ (g : good (Locate.answer h input)) (w : Wire.Sig2752 (profileIndex ⟨Locate.answer h input,g⟩)),
    Wire.unpack _ input.2.2 = some w ∧ ∃ s v, AtPlain z s u input ⟨Locate.answer h input,g⟩ w h v

/-- No digest, signature or draw precondition. Only surviving inputs
reach the pair writer with a typed bank of twelve endpoints. -/
theorem all_inputs (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    FixedSegment image h (Ready z input h) z 987 136859 := by
  refine (LoadedPath.all_inputs kg sg input h).bind (b' := 436) (o' := 21926) ?_
  rintro s ⟨g,w,ok,r⟩
  have tail := (segment (entry r) r.records h).weaken ht0.1.le ht0.2.1.le
  refine tail.bind (b' := 0) (o' := 0) ?_
  rintro u ⟨v,d⟩
  exact .next ⟨g,w,ok,s,v,d,r⟩

#print axioms ht0
#print axioms prices
#print axioms AtPlain.bounds
#print axioms parsed
#print axioms all_inputs
end Alias29.U2752.Verifier.FirstPlain
