import VerifierDrawEntry

/-! A continuation for every reply to the one-block HASH. The evaluated
gate fixes the same endpoint as the ordinary instructions after the
query, by comparing the state with zero continuation fuel. -/
namespace Alias29.U2752.Verifier.DrawEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open Uniform2752.CountScreen.Draw (read decode)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
open OracleComp
open Uniform2752.CountScreen.Draw (decode_none)

variable {s t : MachineState} {a : Accepted} {l : Fin 4} {p : Pair}

private theorem branchSteps {u : MachineState} {ans : BitVec 256} (e : Entry s a l p)
    (d : DrawArithmetic.Output (LayerDraw.loadedRow s ans) u l (read ans)) :
    ∃ v, Steps image u 2 2 v := by
  have ptr := (d.regs .x4 (by decide)).trans (e.draw.frame ans).ptr
  have ok : LayerDraw.threshold.res.obligs u := by
    simp only [Result.obligs,LayerDraw.threshold.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rcases LayerDraw.cases4 l with rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,symRun_sound LayerDraw.threshold (LayerDraw.partAt 56 2 (by decide))
    u (show u.pc = 8400 from d.pc) ok⟩

theorem Entry.tail (e : Entry s a l p) (ans : BitVec 256) :
    let x := read ans
    ∃ t, Steps image (LayerDraw.reply s ans) (3 + (DrawArithmetic.instructions l x + 2))
        (3 + (DrawArithmetic.cycles l x + 2)) t ∧
      LayerDraw.Gate s t l x ∧ RegsPreserved LayerDraw.clobber s t := by
  obtain ⟨u,div,out⟩ := e.draw.divide ans
  obtain ⟨v,br⟩ := branchSteps e out
  have run := div.trans br
  obtain ⟨t,g,regs,eval⟩ := e.draw.gate (fun _ => ans)
  have eq := eval 0
  rw [LayerDraw.instructions,Nat.add_comm 27,← Nat.add_assoc,e.draw.receive (fun _ => ans),
    run.execute,evalWithAnswerFn_map] at eq
  have same : v = t := by
    simp only [Riscv.execute,evalWithAnswerFn_pure] at eq
    exact congrArg Execution.state eq
  subst t
  exact ⟨_,(e.draw.loads ans).trans run,g,regs⟩

private theorem stop {post : MachineState → Prop} (pc : t.pc = 8408) :
    Segment image post t 0 3 := by
  have atFail := LayerDraw.partAt 58 3 (by decide)
  have st := symRun_sound LayerDraw.fail atFail t pc trivial
  have op := symRun_ecall LayerDraw.fail atFail t trivial rfl
  exact .steps st (.stop op rfl)

theorem Entry.segment {post : MachineState → Prop} (e : Entry s a l p)
    (next : ∀ (ans : BitVec 256) t, LayerDraw.Gate s t l (read ans) →
      RegsPreserved LayerDraw.clobber s t → decode l.val (read ans) ≠ none → post t) :
    Segment image post s 1 69 := by
  have q := e.atHash
  have one : (hashInput (LayerDraw.call s)).blocks = 1 := by rw [q.input]; rfl
  refine .steps (o := 46) e.draw.steps ?_
  rw [← one]
  refine .hash (b := 0) (o := 46) q.op q.mode q.valid ?_
  intro ans
  obtain ⟨t,st,g,regs⟩ := e.tail ans
  have cost := LayerDraw.charges l (read ans)
  simp only [LayerDraw.cycles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cost
  refine (Segment.steps st (o := 3) ?_).weaken (Nat.le_refl 0) (by omega)
  by_cases bad : decode l.val (read ans) = none
  · exact stop (g.pc.trans (if_neg (Nat.not_lt.mpr ((decode_none l.isLt _).mp bad))))
  · exact (Segment.next (next ans t g regs bad)).weaken (Nat.le_refl 0) (by decide)

#print axioms Entry.tail
#print axioms Entry.segment
end Alias29.U2752.Verifier.DrawEntry
