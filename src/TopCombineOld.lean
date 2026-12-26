import TopCombineRows

/-! The first old record whose two child pointers match can be reused.
The right pointer is tested only when the left pointer agrees. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {im : Image} {base : Word} {s t u : MachineState}

structure Stable (s t : MachineState) : Prop extends Row s t where
  right : t.getReg .x31 = s.getReg .x31
  ptrL : t.getReg .x17 = s.getReg .x17
  ptrR : t.getReg .x18 = s.getReg .x18

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨a.toRow.trans b.toRow, b.right.trans a.right, b.ptrL.trans a.ptrL, b.ptrR.trans a.ptrR⟩

theorem offer (c : Code im base) (pc : s.pc = loc base 332)
    (root : s.getReg .x4 = s.getReg .x6) :
    Steps im s 1 1 (s.setPC (loc base 368)) := by
  have run := c.test 332 368 .eq .x4 .x6 rfl pc
  rw [CmpOp.eval, if_pos (beq_iff_eq.mpr root)] at run
  exact run

theorem old_start (c : Code im base) (pc : s.pc = loc base 332)
    (nonroot : s.getReg .x4 ≠ s.getReg .x6) (f : span (s.getReg .x4) 64) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = loc base 335 ∧ Stable s t ∧
      t.getReg .x8 = read s (s.getReg .x4 + 0) ∧ t.getReg .x9 = read s (s.getReg .x4 + 44) := by
  have run := c.test 332 368 .eq .x4 .x6 rfl pc
  rw [CmpOp.eval, if_neg (mt beq_iff_eq.mp nonroot)] at run
  let a := s.setPC (loc base 333)
  let b := (a.setReg .x8 (read s (s.getReg .x4 + 0))).setPC (loc base 334)
  have first : Steps im a 1 1 b := c.load 333 .x8 .x4 0 rfl rfl
    (f.access 0 (by decide) (by decide))
  have last := c.load 334 .x9 .x4 44 rfl (s := b) rfl (f.access 44 (by decide) (by decide))
  refine ⟨_, (run.trans first).trans last, rfl, ⟨⟨⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

def before (s : MachineState) := (s.getReg .x8).ult (s.getReg .x9)

theorem new_pair (c : Code im base) (pc : s.pc = loc base 335) (done : before s = false) :
    Steps im s 1 1 (s.setPC (loc base 240)) := by
  have run := c.test 335 240 .geu .x8 .x9 rfl pc
  rw [if_pos (by change (!before s) = true; rw [done]; rfl)] at run
  exact run

def agrees (s : MachineState) (p : Word) :=
  read s (p + 16) = s.getReg .x17 ∧ read s (p + 20) = s.getReg .x18

def ticks (s : MachineState) (p : Word) := if read s (p + 16) = s.getReg .x17 then 7 else 5

private theorem test_left (c : Code im base) (pc : s.pc = loc base 335)
    (live : before s = true) (slot : span (s.getReg .x8) 32) :
    ∃ t, Steps im s 3 3 t ∧
      t.pc = loc base (if read s (s.getReg .x8 + 16) != s.getReg .x17 then 340 else 338) ∧
      Stable s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 := by
  have run := c.test 335 240 .geu .x8 .x9 rfl pc
  rw [if_neg (by change ¬ (!before s) = true; rw [live]; decide)] at run
  let a := s.setPC (loc base 336)
  let b := (a.setReg .x13 (read s (s.getReg .x8 + 16))).setPC (loc base 337)
  have load : Steps im a 1 1 b := c.load 336 .x13 .x8 16 rfl rfl
    (slot.access 16 (by decide) (by decide))
  have branch := c.test 337 340 .ne .x13 .x17 rfl (s := b) rfl
  refine ⟨_, (run.trans load).trans branch, rfl, ⟨⟨⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem test_right (c : Code im base) (pc : s.pc = loc base 338)
    (slot : span (s.getReg .x8) 32) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = loc base (if read s (s.getReg .x8 + 20) == s.getReg .x18 then 342 else 340) ∧
      Stable s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 := by
  let a := (s.setReg .x13 (read s (s.getReg .x8 + 20))).setPC (loc base 339)
  have load : Steps im s 1 1 a := c.load 338 .x13 .x8 20 rfl pc
    (slot.access 20 (by decide) (by decide))
  have branch := c.test 339 342 .eq .x13 .x18 rfl (s := a) rfl
  refine ⟨_, load.trans branch, rfl, ⟨⟨⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem next_old (c : Code im base) (pc : s.pc = loc base 340) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = loc base 335 ∧ Stable s t ∧
      t.getReg .x8 = s.getReg .x8 + 32 ∧ t.getReg .x9 = s.getReg .x9 := by
  let a := (s.setReg .x8 (s.getReg .x8 + 32)).setPC (loc base 341)
  have inc : Steps im s 1 1 a := c.add 340 .x8 .x8 32 rfl pc
  have jump := c.jump 341 335 rfl (s := a) rfl
  refine ⟨_, inc.trans jump, rfl, ⟨⟨⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem old_hit (c : Code im base) (pc : s.pc = loc base 335) (live : before s = true)
    (slot : span (s.getReg .x8) 32) (hit : agrees s (s.getReg .x8)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = loc base 342 ∧ Stable s t ∧ t.getReg .x8 = s.getReg .x8 := by
  obtain ⟨u, test, here, same, ptr, _⟩ := test_left c pc live slot
  rw [if_neg (by rw [hit.1]; simp)] at here
  obtain ⟨v, cmp, next, keep, pos, _⟩ := test_right c here (by rw [ptr]; exact slot)
  rw [ptr, same.read, same.ptrR, if_pos (beq_iff_eq.mpr hit.2)] at next
  exact ⟨v, test.trans cmp, next, same.trans keep, pos.trans ptr⟩

theorem old_skip (c : Code im base) (pc : s.pc = loc base 335) (live : before s = true)
    (slot : span (s.getReg .x8) 32) (miss : ¬ agrees s (s.getReg .x8)) :
    let k := ticks s (s.getReg .x8)
    ∃ t, Steps im s k k t ∧ t.pc = loc base 335 ∧ Stable s t ∧
      t.getReg .x8 = s.getReg .x8 + 32 ∧ t.getReg .x9 = s.getReg .x9 := by
  obtain ⟨u, test, here, same, ptr, lim⟩ := test_left c pc live slot
  unfold ticks
  split
  · rename_i hit
    rw [if_neg (by rw [hit]; simp)] at here
    obtain ⟨v, cmp, next, keep, pos, last⟩ := test_right c here (by rw [ptr]; exact slot)
    have bad : read s (s.getReg .x8 + 20) ≠ s.getReg .x18 := fun h => miss ⟨hit,h⟩
    rw [ptr, same.read, same.ptrR, if_neg (mt beq_iff_eq.mp bad)] at next
    obtain ⟨w, inc, back, frame, endPos, endLim⟩ := next_old c next
    rw [pos, ptr] at endPos
    exact ⟨w, (test.trans cmp).trans inc, back, (same.trans keep).trans frame,
      endPos, (endLim.trans last).trans lim⟩
  · rename_i bad
    rw [if_pos (bne_iff_ne.mpr bad)] at here
    obtain ⟨w, inc, back, frame, endPos, endLim⟩ := next_old c here
    rw [ptr] at endPos
    exact ⟨w, test.trans inc, back, same.trans frame, endPos, endLim.trans lim⟩

#print axioms offer
#print axioms old_start
#print axioms new_pair
#print axioms old_hit
#print axioms old_skip
end Alias29.U2752.TopCombine
