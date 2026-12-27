import HT3ResumeLoop2752
import HT3FrameFiveKeygen2752

/-! Use the updated frame-3 count in the final two batches. In
particular the frame-2 pending cursor and its two child lengths must
survive all the extra requests on frame 3. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open Grandchild (AtThree)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

theorem Kept.initial (e : Kept l s t) (p : Before.Initial s ra) : Before.Initial t ra := by
  have ok : ∀ q ∈ 0x920f4 :: Before.fixed, Away l q := by cases l <;> decide
  exact p.move ⟨e.regs,e.link,fun q h => e.mem _ (ok q h)⟩

theorem Kept.slots {p j : Nat} (e : Kept l s t) (rows : Before.Slots s p j)
    (ok : l.start+32*l.cap ≤ p ∧ p%4=0 ∧ p+4*j ≤ 2^24) : Before.Slots t p j := by
  have := show l.f+64 ≤ l.start by cases l <;> decide
  have := show 0x2060 ≤ l.start by cases l <;> decide
  intro i lt
  rw [e.mem _ (by unfold Away; omega)]
  exact rows i lt

theorem Kept.two (e : Kept .three s t) (a : PendingRead.Ready s) : PendingRead.Ready t := by
  refine ⟨a.toArrays.move (e.mem _ (by decide)) (e.mem _ (by decide))
    (e.mem _ (by decide)) (e.mem _ (by decide)),?_,?_⟩
  · rw [PendingRead.step,e.mem _ (by decide)]; exact a.smallStep
  · rw [PendingRead.step,PendingRead.cur,e.mem _ (by decide),e.mem _ (by decide)]
    exact a.cursor

def refreshed (z : Before.Counts) (i : Nat) (hi : i ≤ 7183) : Before.Counts :=
  { z with r := i, right := hi }

theorem incoming {z : Before.Counts} (e : Kept .three s t) (a : Before.Incoming s z)
    (v : Active .three t ra i) : Before.Incoming t (refreshed z i v.bound) := by
  have far : Level.three.start+32*Level.three.cap = 0x176618 := rfl
  exact ⟨⟨(e.mem _ (by decide)).trans a.count,
    (e.mem _ (by decide)).trans a.used4,(e.mem _ (by decide)).trans a.used5,
    e.slots (j := z.a) a.rows4 (by have := z.four; omega),
    e.slots (j := z.b) a.rows5 (by have := z.five; omega)⟩,
    v.frame,by rw [v.mode]; decide,v.count,
    (e.mem _ (by decide)).trans a.used6,(e.mem _ (by decide)).trans a.used7,
    e.slots (j := z.c) a.rows6 (by have := z.six; omega),
    e.slots (j := z.d) a.rows7 (by have := z.seven; omega)⟩

/-- Replace the initial record count by capacity in the structural
step estimate. The pending pass can now change that count. -/
def fullLimit (cap m : Nat) :=
  11 + ((7*cap+16)*m + (7*(cap+cap)+58)*cap + (8*cap+10))

theorem full_limit (g : Loop.Layout) (le : g.r ≤ g.cap) :
    Loop.budget g g.cap ≤ fullLimit g.cap (Loop.comparisons g) := by
  have setup : Loop.setup g ≤ 11 := by unfold Loop.setup; split <;> decide
  have scan := Nat.mul_le_mul_right (Loop.comparisons g) (show 7*g.r+16 ≤ 7*g.cap+16 by omega)
  have adds := Nat.mul_le_mul_right g.cap (show 7*(g.r+g.cap)+58 ≤ 7*(g.cap+g.cap)+58 by omega)
  exact Nat.add_le_add setup (Nat.add_le_add (Nat.add_le_add scan adds) le_rfl)

variable {z : Grandchild.Sizes}

def after3 (z : Grandchild.Sizes) :=
  fullLimit 7183 ((z.n7+1)*z.n6) + PendingRead.budget (2984+7183-z.k)

theorem three (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (a : AtThree s ra z n) (ready : Ready .three s) :
    Run im s ra (budget (2984+7183) + after3 z) (7183-z.r + (21549-z.k)) := by
  have h := a.initial.staticWords
  have active : Active .three s ra z.r :=
    ⟨a.initial.control,a.frame,a.mode,⟨h.start3,a.limit,h.kids3,h.parent3,h.modulus⟩,
      a.earlier.count3,z.three,ready⟩
  refine drain code pc active ?_
  intro t i here v e
  have d := incoming e a.input v
  have run := PendingRead.reach code ret here (e.initial a.initial) d (e.two a.ready)
  exact weaken run (Nat.add_le_add_right
    (full_limit (refreshed (z.pack n a.count) i v.bound).three v.bound) _) le_rfl

#print axioms Kept.two
#print axioms incoming
#print axioms full_limit
#print axioms three
end Alias29.U2752.HT3.Resume
