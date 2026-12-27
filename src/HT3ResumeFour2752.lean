import HT3ResumeThree2752

/-! Frame 4 can still have outstanding work after frame 5. Carry the
updated END through its batch into the frame-2 reads and leave the
suspended frame-3 pass intact until frame 4 finishes. -/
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

open Grandchild (Installed)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

def watched (l : Level) :=
  [l.kid,l.kid+64,l.kid+44,l.kid+108,l.f+24,l.f+28]

theorem Ready.keep (a : Ready l s) (keep : ∀ q ∈ watched l, read t q = read s q) : Ready l t := by
  have x := keep l.kid (by simp [watched])
  have y := keep (l.kid+64) (by simp [watched])
  have u := keep (l.kid+44) (by simp [watched])
  have v := keep (l.kid+108) (by simp [watched])
  have st : step l t = step l s := keep _ (by simp [watched])
  have cu : cur l t = cur l s := keep _ (by simp [watched])
  exact ⟨⟨x.symm ▸ a.first,y.symm ▸ a.second,u.symm ▸ a.stop,v.symm ▸ a.last,
    by rw [total,x,y,u,v]; exact a.length⟩,by rw [st]; exact a.bound,
    by rw [st,cu]; exact a.cursor⟩

variable {z : Grandchild.Sizes}

def raised (z : Grandchild.Sizes) (n : Nat) (hi : n ≤ 1492) : Grandchild.Sizes :=
  { z with old4 := n, four := hi }

theorem Kept.installed (e : Kept .four s t) (p : Installed s ra) : Installed t ra := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  have ok : ∀ q ∈ Grandchild.extra, Away .four q := by decide
  exact ⟨e.initial p.initial,init,before,heap,fun q h => (e.mem _ (ok q h)).trans (same q h)⟩

theorem input (e : Kept .four s t) (a : Grandchild.Input s z)
    (v : Active .four t ra n) : Grandchild.Input t (raised z n v.bound) := by
  have far : Level.four.start+32*Level.four.cap = 0x1c82f0 := rfl
  refine ⟨⟨(e.mem _ (by decide)).trans a.count2,(e.mem _ (by decide)).trans a.count3,
    (e.mem _ (by decide)).trans a.complete5,(e.mem _ (by decide)).trans a.used5,
    (e.mem _ (by decide)).trans a.used6,(e.mem _ (by decide)).trans a.used7,
    e.slots (j := z.n5) a.rows5 (by have := z.rows5; omega),
    e.slots (j := z.n6) a.rows6 (by have := z.rows6; omega),
    e.slots (j := z.n7) a.rows7 (by have := z.rows7; omega),?_,?_⟩,
    v.frame,by rw [v.mode]; decide,v.count,
    (e.mem _ (by decide)).trans a.used8,(e.mem _ (by decide)).trans a.used9,
    e.slots (j := z.n8) a.rows8 (by have := z.rows8; omega),
    e.slots (j := z.n9) a.rows9 (by have := z.rows9; omega)⟩
  · rw [PendingRead.step,e.mem _ (by decide)]; exact a.bound
  · rw [PendingRead.step,PendingRead.cur,e.mem _ (by decide),e.mem _ (by decide)]
    exact a.cursor

def after4 (z : Grandchild.Sizes) :=
  fullLimit 1492 ((z.n9+1)*z.n8) + (budget (2984+7183)+after3 z)

def blocks4 (z : Grandchild.Sizes) := 1492 + ((7183-z.r) + (21549-z.k))

theorem batch4 (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (v : Grandchild.Input s z) (a : Ready .three s) :
    Run im s ra (after4 z) (blocks4 z) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  refine weaken (Run.batch_then code pc (v.batch p.initial (Grandchild.header heap same))
    (bound := budget (2984+7183)+after3 z) (cap := (7183-z.r) + (21549-z.k)) ?_)
    (Nat.add_le_add_right (full_limit z.layout z.four) _) le_rfl
  intro t ys c out
  obtain ⟨here,q,mem⟩ := Grandchild.transfer heap same p.initial v out
  have ok : ∀ i ∈ watched .three, 0x92000 ≤ i ∧ i%4=0 ∧ i < 0x92200 ∧
      i ≠ 0x92104 ∧ i ≠ 0x9212c ∧ i ≠ 0x92134 := by decide
  exact three code ret here q (a.keep (fun i h => mem.field _ (ok i h)))

theorem four (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (p : Installed s ra) (v : Grandchild.Input s z)
    (mode : s.getReg .x7 = 1) (lim : read s 0x92108 = 0x1c82f0)
    (a : Ready .four s) (d : Ready .three s) :
    Run im s ra (budget (2984+1492)+after4 z) (1492-z.old4 + blocks4 z) := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have h := Grandchild.header heap same
  have active : Active .four s ra z.old4 :=
    ⟨p.initial.control,v.frame,mode,⟨h.start,lim,h.kids,h.parent,h.modulus⟩,v.count,z.four,a⟩
  refine drain code pc active ?_
  intro t m here live e
  have ok : ∀ q ∈ watched .three, Away .four q := by decide
  exact batch4 (z := raised z m live.bound) code ret here (e.installed p) (input e v live)
    (d.keep (fun q h => e.mem _ (ok q h)))

#print axioms Ready.keep
#print axioms input
#print axioms batch4
#print axioms four
end Alias29.U2752.HT3.Resume
