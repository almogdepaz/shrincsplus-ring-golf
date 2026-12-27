import HT3LaunchRetry2752

/-! Recover the previous successful STEP-one draw at frame 256.
The higher frames leave both the cursor and the right START in place. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s o t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem Decision64.saved (d : Decision64 m h s t u v x z)
    (b : SecondInsertion m h s o t u) (old : SavedDraw o) : SavedDraw z := by
  obtain ⟨_,_,_,_,_,_,earlier,_,asc,_,_,_,_,_,_,down,_⟩ := d.before.seek.trace
  apply old.move
  intro q hq
  refine (d.compared.keep q ?_).trans ((d.before.group.preserved.keep q ?_ ?_ ?_).trans
    ((congrFun down.mem q).trans ((asc.keep q ?_).trans
      ((earlier.join.keep q ?_ ?_ (.inr ?_) (.inl ?_)).trans
        (b.keep q ?_ ?_ (.inl ?_))))))
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> first | decide | unfold fourthSafe; decide

/-- The witness at the first comparison also remembers the two
live words needed by the first nonempty refill. -/
structure Prepared (m : Mode) (h : Hash) (s x z : MachineState) : Prop where
  saved : SavedDraw z
  marks : ∀ q, Retained.Bank q → z.getMem q = s.getMem q
  trace : ∃ o t u v k, FourthSeek m h s o k ∧ SecondInsertion m h s o t u ∧
    Decision64 m h s t u v x z

theorem prepare (r : Loaded m h seed ra sp s) :
    ∃ x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧ Prepared m h s x z := by
  obtain ⟨o,k,front,le,old,a⟩ := r.fourth_seek_saved
  obtain ⟨t,u,right,b⟩ := a.second_insert r
  obtain ⟨v,up,fifth⟩ := b.fifth a r
  obtain ⟨x,z,path,d⟩ := decide64 fifth r
  have run := LeafAll.join (LeafAll.join front right) (LeafAll.join up path)
  refine ⟨x,z,k,LeafAll.price_eq run (by omega) (by omega) rfl,le,d.saved b old,?_,o,t,u,v,k,a,b,d⟩
  intro q bank
  exact (d.marks q bank).trans ((fifth.marks q bank).trans
    ((b.marks q bank).trans (a.marks q bank)))

def renewed := (addr 256+24) :: refillWrites

structure Reload (m : Mode) (s z y : MachineState) : Prop
    extends Seeking m s y renewed 512 where
  step : word y (addr 256) 24 = 2
  cursor : word y (addr 256) 28 = 0
  right : word y (addr 513) 0 = 0x4bbcb8
  keep : ∀ q, q ≠ addr 128+24 → q ≠ addr 256+24 → y.getMem q = z.getMem q
  trace : ∃ p q, Steps m.image z 66 66 p ∧ Retry m s z p ∧ SavedDraw p ∧
    Steps m.image p 30 30 q ∧ Drained m s p q refillWrites 256 ∧
    Steps m.image q 18 18 y ∧ Kept q y

theorem Prepared.reload (a : Prepared m h s x z) (r : Loaded m h seed ra sp s)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    ∃ y, Steps m.image z 114 114 y ∧ Reload m s z y := by
  obtain ⟨_,_,_,_,_,f,b,d⟩ := a.trace
  obtain ⟨p,up,retry⟩ := d.retry r f b miss
  have saved : SavedDraw p := a.saved.move (fun q hq =>
    retry.keep q (by rintro rfl; exact absurd hq (by decide)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
  have start : word p (addr 512) 0 = 0x4bbb50 := by
    rw [← first_eq,first,retry.live.keep _ (by decide) (by decide) (by unfold refillWrites; decide)]
    exact par.start
  obtain ⟨q,drain,advance⟩ := retry.row.drain retry.toSeeking saved.step
    (by rw [saved.cursor,start]; rfl) (by rw [saved.cursor]; decide)
    (by rw [saved.right]; unfold Span; decide)
  obtain ⟨y,last,next,kept⟩ := advance.down retry.row
  have changed (i : Word) (ne : i ≠ addr 256+24) : y.getMem i = p.getMem i :=
    (congrFun kept.mem i).trans (advance.keep i ne)
  refine ⟨y,(up.trans drain).trans last,next,?_,?_,?_,
    fun i one two => (changed i two).trans (retry.keep i one),p,q,up,retry,saved,drain,advance,last,kept⟩
  · rw [word,MachineState.getMem,kept.mem]; exact advance.step
  · rw [word,MachineState.getMem,kept.mem]; exact advance.cursor
  · rw [word,changed _ (by decide)]; exact saved.right

#print axioms Decision64.saved
#print axioms prepare
#print axioms Prepared.reload
end Alias29.U2752.HT3.Launch.Group
