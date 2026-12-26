import Uniform2754TransportBottomDriverOuterPhysicalRetained

/-!
# The adjusted payment: the fee of `docs/reduction/Uniform2754WorkerThreeAdjusted.md`

Definition (3) of the note and the two fields of
`Uniform2754TransportBottomDriverOuterPhysicalRetained.Retained` that it settles.

For a source table `T` the note fixes the meter data at `x.applyAt T` (not at
`x.select R k`): `v = x.applyAt T`, `c = v.observed Q g r h`, `ss = v.cells g r h`,
and reads off the two trimmed flags

    L(T,d) = loss c ss d Network.baseTable T,
    P(T,d) = premium c ss Q T d (x.tag g r h).

`dest c ss T d` is the note's `W(T,d) = (Exchange.move p (T,d)).1` for the schedule
`p U = assignment c ss U (Q-2)`; `coupled_dest` and `dest_unique` are §2.2 and §2.3:
the moved table is coupled to its source, and it is the only table that is.

The fee is 1 on every row the meter already trims (`L + P ≥ 1`) and the kept-win flag
otherwise. `compare` then holds by contradiction: on a kept win the coupled table is
`dest`, so both branches of the fee give one, against the premise `fee T d < 1`.

`Retained.valid` is left to the caller: no choice of fee satisfies it.
-/
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
attribute [local irreducible] frame opening

section Destination
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz)

/-- §2: the table the schedule of `T` installs from the tape `d`. -/
def dest (T : Table) (d : Tape n) : Table :=
  (Exchange.move (fun U => assignment c ss U n) (T,d)).1

/-- §2.2: `dest` is coupled to its source, by `Exchange.spared` and `Exchange.installed`. -/
theorem coupled_dest (T : Table) (d : Tape n) : Coupled c ss T d (dest c ss T d) :=
  ⟨fun k hk => Exchange.spared (assignment c ss T n) (T,d) n k (fun i _ => hk i),
    fun i k e => Exchange.installed (assignment c ss T n) i (T,d) n k i.isLt e⟩

/-- §2.3: and it is the only coupled table, by function extensionality. -/
theorem dest_unique (T : Table) (d : Tape n) (V : Table) (cp : Coupled c ss T d V) :
    V = dest c ss T d := by
  funext key
  by_cases e : ∃ i, (assignment c ss T n).key d i = some key
  · obtain ⟨i,hi⟩ := e
    rw [cp.copied i key hi,(coupled_dest c ss T d).copied i key hi]
  · rw [cp.fixed key (not_exists.mp e),(coupled_dest c ss T d).fixed key (not_exists.mp e)]
#print axioms coupled_dest
#print axioms dest_unique
end Destination

theorem flag_nn (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split
  · exact zero_le_one
  exact le_rfl

namespace Dispatch
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
    (sk : SecretKey) (oracle : Table → Hash) (keep : Table → Prop)

/-- `L + P` at the network `v`: the part of the bill the meter trims away. -/
def charged (v : Network) (T : Table) (d : Tape (Q-2)) : ℚ :=
  loss (v.observed Q g r h) (v.cells g r h) d Network.baseTable T +
    premium (v.observed Q g r h) (v.cells g r h) Q T d (x.tag g r h)

/-- The kept-win flag of the moved table at the network `v`; this is `f (W (T,d))`. -/
def moved (v : Network) (T : Table) (d : Tape (Q-2)) : ℚ :=
  flag (x.wins sk oracle (dest (v.observed Q g r h) (v.cells g r h) T d) ∧
    keep (dest (v.observed Q g r h) (v.cells g r h) T d))

/-- Definition (3) of the note, at the network `v`. -/
def feeOn (v : Network) (T : Table) (d : Tape (Q-2)) : ℚ :=
  if 1 ≤ x.charged g r h v T d then 1 else x.moved g r h sk oracle keep v T d

/-- Definition (3) of the note: a fee of the allowed parameters `T` and `d` only. -/
def adjustedFee (T : Table) (d : Tape (Q-2)) : ℚ :=
  x.feeOn g r h sk oracle keep (x.applyAt T) T d

theorem feeOn_nn (v : Network) (T : Table) (d : Tape (Q-2)) :
    0 ≤ x.feeOn g r h sk oracle keep v T d := by
  unfold feeOn
  split
  · exact zero_le_one
  exact flag_nn _

theorem adjustedFee_nn (T : Table) (d : Tape (Q-2)) :
    0 ≤ x.adjustedFee g r h sk oracle keep T d :=
  x.feeOn_nn g r h sk oracle keep _ T d

/-- §3: at a kept win the fee is one, in both branches of (3). The network is given as `v`
with `x.applyAt T = v`, so that nothing here elaborates a membership in `chunk`. -/
theorem feeOn_eq_one (v : Network) (T : Table) (hu : x.applyAt T = v) (d : Tape (Q-2)) (W : Table)
    (cp : Coupled (v.observed Q g r h) (v.cells g r h) T d W)
    (win : x.wins sk oracle W ∧ keep W) :
    x.adjustedFee g r h sk oracle keep T d = 1 := by
  have e : dest (v.observed Q g r h) (v.cells g r h) T d = W :=
    (dest_unique (v.observed Q g r h) (v.cells g r h) T d W cp).symm
  unfold adjustedFee
  rw [hu]
  unfold feeOn moved
  split
  · rfl
  rw [e]
  unfold flag
  rw [if_pos win]

set_option maxRecDepth 16000 in
/-- §3: the record of the note. `valid` stays with the caller. -/
def adjustedRetained
    (valid : ∀ U, x.wins sk oracle U ∧ keep U → (x.applyAt U).Valid sk oracle U) :
    x.Retained g r h where
  sk := sk
  oracle := oracle
  keep := keep
  fee := x.adjustedFee g r h sk oracle keep
  nn U d := x.adjustedFee_nn g r h sk oracle keep U d
  valid := valid
  compare := by
    intro R k
    have un := x.uniform R k
    dsimp only at un ⊢
    -- as in `keptRecord`: keep the chunk opaque, or `whnf` enumerates the finset of tables.
    generalize chunk x.status R k = S at un ⊢
    intro T hT d W _ cp _ low win
    exact absurd
      (x.feeOn_eq_one g r h sk oracle keep (x.select R k) T (un T hT) d W cp win) (ne_of_lt low)
#print axioms feeOn_eq_one
#print axioms adjustedRetained
end Dispatch
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
