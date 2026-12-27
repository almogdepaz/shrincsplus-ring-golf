import Uniform2754StatusWired
import Uniform2754ImagesFill
import HonestSaltWire
/-!
# Status §2.2: the exterior and the filler as definitions

`extAt`: the installed exterior (`install` on D, `extend D ∅` off D). `valAt`: `2^92 aₘ + rₘ` on
the seed request of m (made from the initial signing state zₘ), `Y m x = combined i H m x` on
`msg x m`, and the exterior elsewhere. `am_sub`: the actual A ∪ M (`AMAt`) lies in `SeedOrMsg`.
`val_off`: the filler is the exterior off A ∪ M. `oracle_is_He`: the oracle of `valid_wired`
at these definitions is the note's Hₑ.
-/
set_option autoImplicit false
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
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)





namespace Outer
namespace Joint
namespace Services
namespace StatusClasses

/-! ## The exterior and the filler of §2.2 -/

/-- The seed request of A at sk, m: the request made from the initial signing state zₘ. -/
def seedReq (sk : SecretKey) (m : Message) : Query :=
  _root_.Alias29.Contest.SaltWire.seed (initialState _root_.Alias29.U2752.images2752 .sign (sk, m))

/-- The actual seed and message requests at sk: the note's A ∪ M. -/
def AMAt (sk : SecretKey) (q : Query) : Prop :=
  (∃ m, q = seedReq sk m) ∨ ∃ p : Message × Salt, q = Strong2754.Fresh.locate p

/-- The installed exterior of §2.2: the installation on D (values on C by `install`, all other
entries of D unchanged by `untouched`), extended by `extend D ∅` off D. -/
def extAt {K : Type} (D : Finset Query) (seedOf : K → BitVec 128)
    (cover : ∀ k a, _root_.Alias29.U2754.Images.request (seedOf k) a ∈ D)
    (raw : K → _root_.Alias29.U2754.Images.RawTable) (z : K → ↥D → BitVec 256) (k : K) : Hash :=
  _root_.Alias29.Contest.extend D ∅
    (_root_.Alias29.U2754.Images.install (seedOf k) D (cover k) (raw k) (z k))

/-- The filler of §2.2: `2^92 aₘ + rₘ` on the seed request of m, `Y m x` with
`Y = combined i H` on the message request `msg x m`, and the exterior elsewhere. -/
def valAt {K : Type} (skAt : K → SecretKey) (ext : K → Hash) (a : K → Message → ℕ)
    (k : K) (i : FibTab) (r : Starts) (H : DigTab) : Hash := fun q =>
  if hA : ∃ m, q = seedReq (skAt k) m then
    BitVec.ofNat 256 (2^92 * a k (Classical.choose hA) + (r (Classical.choose hA)).val)
  else if hM : ∃ p : Message × Salt, q = Strong2754.Fresh.locate p then
    BitVec.ofFin (Strong2754.Fresh.combined i H (Classical.choose hM).1 (Classical.choose hM).2)
  else ext k q

theorem addr_one (w : ℕ → BitVec 64) :
    addr (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl w) < 2^512 := by
  unfold addr
  have h0 : (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl w).1 = 0 := rfl
  rw [if_pos h0]
  exact BitVec.isLt _

/-- A ∪ M lies in `SeedOrMsg`: word zero 2 for seeds, 3 for messages. -/
theorem am_sub (sk : SecretKey) (q : Query) (h : AMAt sk q) : SeedOrMsg q := by
  rcases h with ⟨m, rfl⟩ | ⟨p, rfl⟩
  · unfold seedReq _root_.Alias29.Contest.SaltWire.seed _root_.Alias29.Contest.SaltWire.block
    exact ⟨addr_one _, Or.inl (by rw [addr_mkQuery_one]; rfl)⟩
  · unfold Strong2754.Fresh.locate Short2755.Primary.RootGame.Alias29.External.Projection.msg
    exact ⟨addr_one _, Or.inr (by rw [addr_mkQuery_one]; rfl)⟩

/-- The filler is the exterior off A ∪ M, so the auditor's agreement hypothesis holds. -/
theorem val_off {K : Type} (skAt : K → SecretKey) (ext : K → Hash) (a : K → Message → ℕ)
    (k : K) (i : FibTab) (r : Starts) (H : DigTab) (q : Query) (hq : ¬ AMAt (skAt k) q) :
    valAt skAt ext a k i r H q = ext k q := by
  unfold valAt
  rw [dif_neg (fun h => hq (Or.inl h)), dif_neg (fun h => hq (Or.inr h))]

set_option maxRecDepth 100000 in
/-- §2.2 for the oracle of `valid_wired`: with the installed exterior and the filler above it is
Hₑ(U,r,Y) = U on L, `val` on A ∪ M, the installed exterior on the rest of D and `extend D ∅`
off D. -/
theorem oracle_is_He {K : Type} (D : Finset Query) (seedOf : K → BitVec 128)
    (cover : ∀ k a, _root_.Alias29.U2754.Images.request (seedOf k) a ∈ D)
    (raw : K → _root_.Alias29.U2754.Images.RawTable) (z : K → ↥D → BitVec 256)
    (skAt : K → SecretKey) (a : K → Message → ℕ)
    (k : K) (i : FibTab) (r : Starts) (H : DigTab) (U : Table) :
    oracleAt (baseAt (extAt D seedOf cover raw z) (fun _ => SeedOrMsg)
        (valAt skAt (extAt D seedOf cover raw z) a)) k i r H U =
      overlay (rebase (extAt D seedOf cover raw z k) (AMAt (skAt k))
        (valAt skAt (extAt D seedOf cover raw z) a k i r H)) U := by
  unfold oracleAt baseAt
  rw [rebase_super (extAt D seedOf cover raw z k) (valAt skAt (extAt D seedOf cover raw z) a k i r H)
    (AMAt (skAt k)) SeedOrMsg (am_sub (skAt k))
    (fun q _ hq => val_off skAt _ a k i r H q hq)]

#print axioms am_sub
#print axioms val_off
#print axioms oracle_is_He

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
