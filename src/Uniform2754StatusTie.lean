import Uniform2754StatusExterior
/-!
# Status §2.2–§2.3, §5.2: tying the network to the installed exterior

`wiredNet c ss fb src pk` is the network of §3.2 on `images2752.sizes`: its programs are those of
`images2752`, and its key is `pk`. `keyAt ke skAt ext k` is the key that the key evidence gives at
the oracle `ext k`. `valid_ext`: with `ext = extAt D seedOf cover raw z` (the installation on D
and `extend D ∅` off D), `val = valAt skAt ext a`, and the networks `wiredNet .. (keyAt ke skAt ext k)`,
`valid_wired` holds with `hsz`, `hpg` and `hpk` discharged by construction. The inputs left are
`ke`, `hplan` and `htree`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`.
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
open _root_.Alias29.U2752 (KeyEvidence images2752)

/-- The network of §3.2 with the programs of `images2752` and key `pk`. -/
def wiredNet (c : Common images2752.sizes) (ss : Place → Spec images2752.sizes)
    (fb : Feed images2752.sizes)
    (src : ∀ p, let s := ss p
      Data → Cursor (Owner s.m) (Book s.m) → (Owner s.m × Coord → Finset Label) →
        Channel images2752.sizes (Owner s.m × Coord))
    (pk : PublicKey) : Network :=
  ⟨images2752.sizes, { c with pg := _root_.Alias29.Contest.machinePrograms images2752, pk := pk },
    ss, fb, src⟩

/-- The key that the key evidence gives at the oracle `ext k`. -/
def keyAt {K : Type} (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (skAt : K → SecretKey) (ext : K → Hash) (k : K) : PublicKey :=
  evalWithAnswerFn (ext k) (ke.plan.root
    ((evalWithAnswerFn (ext k) (ke.plan.tree (skAt k))).getD ke.plan.fallback))

theorem keyAt_eq {K : Type} (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (skAt : K → SecretKey) (ext : K → Hash) (k : K) :
    evalWithAnswerFn (ext k) (_root_.Alias29.Contest.machinePrograms images2752 .keygen (skAt k)) =
      some (keyAt ke skAt ext k) :=
  key_some ke (skAt k) (ext k)

/-- `valid_wired` at the installed exterior and the filler of §2.2, with the network tied to it. -/
theorem valid_ext {K : Type} (Q : ℕ) (S : K → Finset Table) (skAt : K → SecretKey)
    (All : K → FibTab → Starts → DigTab → Table → Prop)
    (D : Finset Query) (seedOf : K → BitVec 128)
    (cover : ∀ k a, _root_.Alias29.U2754.Images.request (seedOf k) a ∈ D)
    (raw : K → _root_.Alias29.U2754.Images.RawTable) (z : K → ↥D → BitVec 256)
    (a : K → Message → ℕ)
    (c : K → Common images2752.sizes) (ss : K → Place → Spec images2752.sizes)
    (fb : K → Feed images2752.sizes)
    (src : ∀ k, ∀ p, let s := ss k p
      Data → Cursor (Owner s.m) (Book s.m) → (Owner s.m × Coord → Finset Label) →
        Channel images2752.sizes (Owner s.m × Coord))
    (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (hplan : ke.plan.root = _root_.Alias29.Images.Pk.root)
    (htree : ∀ k, Avoids (fun q => IsLocal q ∨ SeedOrMsg q) (ke.plan.tree (skAt k))) :
    ValidInput Q S (plugAt Q (fun k => Dispatch.fixed Q
        (wiredNet (c k) (ss k) (fb k) (src k) (keyAt ke skAt (extAt D seedOf cover raw z) k))))
      (fun k _ _ _ => skAt k)
      (oracleAt (baseAt (extAt D seedOf cover raw z) (fun _ => SeedOrMsg)
        (valAt skAt (extAt D seedOf cover raw z) a))) All :=
  valid_wired (Q := Q) (S := S)
    (N := fun k => wiredNet (c k) (ss k) (fb k) (src k) (keyAt ke skAt (extAt D seedOf cover raw z) k))
    (skAt := skAt) (ext := extAt D seedOf cover raw z)
    (val := valAt skAt (extAt D seedOf cover raw z) a) (All := All)
    (fun _ => rfl) (fun _ => HEq.rfl) ke hplan htree
    (fun k => keyAt_eq ke skAt (extAt D seedOf cover raw z) k)

#print axioms keyAt_eq
#print axioms valid_ext

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
