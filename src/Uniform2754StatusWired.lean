import Uniform2754StatusLow
import Uniform2754StatusQueries
import Uniform2754StatusFloor
import Uniform2754StatusKeyed
/-!
# Status §§3.2, 5.2: `valid` at the actual programs

Fix the Common of Nₖ to the programs of `images2752` (`hsz`, `hpg`; satisfiable by `wired_ok`),
its pk to the key output at the exterior (`hpk`), V to `SeedOrMsg` and the dispatch to
`plugAt Q (fixed Q Nₖ)`. `valid_wired` then gives `ValidInput` with two inputs left: `ke`
(key evidence for `images2752` with root plan `Pk.root`, `hplan`) and `htree` (the tree avoids
L, A and M; M1–M3). Both `hsame` identifications, `hext` and `hAll` are proved here; `hAll`
holds at every table because the key evidence gives a key at every oracle (`key_some`).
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

/-! ## The Common of §3.2: programs of the actual submission -/

/-- Anything true of `machinePrograms s` is true of programs equal to it up to the sizes. -/
theorem transport {s : Submission} {sz : Sizes} {pg : Programs sz} (e : sz = s.sizes)
    (h : HEq pg (_root_.Alias29.Contest.machinePrograms s)) (P : ∀ sz', Programs sz' → Prop)
    (hp : P s.sizes (_root_.Alias29.Contest.machinePrograms s)) : P sz pg := by
  subst e
  cases eq_of_heq h
  exact hp

/-- Under the key evidence the key run returns a key at every oracle. -/
theorem key_some {s : Submission} {A : Type} (ke : KeyEvidence s A) (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h (_root_.Alias29.Contest.machinePrograms s .keygen sk) =
      some (evalWithAnswerFn h (ke.plan.root ((evalWithAnswerFn h (ke.plan.tree sk)).getD ke.plan.fallback))) := by
  unfold _root_.Alias29.Contest.machinePrograms
  rw [evalWithAnswerFn_map]
  exact ((ke.path sk).run ke.fits h).1

/-- The actual root plan reads nothing in L, A or M. -/
theorem root_avoids (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node) :
    Avoids (fun q => IsLocal q ∨ SeedOrMsg q) (_root_.Alias29.Images.Pk.root p) := by
  apply qall_avoids
  unfold _root_.Alias29.Images.Pk.root
  refine qall_hQuery _ _ _ (root_headers _ (Or.inl (merge_word p))) fun a => ?_
  unfold _root_.Alias29.Images.Pk.repeats
  refine qall_hQuery _ _ _ (root_headers _ (Or.inr (Or.inl (repeat_word0 a)))) fun b => ?_
  exact qall_hQuery _ _ _ (root_headers _ (Or.inr (Or.inr (repeat_word1 b)))) fun _ => qall_pure _ _

/-! The adapter changes only the fallback. Stated for a free substitution, so no check
evaluates the sampled replies. -/

theorem sub_P (N : Network)
    (g : _root_.Uniform2754.Compiler.History N.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
    (P : ∀ sz, Programs sz → Prop) : P (N.substitute g).sz (N.substitute g).c.pg ↔ P N.sz N.c.pg :=
  Iff.rfl

theorem sub_pk (N : Network)
    (g : _root_.Uniform2754.Compiler.History N.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256) :
    (N.substitute g).c.pk = N.c.pk := rfl

variable {K : Type} (Q : ℕ) (S : K → Finset Table) (N : K → Network) (skAt : K → SecretKey)
    (ext : K → Hash) (val : K → FibTab → Starts → DigTab → Hash)
    (All : K → FibTab → Starts → DigTab → Table → Prop)

/-- With `Zₖ = Dispatch.fixed Q Nₖ` the network at every table is the adapter of Nₖ. -/
theorem apply_wired (k : K) (i : FibTab) (U : Table) :
    (plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U = Strong2754.Fresh.adapter (N k) i := by
  unfold plugAt
  rw [Strong2754.Fresh.applied]
  rfl

section
variable (hsz : ∀ k, (N k).sz = images2752.sizes)
    (hpg : ∀ k, HEq (N k).c.pg (_root_.Alias29.Contest.machinePrograms images2752))

include hsz hpg

set_option maxRecDepth 100000 in
theorem keygen_same (k : K) (i : FibTab) (U : Table) (x : SecretKey) (h : Hash) :
    calls h (((plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U).c.pg .keygen x) =
      calls h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x) := by
  have key : ∀ y : Network, y = Strong2754.Fresh.adapter (N k) i →
      calls h (y.c.pg .keygen x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x) := by
    rintro y rfl
    unfold Strong2754.Fresh.adapter
    refine (sub_P (N k) _ (fun _ pg => calls h (pg .keygen x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x))).2 ?_
    exact transport (hsz k) (hpg k) (fun _ pg => calls h (pg .keygen x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x)) rfl
  exact key _ (apply_wired Q N k i U)

set_option maxRecDepth 100000 in
theorem sign_same (k : K) (i : FibTab) (U : Table) (x : SecretKey × Message) (h : Hash) :
    calls h (((plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U).c.pg .sign x) =
      calls h (_root_.Alias29.Contest.machinePrograms images2752 .sign x) := by
  have key : ∀ y : Network, y = Strong2754.Fresh.adapter (N k) i →
      calls h (y.c.pg .sign x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .sign x) := by
    rintro y rfl
    unfold Strong2754.Fresh.adapter
    refine (sub_P (N k) _ (fun _ pg => calls h (pg .sign x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .sign x))).2 ?_
    exact transport (hsz k) (hpg k) (fun _ pg => calls h (pg .sign x) = calls h (_root_.Alias29.Contest.machinePrograms images2752 .sign x)) rfl
  exact key _ (apply_wired Q N k i U)

set_option maxRecDepth 100000 in
theorem keygen_eval (k : K) (i : FibTab) (U : Table) (x : SecretKey) (h : Hash) :
    evalWithAnswerFn h (((plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U).c.pg .keygen x) =
      evalWithAnswerFn h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x) := by
  have key : ∀ y : Network, y = Strong2754.Fresh.adapter (N k) i →
      evalWithAnswerFn h (y.c.pg .keygen x) = evalWithAnswerFn h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x) := by
    rintro y rfl
    unfold Strong2754.Fresh.adapter
    refine (sub_P (N k) _ (fun _ pg => evalWithAnswerFn h (pg .keygen x) = evalWithAnswerFn h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x))).2 ?_
    exact transport (hsz k) (hpg k) (fun _ pg => evalWithAnswerFn h (pg .keygen x) = evalWithAnswerFn h (_root_.Alias29.Contest.machinePrograms images2752 .keygen x)) rfl
  exact key _ (apply_wired Q N k i U)

set_option maxRecDepth 100000 in
/-- §5.2 `valid` at the Common of §3.2. Its programs are those of `images2752` (`hsz`, `hpg`),
and its pk is the key output at the exterior (`hpk`, the §2.3 choice; satisfiable since the key
evidence gives a key at every oracle). With V = `SeedOrMsg`
and the root plan `Pk.root` (`hplan`), only `htree`, the tree half of §2.3, and the key
evidence `ke` remain as inputs. -/
theorem valid_wired (ke : KeyEvidence images2752
      (_root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node))
    (hplan : ke.plan.root = _root_.Alias29.Images.Pk.root)
    (htree : ∀ k, Avoids (fun q => IsLocal q ∨ SeedOrMsg q) (ke.plan.tree (skAt k)))
    (hpk : ∀ k, evalWithAnswerFn (ext k) (_root_.Alias29.Contest.machinePrograms images2752 .keygen (skAt k)) =
      some (N k).c.pk) :
    ValidInput Q S (plugAt Q (fun k => Dispatch.fixed Q (N k))) (fun k _ _ _ => skAt k)
      (oracleAt (baseAt ext (fun _ => SeedOrMsg) val)) All := by
  have hav : ∀ k, Avoids (fun q => IsLocal q ∨ SeedOrMsg q)
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen (skAt k)) := fun k =>
    keygen_avoids ke (skAt k) _ (htree k) (fun a => by rw [hplan]; exact root_avoids a)
  refine valid_of_fields (Q := Q) (S := S) (D := plugAt Q (fun k => Dispatch.fixed Q (N k)))
    (sk := fun k _ _ _ => skAt k) (base := baseAt ext (fun _ => SeedOrMsg) val) (All := All)
    ?_ ?_ ?_
  · refine pk_field (Q := Q) (S := S) (D := plugAt Q (fun k => Dispatch.fixed Q (N k)))
      (skAt := skAt) (ext := ext) (V := fun _ => SeedOrMsg) (val := val) (All := All) ?_ ?_ ?_
    · intro k i U h₁ h₂ agree
      exact (keygen_eval Q N hsz hpg k i U _ h₁).trans
        ((hav k h₁ h₂ agree).trans (keygen_eval Q N hsz hpg k i U _ h₂).symm)
    · intro k i U _
      have hp : ((plugAt Q (fun k => Dispatch.fixed Q (N k)) k i).applyAt U).c.pk = (N k).c.pk := by
        rw [apply_wired]
        unfold Strong2754.Fresh.adapter
        exact sub_pk (N k) _
      rw [hp]
      exact (keygen_eval Q N hsz hpg k i U _ (ext k)).trans (hpk k)
    · intro k i r H U _
      have e := (keygen_eval Q N hsz hpg k i U (skAt k) (oracleAt (baseAt ext (fun _ => SeedOrMsg) val) k i r H U)).trans
        (key_some ke (skAt k) _)
      exact (congrArg Option.isSome e).trans rfl
  · exact floor_field Q S _ _ _ All ke (keygen_same Q N hsz hpg)
  · exact low_field Q S _ _ _ All (sign_same Q N hsz hpg)

#print axioms transport
#print axioms key_some
#print axioms root_avoids
#print axioms keygen_same
#print axioms sign_same
#print axioms valid_wired

end

/-- The hypotheses are satisfiable: a network built on `images2752.sizes` with
`pg := machinePrograms images2752` meets `hsz` and `hpg` by `rfl`. -/
theorem wired_ok (c : Common images2752.sizes) (ss : Place → Spec images2752.sizes)
    (fb : Feed images2752.sizes)
    (src : ∀ p, let s := ss p
      Data → Cursor (Owner s.m) (Book s.m) → (Owner s.m × Coord → Finset Label) →
        Channel images2752.sizes (Owner s.m × Coord)) :
    let N : Network := ⟨images2752.sizes, { c with pg := _root_.Alias29.Contest.machinePrograms images2752 }, ss, fb, src⟩
    N.sz = images2752.sizes ∧ HEq N.c.pg (_root_.Alias29.Contest.machinePrograms images2752) :=
  ⟨rfl, HEq.rfl⟩

#print axioms wired_ok

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
