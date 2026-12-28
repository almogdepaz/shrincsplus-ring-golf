import Uniform2752KeygenFloor

/-!
The keygen row `hkg` of `SecurityInputsNarrow.security_inputs` as a named obligation on the key
plan. Main has no `KeyEvidence images2752`: the HT3 keygen trees (`HT3FinalKeygen2752` and its
siblings) are existential, and every consumer takes `k` as an input. So the plan-level condition
is stated here as a predicate.

* `OneBlock p`: every query on every branch of `p` is one block (`q.1 = 0`, so `q.blocks = 1`).
  It has the same shape as `AllQueriesBounded` (`Alias29Sim`).
* `OneBlock.extra`: `OneBlock p → extraBlocks h p = 0` for every `h`, by structural induction.
* Closure: `oneBlock_pure`, `oneBlock_hQuery` (a query with `q.1 = 0`), `OneBlock.bind` and
  `OneBlock.map`, so a plan written from one-block `hQuery` calls is `OneBlock` by composition.
* `extra_of_calls_eq`: a per-`h` alternative, `compBlocks h p = hashCalls h p → extraBlocks h p = 0`.
  It fits a `SimRun` or `ExecSim` cost with `calls = blocks`, as in the HT3 keygen `Done` predicates.
* `OneBlockPlan d := ∀ sk, OneBlock (d.tree sk)`, and `hkg_of_oneBlockPlan k : OneBlockPlan k.plan → hkg`,
  through `KeygenFloor.hkg_of_key_extra`.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenFloor
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base (hashCalls)

/-- Every query along every branch is a single compression block. -/
def OneBlock {α : Type} : OracleComp HashSpec α → Prop :=
  OracleComp.construct (fun _ => True) (fun q _ k => q.1 = 0 ∧ ∀ v, k v)

theorem oneBlock_pure {α : Type} (a : α) : OneBlock (pure a : OracleComp HashSpec α) := trivial

theorem oneBlock_hQuery (q : Query) (one : q.1 = 0) : OneBlock (hQuery q) :=
  ⟨one, fun _ => trivial⟩

theorem OneBlock.bind {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (hp : OneBlock p) (hf : ∀ a, OneBlock (f a)) : OneBlock (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hf a
  | query_bind q k ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem OneBlock.map {α β : Type} {p : OracleComp HashSpec α} (f : α → β)
    (hp : OneBlock p) : OneBlock (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact hp.bind (fun a => oneBlock_pure (f a))

/-- One-block queries carry no extra blocks, whatever the answers. -/
theorem OneBlock.extra {α : Type} {p : OracleComp HashSpec α} (hp : OneBlock p) (h : Hash) :
    Alias29.Contest.extraBlocks h p = 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    change q.1 + Alias29.Contest.extraBlocks h (k (h q)) = 0
    have a : q.1 = 0 := hp.1
    have b := ih (h q) (hp.2 (h q))
    omega

/-- The per-answer-function form: blocks equal calls. -/
theorem extra_of_calls_eq {α : Type} {p : OracleComp HashSpec α} {h : Hash}
    (eq : compBlocks h p = hashCalls h p) : Alias29.Contest.extraBlocks h p = 0 := by
  have e := Alias29.Contest.compBlocks_eq_calls_add h p
  rw [Uniform2752.FloorBridge.calls_eq_hashCalls] at e
  omega

/-- The key plan's tree makes only one-block queries. -/
def OneBlockPlan {A : Type} (d : Keygen.Plan A) : Prop := ∀ sk, OneBlock (d.tree sk)

/-- **`hkg` from the named plan obligation.** -/
theorem hkg_of_oneBlockPlan {A : Type} (k : KeyEvidence images2752 A)
    (plan : OneBlockPlan k.plan) :
    ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) :=
  hkg_of_key_extra k (fun h sk => (plan sk).extra h)

#print axioms oneBlock_hQuery
#print axioms OneBlock.bind
#print axioms OneBlock.map
#print axioms OneBlock.extra
#print axioms extra_of_calls_eq
#print axioms hkg_of_oneBlockPlan

end Alias29.U2752.KeygenFloor
