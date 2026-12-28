# KeyEvidence for images2752: what each field needs

Every 2,752 top theorem (`images2752_certificate`, `SecurityInputsNarrow.top2752` and `top2752'`, and
`certificate_2752_of_leaf_key`) takes `k : KeyEvidence images2752 A` as an input. Nothing on main
constructs one. This note lists every field of `KeyEvidence` (src/Assembly2752.lean:21) and of its
`Keygen.Plan` (src/Keygen2752.lean:87). For each field it gives what on main supplies it for
images2752, or marks it OPEN with the nearest theorem and what that theorem lacks.

All references are to origin/main at the date of writing (28 Dec). Status words:

- FREE: closed by a one-line definition.
- SUPPLIED: a theorem on main gives the field.
- REDUCED: the field follows from a named, smaller input.
- OPEN: nothing on main gives it.

## Where the fields are used

| Use | Fields used | Where |
|---|---|---|
| keygen completeness and termination | `path`, `fits` | `Keygen.total_and_terminates` (Keygen2752:157), used at Assembly2752:85 and Assembly2752Limits:50, 75 |
| keygen budget moment | `path`, `fits`, `table`, `covers`, `cost` | `Local.budget_iff` (KeygenTreeMoment:113), used at Assembly2752:93 and Assembly2752Limits:56 |
| keygen call floor (`floor`) | `path`, `fits` | `FloorBridge.mfloor_of_key` and `floor_of_key` (Uniform2752FloorBridge:67, 90) |
| hkg (380,724 calls) | `path`, `fits`, `plan.tree` | `KeygenFloor.hkg_of_oneBlockPlan` (Uniform2752KeygenOneBlock) |

## The fields

| # | Field | Type, in short | Status | Supplier, or nearest theorem and what it lacks |
|---|---|---|---|---|
| 1 | `plan.tree` | `SecretKey → OracleComp HashSpec (Option A)` | OPEN | See "Tying the trees" below. The HT3 tails give trees only existentially, per machine state at pc 0x15f8. |
| 2 | `plan.fallback` | `A` | SUPPLIED (choice) | `A := Keygen.RootPackets.Pair` and `fallback := (0,0)`, the value `HT3.Last.keygen` (HT3FinalKeygen2752:22) already uses in `root (x.getD (0,0))`. |
| 3 | `plan.root` | `A → OracleComp HashSpec PublicKey` | SUPPLIED (choice) | `Alias29.Images.Pk.root`. Its three one-block calls are the `FinalPath … 3 94` that `HT3.Last.keygen` and `HT3RootKeygen2752.keygen` (:53) produce. |
| 4 | `budget` | `⟨entry, treeBlocks, treeAux, rootAux⟩` (Keygen2752:69) | OPEN (numbers) | `Keygen.reference` (Keygen2752:81) belongs to the older Pk image, not to images2752. Inputs on main for a 2,752 budget: `rootAux = 94` (`HT3.Last.keygen`); the launch is ≤ 29,276,477 steps and ≤ 87,096,653 cycles for 380,724 blocks (`HT3.Launch.keygen`, HT3Launch2752:134); the tail caps are `blocks ≤ g.cap+3`, `≤ 14369`, `≤ 23044−z.k` and `≤ 21552−z.k` in the four `Done` predicates. The middle has no cap on main, since `Middle` is a hypothesis (HT3LaunchBound2752:192). |
| 5 | `fits` | `budget.bound < CYCLE_LIMIT` (2^36) | REDUCED | `decide` once the budget numbers are fixed. `bound = 130*(treeBlocks+3) + entry + treeAux + rootAux + 1`. |
| 6 | `path` | `∀ sk, Keygen.Local images2752 budget plan sk` (Keygen2752:101) | OPEN (cond: `TopCall.keygen_local`, `KeygenPath.local_of_front`) | It needs a hash-free `Steps` entry from the initial state, and then one `SimRun` of `plan.tree sk` that covers **all** keygen hashing before the 3 root calls. The SimRun must end in a `FinalPath` to `root`, with `blocks ≤ treeBlocks` and `cycles ≤ 130*blocks + treeAux`. There are two conditional suppliers. `TopCall.keygen_local` (TopReturn2752:239) fixes `plan = ⟨tree,(0,0),root⟩` and `budget = ⟨12,blocks,aux,104⟩`. It takes `body`, a SimRun of `tree sk` from the first leaf, after the 12-step entry, to `Terminal 0x1148 ∧ Saved z 0x1020`. `KeygenPath.local_of_front` takes a `Front` instead (see below). On main only the tails (pc 0x15f8 onwards) are in SimRun or ExecSim form. The launch is only in `LeafMark.Runs` form, and the middle is a hypothesis. |
| 7 | `table` | `SecretKey → Finset Query` | FREE | `table sk := footprint (liftM (plan.tree sk) : OracleComp World _)`. `footprint` (Alias29ColumnContest:185) is a `Finset` over all branches. |
| 8 | `covers` | `footprint (liftM (plan.tree sk)) ⊆ table sk` | FREE | `fun _ => subset_rfl`, given row 7. |
| 9 | `cost` | `𝔼 g, blockRate BUDGET_KEYGEN ^ compBlocks (extend (table sk) ∅ g) (plan.tree sk) ≤ blockRate BUDGET_KEYGEN ^ 395260` | REDUCED | `blockRate_one` (HonestCostTransfer:16) gives a rate ≥ 1. So a uniform bound `∀ h, compBlocks h (plan.tree sk) ≤ 395260` is enough, by monotonicity of the power and the expectation. That bound is the launch's 380,724 blocks plus ≤ 14,536 for the middle and tail together. It is OPEN because the middle is a hypothesis. If the worst case is above 14,536, use the expected-cost route instead (`KeygenSearchBudget`, `KeygenSearchPrice`, `KeygenAdaptiveMoment`). |

The hkg row depends only on rows 1 and 6: `hkg_of_oneBlockPlan k (plan : OneBlockPlan k.plan)`.
`OneBlockPlan` follows by `OneBlock.bind`, `OneBlock.map` and `oneBlock_hQuery` if the tree is built
from one-block queries. Every call step on the HT3 keygen route already assumes `(hashInput s).blocks = 1`.

## Tying the trees

Can the existential trees of the HT3 keygen `Done` predicates be tied to one concrete `plan.tree`?

The tails are `HT3.Last.run` (HT3FinalKeygen2752:38), `HT3.Before.run` (HT3BeforeKeygen2752:31),
`HT3GrandchildKeygen2752.run` (:86), `HT3PendingKeygen2752.run` (:93), `HT3FrameFiveKeygen2752.run`
(:55) and `HT3ResumeKeygen2752.run` (:55). Each one states `∃ tree, ∀ fuel ≥ steps, ExecSim (Done …) (execute
… fuel s) (tree >>= root …)` for one machine state `s` at pc 0x15f8 that meets that tail's hypotheses
(`Loop.Input`/`Context`, `Initial`/`Incoming`/`Closed`, `Installed`/`Header`, …). That state depends
on the hash answers written during the launch and the middle. A tail tree therefore depends on the
answers too, while `plan.tree sk` must be a single `OracleComp`.

The construction that fits `Local`:

1. A **front ideal** for the launch and the middle that *returns the machine state it reaches*, with a
   SimRun post `t = a ∧ TailHyps t`. Here `TailHyps` is the disjunction of the tails' hypotheses.
2. `tailTree u := if hu : TailHyps u then Classical.choose (tail_run u hu) else pure none`. It is
   noncomputable, which is fine for a proof object.
3. `plan.tree sk := front sk >>= tailTree`. `SimRun.bind` composes the two (Alias29Sim). The
   `FinalPath … root 3 94` that the tails produce is the end condition of `Local`.

What that takes, by piece:

- (T1) **The launch in SimRun form.** `HT3.Launch.keygen` and its chain (`LeafAll.tree`, `carry`,
  `follow`, and the `LeafMark*`/`LeafAll*` Runs lemmas) give only `LeafMark.Runs`: an equality of
  evaluated executions for one answer function. There are two ways to get the SimRun form. One is
  a port of the chain to SimRun; it is long, about 20 modules, and is the same port as the
  `PrefixCalls` route (b) in KeygenFloor, made stronger. The other is a generic bridge: an ideal
  `selfRun image k s` that mirrors `Riscv.execute` for `k` steps and returns the state, plus the
  lemma that the machine simulates it. That bridge is generic and short. It turns per-answer facts
  into per-branch facts **only on branches that some hash function realises**.
- (T2) **Unrealisable branches.** `SimRun` and `ExecSim` quantify over every branch of the
  `OracleComp`, including branches where the same query gets two different answers. No hash
  function realises such a branch, so the per-`h` results (`Launch.keygen`, `Loaded`, `Middle`) say
  nothing about it, yet `Local` needs the tail hypotheses there too. There are two ways to close it:
  - a proof that keygen queries are pairwise distinct along every branch; then every branch is
    realised by some `h`, and the bridge in T1 suffices;
  - per-branch statements, via the full SimRun port in T1.

  Main has neither. The nearest is `clean_keygen_loaded` (Uniform2754StatusCleanCarry:110), which
  shows the launch queries are *clean* (outside L, A and M), not that they are distinct.
- (T3) **The middle.** `HT3.Launch.Middle` (HT3LaunchBound2752:192) is a hypothesis in Runs form,
  from `Loaded` at the first parent seek (pc `seek .keygen` = 0x137c) to a verified `Tail`. The
  HT3Lazy* series on main is building it. For `path` it is needed in SimRun form, or in Runs form
  plus T2, and it must end in a state that meets one of the tails' hypotheses at 0x15f8.
- (T4) **The tail disjunction.** Main has no theorem that says every state the middle reaches at
  0x15f8 meets the hypotheses of one of the six tails. The `Tail s t c` in `Middle` is the
  per-answer form of this.

The analysis of T1 to T4 is mine. Nothing in it is proved beyond the compositions listed above.
The cheapest route I see is the `selfRun` bridge plus a distinct-queries lemma (T1 generic, T2
first option). The bridge is a short generic proof. The distinct-queries lemma is a property of
the HT3 packet encoding, since packets carry a tree index and a position, and belongs to the
signer writer.

## The hand-over statement (src/Uniform2752KeygenPath.lean)

`KeygenPath.keyEvidence` builds a complete `KeyEvidence images2752 Pair` from the statement below,
plus three numeric conditions. Rows 1, 4, 6, 7, 8 and 9 above all follow from it. Rows 2 and 3 are
the fixed choices `(0,0)` and `root`. T3 and T4 together are exactly this, for every `sk`:

```lean
-- in namespace Alias29.U2752.KeygenPath
def TailAt (m₂ B₂ X₂ rootAux : Nat) (t : MachineState) : Prop :=
  ∃ tree : OracleComp HashSpec (Option Pair),
    SimRun (images2752.image .keygen) t tree m₂ (fun u x c =>
      c.blocks ≤ B₂ ∧ c.cycles ≤ 130 * c.blocks + X₂ ∧
      Keygen.FinalPath images2752 u (root (x.getD (0, 0))) 3 rootAux)

def Front (m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat) (sk : SecretKey)
    (front : OracleComp HashSpec MachineState) : Prop :=
  SimRun (images2752.image .keygen) (initialState images2752 .keygen sk) front m₁ (fun t a c =>
    a = t ∧ c.blocks ≤ B₁ ∧ c.cycles ≤ 130 * c.blocks + X₁ ∧ TailAt m₂ B₂ X₂ rootAux t)

noncomputable def keyEvidence {m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat}
    (fronts : SecretKey → OracleComp HashSpec MachineState)
    (run : ∀ sk, Front m₁ B₁ X₁ m₂ B₂ X₂ rootAux sk (fronts sk))
    (hm : m₁ + m₂ ≤ (budgetOf B₁ X₁ B₂ X₂ rootAux).treeLimit)
    (fits : (budgetOf B₁ X₁ B₂ X₂ rootAux).bound < CYCLE_LIMIT)
    (hB : B₁ + B₂ ≤ 395260) : KeyEvidence images2752 Pair
```

So the signer writer owes, for each `sk`, a `front` and a proof of `Front … sk front`. The rest is
proved: `local_of_front`, and `keyEvidence` with its `table`, `covers` and `cost` fields. Notes for
whoever writes `run`:

- `TailAt` is the conclusion of `HT3.Last.keygen` (HT3FinalKeygen2752:22), with `rootAux = 94`,
  once that tail's hypotheses hold at `t`. The other five tails give it after `SimRun.conseq`.
  `Front` asks for `TailAt` **at every possible result of `front`**, which is what T4 asks.
  Branches that no hash function realises (T2) are part of this obligation, because `SimRun` posts
  range over every `Out` result.
- (T1) `selfRun image k s` (proved: `selfRun_sim`, `selfRun_state`, `selfRun_of_runs`) is a
  generic `front` for a segment of `k` steps. Under every `h` it returns the state that a
  `LeafMark.Runs` of `k` steps reaches. It fits only segments whose step count does not depend on
  the answers. `HT3.Launch.keygen` states its count `i` after `∀ h`; whether it is in fact
  answer-free is not stated. Inside the proof, `follow` obtains its `i, j` before using `h`. The
  middle's count presumably depends on the answers, so the middle wants its own SimRun, which is T3.
- (T2) A per-branch proof of `Front` avoids T2 entirely. A per-`h` proof (Runs plus `selfRun`)
  needs the extra lemma that every possible result of `front` is `evalWithAnswerFn h front` for
  some `h`. That holds when the queries along each branch are pairwise distinct. No such lemma
  is on main.

## Proved pieces already on main

- `KeygenFloor.keygen_compressions`, with no hypotheses: at least 380,724 compressions in every
  keygen run of images2752.
- `hkg_of_tree`, `hkg_of_key_extra` and `hkg_of_oneBlockPlan`: hkg from `k` plus a condition on the
  plan alone.
- `FloorBridge.floor_of_key`: the `floor` field from `k`.
- `Keygen.total_and_terminates` and `Local.budget_iff`: completeness, termination and the moment
  from `k`.
- `KeygenPath.local_of_front` and `KeygenPath.keyEvidence`: `Local` and the whole `KeyEvidence`
  from `∀ sk, Front …` plus three numeric conditions. Also `selfRun_sim`, `selfRun_state` and
  `selfRun_of_runs`.
