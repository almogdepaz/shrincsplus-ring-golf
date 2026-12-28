# The inputs of the 2,752 top theorem

**Status: read on `main` at `cec08524bb` on 28 Dec 2026, updated at `da3d4e7eea` on 28 Dec, checklist item 2.4.2 restated for the 2,752
candidate. Of 55 inputs, none is supplied unconditionally: 14 have conditional suppliers, 22 are
data choices or short compositions, and 19 are open. Six of the compositions are written in Lean (section 3, items 1
to 5 and 7). `top2752'` takes items 2 to 5, and with them the 30 security rows drop to 4 conditional
rows on smaller inputs plus 8 open ones (section 2, totals). The rest of the page was read, not
built.** Section 2.4 of [CHECKLIST.md](../CHECKLIST.md) and
[TOP_OF_CHAIN.md](../TOP_OF_CHAIN.md) describe the older top `fundedMessages21` at the 2,754-era
point. This page is about the 2,752 certificate. Every file:line below was read at
that commit unless it is marked *not read*. Status key: **sup** = supplied by an unconditional theorem on main;
**cond** = a supplier on main exists but takes open inputs; **short** = a data choice, or a few-line composition
of theorems on main closes it; **OPEN** = no supplier on main.

## 0. What the top is

* The 2,752 top is `SecurityInputsNarrow.top2752` ([Uniform2752TopInputs.lean](../../src/Uniform2752TopInputs.lean)),
  `images2752_certificate k m a (security_inputs …)` (src/Assembly2752Limits.lean:94,
  src/Uniform2752SecurityInputsNarrow.lean:26). `top2752'`
  ([Uniform2752TopInputsComposed.lean](../../src/Uniform2752TopInputsComposed.lean)) is the same top with section 3
  items 2 to 5 substituted. Before these two modules nothing consumed `security_inputs`, and only
  `certificate_2752_of_leaf_limits` (:115) consumed `images2752_certificate`.
* Variants in src/Assembly2752Limits.lean:
  * `images2752_certificate` (:94): `Certificate images2752 502029` from `k m a` and `security : images2752.Security`.
    Admission sizes come from `images2752_admission`; verifier cycles from `Verifier.LayerBudget.limits_proved`
    (:76); so no `verify_room`/`verify_path` (that is why `SignEvidence` (:20) is `MachineEvidence` minus those two).
  * `images2752_certificate_of` (:101): same, `security : images2752.Completeness → images2752.Security`
    (Completeness is supplied from `honest_of_limits k m a`, :43).
  * `Uniform2752.Leaf221Glue.certificate_2752_of_leaf_limits` (:115): same `k m a`, security replaced by
    `winProb`, `link`, `leaf` (3 ≤ Q, Q−2 ≤ 2^127), `floor` (Q < 3), glued by `security_of_leaf`
    (src/Uniform2752Leaf221Glue.lean:47). The older `certificate_2752_of_leaf` (Leaf221Glue.lean:73) is the
    arbitrary-image, `MachineEvidence`, `ordinary + 293410` form.
* `images2752 = submission Keygen.Image2752.image Signer.image Verifier.image` (src/Images2752.lean:13).
* Instance searches for `images2752`: no term of `KeyEvidence images2752 _`, `SignEvidence images2752 _ _`,
  `MachineEvidence images2752 …` or `AverageEvidence images2752` exists on main. `Uniform2754StatusTie/ValidClean/Wired`
  only take `ke : KeyEvidence images2752 …` as a hypothesis (grep lines Tie:64, ValidClean:62, Wired:153; bodies
  *not read*); `Uniform2752FloorBridge` consumes `KeyEvidence s A` for any `s` (FloorBridge.lean:67, :90);
  `KeygenSearchBudget` supplies one field (`cost`), generic `s`.

## 1. Certificate fields

`KeyEvidence` src/Assembly2752.lean:21; `SignEvidence` src/Assembly2752Limits.lean:20; `AverageEvidence` src/Assembly2752.lean:67.
Rows K1 to K7 are mapped field by field in [KeyEvidence2752.md](KeyEvidence2752.md).
`KeygenPath.keyEvidence` ([Uniform2752KeygenPath.lean](../../src/Uniform2752KeygenPath.lean)) builds all seven
from `∀ sk, Front … sk (fronts sk)` and three numeric conditions.

| # | field | taken at | statement | supplier on main | status |
|---|---|---|---|---|---|
| K1 | `plan` | Assembly2752.lean:22 | `Keygen.Plan A` (tree, fallback, root; Keygen2752.lean:87) | `keygen_local` fixes it to `⟨tree,(0,0),Alias29.Images.Pk.root⟩` (TopReturn2752.lean:248); `tree` itself not built | OPEN (data; `tree`) |
| K2 | `budget` | :23 | `Keygen.Budget` | `keygen_local` fixes `⟨12,blocks,aux,104⟩` (TopReturn2752.lean:247); `blocks aux` free | OPEN (data) |
| K3 | `fits` | :24 | `budget.bound < CYCLE_LIMIT` | none; `bound = 130*(treeBlocks+3)+ordinary` (Keygen2752.lean:77), `CYCLE_LIMIT = 2^36` (ShrincsGolf/Parameters.lean:52) | short (`decide` once K2 numerals fixed) |
| K4 | `path` | :25 | `∀ sk, Keygen.Local s budget plan sk` | `Alias29.U2752.TopCall.keygen_local` (TopReturn2752.lean:239), any `sg vf`, so covers images2752; takes `body : ∀ u t, Invocation … → Leaves 0x1148 u t → SimRun Keygen.Image2752.image t (tree sk) (130*blocks+aux) (…)` | cond (on `body`, the whole HT3 tree simulation; pieces only, e.g. `HT3.Loop.keygen` HT3LoopFull2752.lean:70 per batch) |
| K5 | `table` | :26 | `SecretKey → Finset Query` | none | OPEN (data) |
| K6 | `covers` | :27 | `footprint (liftM (plan.tree sk)) ⊆ table sk` | none found | OPEN |
| K7 | `cost` | :28 | `𝔼 g, blockRate BUDGET_KEYGEN ^ compBlocks (extend (table sk) ∅ g) (plan.tree sk) ≤ blockRate BUDGET_KEYGEN ^ 395260` | `Keygen.Search.tree_cost` (KeygenSearchBudget.lean:95): from `cost`, `split`, draws `x`, `usual`, `rare`, `cap`, `price`, `gate : Permit fixed extra r` | cond (all of those) |
| S1 | `fuel` | Limits.lean:21 | `ℕ` | none for images2752 (`averageOfRuns` uses `2^25`, SignRetryEvidence2752.lean:26) | OPEN (data) |
| S2 | `slots` | :22 | `ℕ` | none (`averageOfRuns` uses 26) | OPEN (data) |
| S3 | `slots_fit` | :23 | `slots < 2^64` | none | short (`decide` once S2 fixed) |
| S4 | `prices` | :24 | `SignLoop.Plan` | none | OPEN (data) |
| S5 | `registers` | :25 | `SignLoop.Registers` | none | OPEN (data) |
| S6 | `sign_path` | :26 | `SignLoop.Checked s prices registers fuel slots` | `Signer.Paths.fields` .1 (SigningTraversalPaths.lean:142) from `paths : Signer.Paths s p r fuel slots w query check` (:136) and `fits` | cond (no `Signer.Paths images2752 …` on main) |
| S7 | `sign_room` | :27 | `prices.cycles fuel slots < CYCLE_LIMIT` | none | OPEN (numeric once S4 fixed) |
| S8 | `wire` | :28 | `Issued.Wire s.sizes.signature Salt Body` (= `Wire 2752`) | `Issued.SplitSalt.wire l c` (IssuedSalt2752.lean:227) with `raw` codec (:268); needs a `SplitSalt.Layout l` matching Signer.image's buffer; only the synthetic `longest` (OutputSalt2752.lean:213) seen | cond (layout for the real signer) |
| S9 | `query` | :29 | `Message → Salt → Query` | none | OPEN (data) |
| S10 | `accepts` | :30 | `Hash → Message → PublicKey → Body → BitVec 256 → Prop` | none | OPEN (data) |
| S11 | `issue` | :31 | `∀ h sk m pk, keygen output = some pk → Issued.Signing s wire h sk m (query m) (accepts h m pk) fuel slots` | `Signer.Paths.fields` .2 (SigningTraversalPaths.lean:142), same `paths` as S6 | cond (same as S6) |
| S12 | `verify` | :34 | `∀ h m pk, Issued.Verify s wire h m pk (query m) (accepts h m pk)` | `Verifier.Paths.fields` .2 (VerifierEvidence.lean:28) from `Verifier.Paths s wire query covered ordinary` (:17) + `included`; or `KeyExit.verify` (KeyExitPaths.lean:73), any `kg sg vf`, from `reach` | cond (`Verifier.Paths` / `reach` for Verifier.image) |
| A0 | (whole structure) | Assembly2752.lean:67 | `AverageEvidence s` | `RetryPrefix.averageOfRuns` (SignRetryEvidence2752.lean:18), `evidence_direct` (Uniform2752KeyFailure.lean:51), `evidence_split` (:60); all generic `s`, none instantiated at images2752 | cond (inputs below) |
| A1 | `model` | :68 | `∀ sk, AverageSign (fun m => s.run .sign (sk,m))` | `PaidSign.Evidence.average` (PaidSignAverage.lean:98) from `PaidSign.Evidence` (:76: paths, valid, initial ≤ 2^16, …) | cond |
| A2 | `lost` | :69 | `SecretKey → OracleComp HashSpec Bool` | `Keygen.Plan.lost d sk := Option.isNone <$> d.tree sk` (Uniform2752TopKey.lean:82) | short (def; needs K1's `tree`) |
| A3 | `eK` | :70 | `ENNReal` | literal `717/2^142` in all three suppliers | short (data) |
| A4 | `key` | :71 | `∀ sk, Pr[lost sk = true] ≤ eK` | `Plan.lost_bound` (Uniform2752TopKey.lean:84) gives `≤ 717/2^142` from `covers`, draws `x`, `onMiss` | cond |
| A5 | `failures` | :72 | `FailureEvidence s model lost eK` (direct: `tail`, `budget`; split: `small`, `covers`, `early`) | direct: `averageOfRuns` proves it from `frame`, `run`, `room` (SignRetryEvidence2752.lean:38-42) or `failures_of_family F key_direct` (KeyFailure.lean:57; `Family` *not read*); split: `small := key_split` (KeyFailure.lean:37, unconditional), `covers`/`early` open | cond |
| X | `security` | Limits.lean:96 | `images2752.Security` | `SecurityInputsNarrow.security_inputs` (Uniform2752SecurityInputsNarrow.lean:26), section 2 | cond |

Totals (25 rows): sup 0, cond 10 (K4 K7 S6 S8 S11 S12 A1 A4 A5 X), short 4 (K3 S3 A2 A3), OPEN 11
(K1 K2 K5 K6 S1 S2 S4 S5 S7 S9 S10; all but K6 and S7 are data choices).

## 2. `security_inputs` hypotheses

All at src/Uniform2752SecurityInputsNarrow.lean. Body (:68-73): `Narrow.security_images2752_rankStep R hM1 hH1 hkg`
(Uniform2752FinalPProductRootCostV5N.lean:110) with `hM1 := hM1_of_joint ⟨5713/4002,0,0,0,0⟩ rfl retain joint late hF hJ hL`
(Uniform2752LocalFourHM1Joint.lean:24) and `hH1 := HeavyBillParts.hH1_of_inputs …` (Uniform2752HeavyBillParts.lean:80).
Intermediate targets: `hM1 : 10^6 * (5713/4002) * tableCost repairRate ≤ 10375`, `hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100`
(RootCostV5N.lean:113-114). No other supplier of either constant-form bound found (grep `largeBill coreHeavy|tableCost repairRate`).

| # | hyp | line | statement (one line) | supplier on main | status |
|---|---|---|---|---|---|
| 0 | `[Fact (RankStepHoldsNarrow sharedEBank)]` | :22 | rank step, narrow (role 1) | `Uniform2752FinalPProductRankSlicesAll` not on main; of 21 slice certificates only `sliceK_0_0 : checkShapeSlice 0 0 0 8 = true` (Uniform2752FinalPProductRankCertK_0_0.lean:75) | cond / pending (noted only) |
| 1 | `R` | :27 | `∀ a Q, 380724 ≤ Q → Q-2 ≤ 2^127 → External.Strong2754P.Reader2752 a Q` (structure Uniform2752SecurityImages2752.lean:77: `Dm`, `hDm`, rows `Ut Us Ub Uo`, facts `ft fs fb fo`, `rows : RowsPremise`, `Msg C`, `coin v adv amount`, `cmp : Comparison point2752 …`, `top : win a Q ≤ biasFactor * 𝔼 amount`) | none: no term of `Reader2752` or `RowsPremise` anywhere; `cmp`-shaped inputs only as hypotheses (e.g. Uniform2752FinalPTopPoint36Store.lean:73); `UpperFacts.firstPass`/`OwnerFacts.firstPass` exist (Uniform2752MaskFirstFacts.lean:56, :83; bodies *not read*) | OPEN |
| 2 | `hkg` | :29 | `∀ h sk, 380724 ≤ Contest.calls h (machinePrograms images2752 .keygen sk)` | none. Nearest: `HT3.Launch.keygen` (HT3Launch2752.lean:134), unconditional, `∃ w i j, Runs .keygen h s w i j 380724 ∧ i ≤ 29276477 ∧ …` from the keygen initial state, i.e. 380724 **compressions** in a prefix (`Runs` = `charge c b`, LeafMarkPlain.lean:27). Lacks: (a) calls, not blocks: `compBlocks = calls + extraBlocks` (HonestCompressionBlocks.lean:20), so needs `extraBlocks = 0` on that prefix (the HT3*Keygen2752 relations carry `calls = blocks` per segment, e.g. HT3FinalKeygen2752.lean:35 grep line, *not read*); (b) a lift from `Runs` on the evaluated execution to `calls` of the OracleComp at fuel `CYCLE_LIMIT` (`run_calls`, `machine_calls` FloorBridge.lean:39, :60 do the program/run step). `FloorBridge.mfloor_of_key` (:67) gives only `3 ≤ calls` | OPEN in `top2752` and `top2752'`. COND by `KeygenFloor.hkg_of_oneBlockPlan k` ([Uniform2752KeygenOneBlock.lean](../../src/Uniform2752KeygenOneBlock.lean)) on `OneBlockPlan k.plan`, every query of the plan tree one block; see also `hkg_of_extra`, `hkg_of_tree` and `hkg_of_prefix` in [Uniform2752KeygenFloor.lean](../../src/Uniform2752KeygenFloor.lean) |
| 3 | `Rp` | :31 | `Fin 3 → ℕ → ℚ` | none on main | SUPPLIED in `top2752'`: `Rp := prob q (Event.regular k)` (trivial cover) |
| 4 | `hR` | :32 | `live k i → 46 ≤ i+1 → prob (i+1) (Event.regular k) ≤ Rp k (i+1)` | — | SUPPLIED in `top2752'`: `le_rfl` |
| 5 | `h16` | :34 | `sweepSum Rp 0 ≤ 1199707` (`sweepSum` LargeSweep.lean:43) | none (only consumer `sweep_row`, LargeSweep.lean:48) | OPEN, restated in `top2752'` at the true `prob q (Event.regular k)` |
| 6 | `h32` | :34 | `sweepSum Rp 1 ≤ 4037459` | none | OPEN, restated as row 5 |
| 7 | `h64` | :35 | `sweepSum Rp 2 ≤ 47150` | none | OPEN, restated as row 5 |
| 8 | `A` | :36 | `(k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop` | — | SUPPLIED in `top2752'`: `A := True` |
| 9-12 | `B₁ B₂ B₃ B₄` | :37-39 | bad-set families `… → Finset Ticket` | — | SUPPLIED in `top2752'`: `Bᵢ := ∅` |
| 13-16 | `h₁ h₂ h₃ h₄` | :40-44 | `(Bᵢ …).card ≤ card Ticket * (1/(16·2^k)) / (1/(16·16·2^k)) / (1/2048) / (1/1024)` | — | SUPPLIED in `top2752'`: `card ∅ = 0`, `positivity` |
| 17 | `cover` | :45 | `¬ A k n a r → 34 ≤ hits B₁ ∨ 19 ≤ hits B₂ ∨ (∃b, 13 ≤ hits B₃) ∨ ∃b, 15 ≤ hits B₄` | consumed by `he_of_counts` (Uniform2752SpillWire.lean:128) | SUPPLIED in `top2752'`: vacuous with `A = True` |
| 18 | `rest` | :50 | `∑_k ∑_{i<98} [live ∧ i+1<46] 2^20·10^6·weightW k (i+1)·∑_{j<26} prob (i+1) (deepAt j ∧ A) ≤ 390189042` | none | OPEN, restated in `top2752'` without `∧ A` (the full `j < 26` deep sum) |
| 19 | `hm` | :54 | same over `j ∈ Ico 26 36`, `≤ 9286386` | none (consumer `large_note`, Uniform2752LargeCut.lean, grep :206) | OPEN, restated in `top2752'` without `∧ A` |
| 20 | `hf` | :58 | `∑ … ∑_{j ∈ Ico 36 44} prob (i+1) (deepAt j k (i+1)) ≤ 114961936` | none (consumer `large_note`, grep :209) | OPEN |
| 21-23 | `F J L` | :61 | implicit `ℚ` | — | `L` fixed in `top2752'` (`864437447/2^20`); `J := Y + C + G`; `F` stays a parameter |
| 24 | `retain` | :62 | `∑ i : Fin 26, Ordinary2754.retainedAt i ≤ F + 123/1000` (`retainedAt` Uniform2754FinalLoads21.lean:9) | cond, several: (a) `Bulk.retain_natural` (Uniform2752LocalFourM1.lean:96) `≤ D + T + 123/1000` from `direct : directPrice unit (… Temperature.joint sharedRaw.expand …) ≤ D` and `terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T`; (b) `numerical26 guide` (Uniform2754OrdinaryHistoryProbePickGuide.lean:46) + `retained_exact` (FinalLoads21.lean:13), from `tableCost (posted (netComputed guide) 26) ≤ F/10^6` (as in `Receipt.small`, Uniform2752Receipt.lean:49-54); (c) `retainedFour` (Uniform2752LocalFourRetained.lean:23) `≤ retainedPrice Y E` from `FourDirect`, `Due`; (d) `BankLoad.retained_of_warm_terminal_at` (Uniform2752LightWarmTerminal.lean:21) from `warm`, `terminal`; (e) `Later.retained_of_ceilings_at` (Uniform2752LightRetainedBudget.lean:66, marked UNTESTED, takes `now : Current`) | COND in `top2752'` on `table : 10^6 · tableCost (posted (netComputed guide) 26) ≤ F` for a `guide`, by `retain_of_table` (TopInputsComposed) |
| 25 | `joint` | :63 | `Physical.totalCost Physical.exactRows ≤ J` | cond: `splitTotal` (Uniform2754ChainPhysicalInvoiceSplit.lean:35, unconditional) `totalCost exactRows = totalCost tripleRows + totalCost otherRows + totalCost gapRows`; class bounds all conditional: triple `≤ (Prices.targets exactRows).three` (e.g. `assemble` Uniform2754ChainThreeLedger.lean:60, `byBooks` ChainThreeBook.lean:113, `byGrid` ChainThreeGrid.lean:184); other `≤ (Prices.targets exactRows).complete` (`complete` Uniform2754CompleteInvoice.lean:77, `complete_pooled` LightCompletePool.lean:36); gap `≤ 50813/100` (`checkedInvoice` IncompleteD1CellCheck.lean:52, `paidBills` IncompleteD1PaidBill.lean:25, `paid_active` LightActiveBills.lean:18). Values of `Prices.targets exactRows` fields *not read* | COND in `top2752'` on `triple : totalCost tripleRows ≤ Y`, `other : totalCost otherRows ≤ C`, `gap : totalCost gapRows ≤ G` with `J := Y + C + G`, by `joint_of_classes` (TopInputsComposed) |
| 26 | `late` | :65 | `Physical.lateSum ≤ L`, `lateSum := Edge.late * 10^6` (LocalFourM1.lean:26; `Edge.late` unique def, Uniform2754OutsideTripleEdgePrice.lean:78) | cond: `Late.bill` (Uniform2754ChainLateProof.lean:19) `Edge.late*10^6 ≤ 864437447/2^20` (≈ 824.4) from `row : ∀ j ≥ 32, ∀ k i, 3 ≤ i+1 → cell j k i ≤ ticks j k i`; `Rows.aggregateFit` (Uniform2754ChainLateProofDpAggregate.lean:20) `≤ 870209284/2^20` from `DirectFits/ProjFits/IncFits/room`; `pooledFit` (Uniform2754ChainLateProofDpPooled.lean:68) `≤ batchedTargets.late`; `jointLate` (Uniform2753LatePool.lean:57), `jointLimit` (Uniform2753ScalarJoint.lean:21) `≤ quote2753.late` | COND in `top2752'` on `row : ∀ j ≥ 32, ∀ k i, 3 ≤ i+1 → Late.cell j k i ≤ Late.ticks j k i` with `L := 864437447/2^20`, by `late_of_rows` (TopInputsComposed) |
| 27 | `hF` | :66 | `F ≤ 15335/10` | — | short (`norm_num` once F numeral) |
| 28 | `hJ` | :66 | `J ≤ 2034` | `interior_note_le_cap : 2132570680/2^20 ≤ 2034` (LocalFourHM1Joint.lean:32) | in `top2752'` it is `hJ : Y + C + G ≤ 2034`, an input (the class bounds are not numerals on main) |
| 29 | `hL` | :66 | `L ≤ 1144` | — | SUPPLIED in `top2752'`: `norm_num` (`864437447/2^20 ≈ 824.4 ≤ 1144`) |

Totals (30 rows, with B and h counted singly), `top2752` → `top2752'`:

- SUPPLIED: 0 → 13 (3, 4, 8, 9-12, 13-16, 17, 29).
- COND: 4 → 4 (0, and 24, 25, 26 on the smaller inputs above).
- short (data, cap or composition): 18 → 5. In `top2752` they are 3, 4, 8, 9-12, 13-16, 17, 21-23 and 27-29. In
  `top2752'` they are 21-23, 27 and 28, where 28 is now `Y + C + G ≤ 2034`.
- OPEN: 8 → 8 (1 R, 2 hkg, 5-7 h16/h32/h64, 18 rest, 19 hm, 20 hf). Rows 5-7, 18 and 19 are restated, and row 2 has a
  conditional supplier outside `top2752'`.

## 3. Short compositions

Items 1 and 7 are in [Uniform2752TopInputs.lean](../../src/Uniform2752TopInputs.lean). Items 2 to 5
are in [Uniform2752TopInputsComposed.lean](../../src/Uniform2752TopInputsComposed.lean), together
with `SecurityInputsNarrow.top2752'`, which is `top2752` with items 2 to 5 substituted. Items 6 and
8 are not written.

1. **The top itself. Written:** `SecurityInputsNarrow.top2752` in
   [Uniform2752TopInputs.lean](../../src/Uniform2752TopInputs.lean). It is `images2752_certificate k m a (SecurityInputsNarrow.security_inputs R hkg Rp hR h16 h32 h64 A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover rest hm hf retain joint late hF hJ hL)`
   : `Certificate images2752 502029`, under `[Fact (RankStepHoldsNarrow sharedEBank)]`. Statements: Assembly2752Limits.lean:94-97,
   Uniform2752SecurityInputsNarrow.lean:26-67.
2. **hH1 trivial-cover instance. Written,** inside `top2752'` (rows 3, 4, 8-17). `HeavyBillParts.hH1_of_inputs` (Uniform2752HeavyBillParts.lean:80) at
   `Rp := fun k q => prob q (fun a r => Event.regular k a r)`, `hR := fun _ _ _ _ => le_rfl`, `A := fun _ _ _ _ => True`,
   `Bᵢ := fun … => ∅`, `hᵢ` by `simp` (card ∅ = 0), `cover := fun _ _ _ _ h => (h trivial).elim`. Leaves `h16 h32 h64` (on the
   true `Pr[Event.regular]`), `rest` and `hm` with `∧ True`, and `hf`. Caveat: this moves the whole `j < 26` deep mass into `rest`
   (cap 390,189,042) and the `he` spill credit of 303,597 (SpillWire.lean:146) is unused; whether `rest` is then true at that cap is
   a math question, not checked. The module doc (HeavyBillParts.lean:29-33) states this choice as the satisfiability witness.
3. **late via `Late.bill`. Written:** `Physical.late_of_rows`. `late := Late.bill row` with `L := 864437447/2^20`, since `lateSum = Edge.late * 10^6` by `rfl`
   (LocalFourM1.lean:26) and `Late.bill : (row …) → Edge.late * 10^6 ≤ 864437447/2^20` (Uniform2754ChainLateProof.lean:19-21);
   `hL` by `norm_num` (824.4 ≤ 1144). Leaves `row` (per-cell tick bounds) open. Same with `aggregateFit` at `870209284/2^20`.
4. **joint via `splitTotal`. Written:** `Physical.joint_of_classes`, with `J := Y + C + G`, where `Y`, `C` and `G` are
   parameters. `splitTotal : totalCost exactRows = totalCost tripleRows + totalCost otherRows + totalCost gapRows`
   (ChainPhysicalInvoiceSplit.lean:35-36) is rewritten, then `linarith` from `triple`, `other` and `gap`. `hJ` is then
   `Y + C + G ≤ 2034`. All three class bounds remain conditional (row 25).
5. **retain via the receipt table. Written:** `Physical.retain_of_table`. `retain` from `numerical26 guide (x := F) receipt` (PickGuide.lean:46-48:
   `tableCost (posted (netComputed choose) 26) ≤ x/10^6 → tableCost actualFour ≤ (x+123/1000)/10^6`) and
   `retained_exact : tableCost actualFour = (∑ i : Fin 26, retainedAt i)/10^6` (FinalLoads21.lean:13-14), exactly as in
   Uniform2752Receipt.lean:49-54. Leaves the numeric table input for a chosen `Guide`. Alternatively `retain_natural` (LocalFourM1.lean:96)
   with `F := D + T`.
6. **hJ.** `hJ := interior_note_le_cap` at `J := 2132570680/2^20` (LocalFourHM1Joint.lean:32); `hF`, `hL` by `norm_num` at numerals.
7. **Leaf221 route floor. Written:** `Leaf221Glue.certificate_2752_of_leaf_key` in
   [Uniform2752TopInputs.lean](../../src/Uniform2752TopInputs.lean). In `certificate_2752_of_leaf_limits` (Assembly2752Limits.lean:115), `winProb := Strong2754P.win`
   (Uniform2752SecurityImages2752.lean:47), `link := fun _ _ _ => le_rfl`, `floor := FloorBridge.floor_of_key k`
   (Uniform2752FloorBridge.lean:90: `KeyEvidence s A → ∀ adv Q, 1 ≤ Q → Q < 3 → Pr[…] ≤ Q/2^SECURITY_BITS`) using the same `k`.
   Leaves only `leaf`. This does not replace `hkg` on the `security_inputs` route: `security_images2752` uses `hkg` to zero the
   leaf for 3 ≤ Q < 380724 (Uniform2752SecurityImages2752.lean:116-127), where `R` is not available.
8. **Numeric certificate fields.** `fits` (K3), `slots_fit` (S3) by `decide` once `budget`/`slots` are numerals
   (`CYCLE_LIMIT = 2^36`, Parameters.lean:52); `AverageEvidence.failures.small` by `key_split` (KeyFailure.lean:37) on the split route.

Not short: `hkg` (needs a calls-vs-blocks bridge on the keygen prefix, row 2), `R`, and the honest-side simulations (`body` of
`keygen_local`, `Signer.Paths`, `Verifier.Paths`, `PaidSign.Evidence`).
