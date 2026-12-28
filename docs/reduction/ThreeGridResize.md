# Recomputing marked mass on the restricted pool

**Paper construction.** Keep the physical event, original lanes including B, and the rolling table fixed. Replace the initial mass for each marked label in the book after fixing its trace and trimming by its live bit. This removes the repeated full charge in [the paired-marker example](ThreeGridMarked.md). It leaves the [idle-marker examples](ThreeGridIdle.md) unchanged. No upper estimate for the new book follows from these examples.

## 1. Definitions

Work in Project and its Opening namespace. The following are Lean-shaped definitions with the same implicit parameters as [assign](../../src/Uniform2754ChainThreeAssign.lean). Here b is the aligned cut and d is the date in the Visit. It matters that the actual generation a of an extra can be one greater than its Visit grade. Use a to find the marker site. Preserve the entire Visit for pricing.

```lean
def generation (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (p : Atom n) : Fin (n+1) → Option ℕ :=
  Fin.cases none fun i =>
    if i = g 0 then some (Ordinary2754.Triple.far s)
    else if i = g 1 then some 1
    else if i = g 2 then none
    else match p with
    | ⟨_, none⟩ => none
    | ⟨e, some (l, ⟨v, _⟩)⟩ =>
      if i = l ∧ 0 < e.val ∧ e.val ≤ remaining j then some v.val else none

def reprice (a : Option ℕ) (S : Finset Seed) (c : Coins.Account) :=
  match a, c with
  | some r, .marked u _ =>
      .marked u (exactRate (u.date + 1 + r) S * 2^46)
  | _, _ => c

def refresh (P : Pool n) (a : Fin n → Option ℕ) : Pool n :=
  { P with initial := fun t i =>
      reprice (a i) (P.seeds t i) (P.initial t i) }

def adjusted (z : Profile n j) (s : Fin 3) (hj : j.val ≤ 27)
    (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) :=
  let b := alignedStart j
  let P := (z.pool s hj g k p).trim b
  (refresh P (generation j s g p)).tighten b
```

Use the existing [tighten](../../src/Uniform2754ChainThreeTight.lean) **after** refresh. It handles empty supports, hot centers and the fresh density at b. In the analogue of [feeAt](../../src/Uniform2754ChainThreeGrid.lean), keep S=labelSeeds and c from assign. Use exactly

```lean
let c' := reprice (generation j s g p i) S c
Idle.debit S.card (resize (alignedStart j) S c') (alignedStart j) l
  (exactRate (alignedStart j) S)
```

Thus no search for a generation, guide metadata field or change to Guide.restrict is required. The helper refresh has no generic validity assertion. Its use here has the extra evidence supplied by the particular assigned guides.

## 2. Soundness from the physical event

**Local lemma.** For each z,s,hj,g,k,p put b=alignedStart j and P=(z.pool s hj g k p).trim b. Then (refresh P (generation j s g p)).valid b.

* Start with rowValid and Pool.trimValid. The seeds, hot flags and codes are definitionally unchanged. This preserves stability, the seed rotation identity and Pool.contains. Reprice preserves Account.hot and is fresh exactly when its input is fresh. Thus the old hot equality and the original [Limits](../../src/Uniform2754CompleteDensityAnchor.lean) suffice.
* Prove the remaining ready field at target t and label i by splitting Fin.cases and the ordered tests in assign and reserveGuide. The inserted, near and basic branches are unchanged. For each archived branch recover exactly the parameters of [archived](../../src/Uniform2754ChainThreeMarked.lean). Far uses (d,a,m)=(j,far s,far s), middle uses (j,1,1), and an extra uses (j+e,v,band v (amountAt v x)). The original extraBand proof supplies grade eligibility and the option at the actual generation. No assumption that the profile was observed is needed.
* Write h=d+1+a and S=P.seeds t i. For any U⊆S the two filters imply U is a subset of the original rootHit support. Every seed of S has the common site at h by Journey.land and markLocation. The original bound h≤44 applies, including when h>b. Apply sparseOfBound with rateBound h S and nonnegativity of exactRate. This gives Sparse play blank S h (exactRate h S * 2^46). Restrict to U by sparseMono. The grade and kept arguments in archived still apply by inclusion. Apply saved, with the original slot zero and grade m, to obtain Stored on U. The old d<b proof completes Account.valid. This holds for every U, as required by Account.ready. The empty case is vacuous for the common-site hypothesis.
* Apply Pool.tightValid to get validity of adjusted. No permutation or renormalization of the seed sample is used. The new mass is at most the old marked mass by restricting the original density bound to S and applying rateLeast at h.

**Book lemma.** Use exactly the rows of manual with D=candidates. Replace the pool at atom p and index l by adjusted z s hj (roles i) k p where z=((D p).equivFin.symm l).val. Use the same unit weight and all Menu fields. The local lemma proves valid. By Pool.trimContains and the unchanged fields of refresh and tighten the new contains predicate is equivalent to the one in manual. Therefore Holds.listed and Holds.covered give the identical cover inequality for every physical bucket and target. Book.paid applies directly. In particular the claim is obtained from the *new* book's validity and coverage, without reversing an upper bound on the old book.

## 3. Statements on main

The following is a parallel construction. Old statements keep their old meanings.

| Layer | Reuse and required variants |
|---|---|
| [Trace](../../src/Uniform2754ChainThreeTrace.lean), [Catalog](../../src/Uniform2754ChainThreeCatalog.lean), [Trim](../../src/Uniform2754ChainThreeTrim.lean) | Keep assign, Guide.restrict, sliceValid, Holds.sliced, Profile.pool, catalog, manual, Pool.trim and its lemmas. Add the local and book lemmas above. |
| [TargetBits](../../src/Uniform2754ChainThreeTargetBits.lean) and Trim | After samePrefix.profileEq and trimEq, equality of seeds and initial accounts passes through refresh by congruence. The generation function is tape independent. Apply tightenedValue to that pool. Define a new costAt by substituting adjusted for the trimmed tight pool, then prove its costEq by the same prefixAvg argument. |
| [Prune](../../src/Uniform2754ChainThreePrune.lean) | Keep zeroDebit, zeroRow, present, possible, reachableRows, profiles, catalogSub and rowsIff. Apply zeroRow to the refreshed pool for the new absent statement and repeat prune for the new costAt. |
| [ProfilePrice](../../src/Uniform2754ChainThreeProfilePrice.lean) | Keep factor, eligible, candidates, covers, Menus. Substitute adjusted and the new costAt in charge, chargeEq, priced, assembled and priceEq. The sum over candidates and the equivalence with row indices stay unchanged. Use the resulting cell and excess in a byMenus variant proved by byBooks. |
| [Grid](../../src/Uniform2754ChainThreeGrid.lean) | Keep labelSeeds, litFor, closing, scalar, factorEq, localRows, localIff, choicesAt, grid, inGrid and cap arithmetic. Substitute the new feeAt in contracted. The new contractedEq reduces by foldColumnsEq since reprice uses only the one label's S, c and generation. Repeat gridSum, gridEq, compactCharge and byGrid with the new costs. |
| [Packed](../../src/Uniform2754ChainThreePacked.lean), [LabelFold](../../src/Uniform2754ChainThreeLabelFold.lean), [External](../../src/Uniform2754ChainThreeExternal.lean) | If used, substitute the new price through prices, grouped and packed and their equalities. pricesLocal still follows from assignAt because generation ignores the lamp vector. Restate any envelope comparison involving those prices and the grid premise of byAverage. Shape multiplicities and row arithmetic are unchanged. |

Neither afterDraw nor evaluateIdle changes. This repair does not invoke the earlier dormant-image proposal, remove options, or presume .late impossible.

## 4. Witness reruns

Run `python3 -I -B docs/reduction/scripts/three_grid_resize.py`. Its first table gives row, booking, revised A,A,B,B contribution and revised all-B contribution of the paired witness at (27,0). Its second table repeats the idle test.

In each paired trace the first eighteen sends force the owner and all eighteen turns. At the first step two allowed owners differ in absolute value by at most 63, so equality of the complementary children forces equal owners and turns. Thereafter use induction from the common parent. The visit at 18 fixes the next turn. At most one of the 1024 suffixes of length ten reaches the marker at 29, since 1024<2049. Existence holds on the same 511/512 share of heads as before. Thus every retained trace has peak exactly one at 29, regardless of turns after the marker. The old peak allowance was 4,192,257 for each of two labels.

| Row 10, j=27, k=0 | Original term μG | Revised term μG |
|---|---:|---:|
| Ordinary and near in A, far and middle in B | 49,775.9900 | 2.832201245e−9 |
| All four in B | 7,634.8137 | 4.344128336e−10 |

Both revised contributions separately lie below their cell booking on every row. Only these summands have been priced. For the separator, direct, margin, row-zero and idle scans both markers are idle and there is no marked extra. Idle.debit is exactly the unchanged cardinality. Rerunning those scripts therefore gives the same bounds. In particular the idle scan's original A subset still exceeds the row allowance on rows 0–9, the delayed near subset on 0–10, and the subset with both cold labels delayed on 0–7. Row 10 still has at least 4.6323479 μG excess against 1.7728163 μG available in the delayed-near test. These obstructions remain open after the marked repair.
