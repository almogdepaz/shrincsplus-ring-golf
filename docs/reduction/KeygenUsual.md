# The `usual` input of the keygen allowance (2,752)

Status: approach and estimate (stages 1 and 2), math plan (stage 3). No Lean yet.

`Local.allowance_budget` (`src/TopAllowanceBudget.lean`) needs, for good draws ω,

    Top.scanBlocks scan sk (extend D ∅ (split.symm ω).1) ≤ 18 + reads (sample ω).2

where `reads a = calls tree 1 (experiment.tape a)` (`src/TopAllowanceTree.lean`) is the
cost of the lazy alternating scan (`TreeCost.calls`, `Pair.used`) on the experiment's fresh
lists. `scanFull_blocks` (`src/Top2752ScanBlocks.lean`) already gives `cap`.

## Estimate: the scan is the model, block for block

The model at a join with child list length n and demand T reads child entries one at a time, the
left child first and then alternating, and stops at the first length with T equal residue pairs
(or at 2n). It then demands (s+1)/2 entries of the left child and s/2 of the right. A leaf costs
nothing at itself: each of its entries is one read at its parent.

The first pass of `Top2752Scan` does the same. A node delivers one entry per queued matching
pair. It reads a new child entry only when its queue is empty, alternating left first. The fuel is
2n. So to deliver t entries it reads exactly the shortest prefix with t pairs, and each read is
one block: a tip call at a leaf, a join call at a join.

`scripts/KeygenUsualCoupling.py` checks this pathwise. It takes each node's list in the model to
be the machine's entries at that node, in the order produced. It recomputes `TreeCost.calls` and
compares the result with the machine's first-pass call count:

    keys 0..39 (Random(1000+k)): machine calls = model reads on every key,
    first pass picked on every key, and the model never needs an entry the machine did not make.

So on good draws `scanBlocks = reads`. The 18 is spare.

## Plan (stage 3)

The difficulty is only the coupling: `sample` and `split` must be bijections, and the scan is
adaptive. Which query gives the k-th entry of node j depends on earlier answers.

1. **Ω, sample and draws.** Take Ω := experiment.Ω × Rest and `sample` a fixed product
   regrouping. A join's experiment tape holds both child lists' raw 120-bit values (left first).
   The root holds 19-bit labels: Fin 2^120 ≃ Fin 2^19 × Fin 2^101, by low bits. Each `Draw x i`
   is then a fixed regrouping as well: the site's coordinates are its two child lists, and the
   prefix is everything else. Nothing here is adaptive. `good := ¬ Exceptional x`, so `rare`
   holds by definition.

2. **split: the swap coupling** (generic, any `OracleComp HashSpec α`). Positions are
   (node j, k < cap j), each holding a full 256-bit answer. Run the computation on the table
   t : D → V, with a cache. At the k-th fresh scan query of node j (node read off the query
   header), swap t[q] with tape[j, k]. Other queries read the table. The inverse runs the
   computation against the tape oracle ("seen: cached; scan query of node j, k-th fresh:
   tape[j, k]; else table") and swaps back. Both runs see the same answers, so both maps are
   total and inverse to each other. Pad := Pos → V. Positions are exactly the experiment's raw
   coordinates: every node c in 2..823 is a child of a join, with cap c = the parent's child
   length (`schedule`). So V ≃ Fin 2^120 × Fin 2^136 per position gives
   Rest := (D → V) × (Pos → Fin 2^136) × (root positions → Fin 2^101). Statement: `evalWithAnswerFn (extend D ∅ (split.symm ω).1) p` and `compBlocks`
   are those of p under the tape oracle of ω.

3. **The scan under the tape oracle.** Off `Exceptional`:
   * no site has two equal full values, so every join query is fresh (two distinct child pairs
     give distinct query bytes) and the k-th entry of node j is tape[j, k];
   * no site is short, so the first pass picks (the argument of `empty_short`: the last
     underfilled node has full children and too few matches);
   * then the first-pass calls equal `TreeCost.calls` on the tape lists, by induction over the
     heap: the nextP/fillP delivery of t entries reads `Pair.used (n+n) t`.

   Hence `scanBlocks = reads ≤ 18 + reads`.

Points to settle in the Lean: the node index of a query is decoded from its header (`joinQuery`:
idx1 = j − 2^d, idx2 = 8 − d; `tipQuery`: `leafOf` is injective on 412..823). Scan queries never
repeat a prefix query; the tape oracle's cache makes the coupling exact even if one did, but the
"k-th entry = tape[j, k]" step needs them fresh. Position counts: a node makes at most cap j
entries (`St.Capped`), and the experiment's lists have cap entries (`schedule`).

Size guess: generic swap lemma 300–500 lines; scan versus `TreeCost.calls` 600–900; assembly
about 300.
