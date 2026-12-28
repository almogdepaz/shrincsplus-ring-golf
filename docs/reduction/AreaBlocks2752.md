# Area sides of the incomplete line by blocks of starts

**Target.** Checklist item 2.1.5, the incomplete line (D1). This note covers its area lengths
(L > 8), the `bill` hypothesis of `areaGenerated` in
[AreaGenerated](../../src/Uniform2754IncompleteAreaGenerated.lean). Both the 2,753 line and the
2,752 candidate keep this line.

**Status.** Paper argument plus numerical checks, nothing more. The block lemma is checked on
random cases. The μG figures come from the area model of the D1 forecast, a double-precision C++
program. No Lean exists yet beyond the two modules on main that §2 cites.

**Decision (28 Dec).** Use node 8, cap the lanes at m = 0, and take blocks of D = 8. The cost is
+14.86 μG on the incomplete line, against the 114 μG spare of the strict 2,752 budget. In return the
kernel work drops from ~10 thread-h (per-stop windows) to about 1 thread-h.

## 1. What is bounded

For each area length L, `unitTotal` is a sum over starts y of leftBill(y) · rightBill(y). Each bill
is a path sum whose spot fee grows with the area bonus. The bonus of a spot depends on where the
spot sits relative to the area slots [y, y+L], and this tilt is what makes the area term small:
the model's factor e^{-5L}.

So any bound that drops y fails:

- Base 1, meaning no tilt, loses the factor e^{-5L}.
- A per-spot maximum over all y costs a factor of about 1e13 at the best tilt.

## 2. Three coarsenings and their price

The μG figures bound the increase of the incomplete line by the sum over rows of
tail × (worst ratio − 1). Here tail is the row's L > 8 area share
(`pack_join_incomp.csv`, 0.0598 μG in all). The worst
ratio is taken over every root r ≤ q and every length of the row. The exact side is the model's own
choice: the minimum over p of the chord over the nodes e = 4, 6, 8, times premium(p, 0) from the
row's moments (`stage_moments.csv`). Both are generated files, not in git; [data/README.md](../../data/README.md#incomplete-area-blocks) lists them with their hashes. Every rate row
is non-negative, so the ratio bounds every dot product the row takes.

1. **Node 8.** [AreaLabelCap](../../src/Uniform2754IncompleteAreaLabelCap.lean) proves that
   labelPrice at the terminal grid is at most 2^j − 1 for r ≠ 1. That is the model's node e = 8 for
   every root. [AreaNodeFee](../../src/Uniform2754IncompleteAreaNodeFee.lean) (`capIE`) turns this
   into one coefficient table per side, valid at every required root. One lane at x = 0.2 serves
   r ≥ 2 and one at x ≈ 0 serves r = 0, with p = 5/1000. **Cost: +3.20 μG.** Serving r = 0 from the
   x = 0.2 lane as well would cost +138 μG.
2. **m capped at 0.** Rows with first generation m ≥ 1 carry tails of 5.7e-4, 3e-6 and 3e-12 μG,
   so pricing them with the m = 0 lane costs little. **Cost: +4.82 μG in all.** The lanes drop from
   336 to 56: 28 lengths times 2 x values.
3. **Blocks of starts.** This is the lemma below, with D = 8. **Cost: +14.86 μG in all.** D = 4
   would cost +8.02 μG and D = 16 +47.9 μG.

## 3. The block lemma

**Lemma.** Let y lie in [y0, y0+D) and let E ≤ I hold entrywise. Then for every spot u,

  areaUnits L h y u I E ≤ areaUnits (L+D−1) h y0 u I E.

**Proof.** Layer i counts the slots a in [0, L·2^i] with residueCount (11+i−j) (a − start). The end
slots a = 0 and a = L·2^i carry weight E and the inner slots weight I. The start is
(2x−1)·2^(10−j+i) − 2^i·y − 1024, so the count depends on a + 2^i·y alone. Write X = a + 2^i·y.

The slots of (L, y) are X in [2^i·y, 2^i·(y+L)]. Since y0 ≤ y and y + L ≤ y0 + L + D − 1, these lie
inside the slots [2^i·y0, 2^i·(y0+L+D−1)] of (L+D−1, y0). Compare weights slot by slot:

- An inner slot of (L, y) is an inner slot of the larger area.
- An end slot of (L, y) is an inner or an end slot of the larger area, so its weight E is at most
  the larger area's weight there.

Every count is non-negative, so the sum over the smaller set is at most the sum over the larger
one. ∎

For the coefficients of node 8, E ≤ I holds because `capFee` at mult 1 is at most `capFee` at
mult 2 (the base is at least 1). The area fee is monotone in the units. So the side at every y of a
block is at most the side at y with one fee, f_{y0, L+D−1}, and that fee is shared by the whole
block.

[AreaBlocksLemma.py](scripts/AreaBlocksLemma.py) checks the lemma on 93,932 random cases, using
exactly the counts above.

The figures of §2 come from [AreaBlocksCost.py](scripts/AreaBlocksCost.py). It compiles and runs
[AreaBlocksModel.cpp](scripts/AreaBlocksModel.cpp), which is the D1 area model `forced_tilt.cpp`
with the block pass added. With D = 1 the model's output is unchanged. Worst block/exact ratio of
the side sum over L = 9…36, at node 8 and m = 0:

| D | x = 0.2 | x ≈ 0 |
|---:|---:|---:|
| 4 | 2.04 | 1.52 |
| 8 | 4.98 | 2.61 |
| 16 | 25.3 | 6.29 |

## 4. Why blocks cut the work

One fee per block helps only if one pass yields the sides at every start of the block. Today's
`SideEval.evaluate` runs from each stop down to 0, one stop per vector digit. A per-stop window
then costs about 0.33 s per (lane, y) at 8 GB, which comes to ~10 thread-h for 56 lanes. That was
measured: a window at 2048 endpoints with 116 digits is killed at 9.8 GB.

A forward pass from 0 upward reads the path sum to every y in turn, and the spot fees do not
depend on direction. Vectorised over (lane, side, block) digits, D = 8 gives:

- 56 · 2 · 256 = 28,672 digits;
- ~150-240 forward sweeps of ~20 s, so ~1 thread-h at ≤ 8 GB;
- source below 1 MB, since each sweep emits one scalar per lane: the sum of left · right over its
  blocks.

## 5. Lean still to write

1. The block lemma for `areaUnits`. It is a counting argument, close to `endsLe` and `layerBound`
   in [AreaFee](../../src/Uniform2754IncompleteAreaFee.lean).
2. A forward integer sweep that dominates leftBill at every stop. The integer recursion rounds up
   at every step, so the forward sweep need not equal `evaluate`. It only has to upper-bound the
   rational path sum, and its proof parallels the chain from `Prices` to `evaluate`.
3. The kernel sum of left · right over the blocks, which gives `areaGenerated`'s `bill`.
