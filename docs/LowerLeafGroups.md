# Complete lower leaf calls

[LowerLeafBridge](../src/LowerLeafBridge.lean) proves
`LowerLeaf.All.build` for a fixed HASH answer function. Its entry
conditions are the layer's leaf PC and x2 equal to `0x18d0`. The proof
uses the [single-group execution](LowerLeafGroup2752.md). Its trace
covers the seven entry instructions, the full groups of twelve leaves,
the last group of eight leaves and the return to x1 with bit zero
cleared. It preserves x1 and x2.

| Layer | Entry | Return PC in caller | Leaves | HASH blocks | Cycle upper bound |
|---|---|---|---:|---:|---:|
| HT0 | `0x3e08` | `0x3758` | 512 | 570,411 | 124,854,726 |
| HT1 | `0x491c` | `0x41fc` | 992 | 917,683 | 211,107,625 |
| HT2 | `0x5420` | `0x4d28` | 512 | 570,411 | 124,854,769 |

`All.prices` checks these totals. The block counts are exact. Cycle
bounds sum the group allowances, including a selected leaf allowance
in each group. The tree prologue and search are outside these totals.

[LowerLeafRanges](../src/LowerLeafRanges.lean) proves that later
groups leave earlier triples intact. `Built.cuts` gives the actual
execution before, during and after any group. `Stored.word` identifies
each of its nine words per leaf at return. Once the selected group has
run, later groups also preserve its entire mark buffer.

`LowerLeafBridge` discharges
`Signer.Scan.Attached.Route.LowerCall.Leaves` with `LowerCall.leaves`.
The stack condition follows from the tree request. The `Loaded`
predicate retains the trace and group cuts. `LowerCall.run_with_leaves`
still requires the request, safety of the caller's extra words, count
table contents and the start and continuation proofs for the search.

## Readback at the first search

[LowerLeafVisit](../src/LowerLeafVisit.lean) locates the execution of
leaf `f` precisely at group `f / 12`, offset `f % 12`. For every
`f < LowerLeaf.count l`, `LowerCall.Initial.read` takes `Loaded` and
`Initial` and recovers the leaf’s seed, tree index, chain execution
and final dispatch. The nine words starting at `0x80000 + 72*f` in
the search state equal the corresponding endpoint words in the
pre-export state of this leaf. For the selected index, the mark buffer
also agrees with the state immediately after that leaf’s dispatch.

`LowerCall.Loaded.read` permits later reads whenever `Available` holds
between the leaf return and the read state. Subsequent search steps
are outside this proof.
