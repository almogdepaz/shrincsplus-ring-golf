# Keygen from the loader to a verified tail

[HT3LaunchBound2752](../src/HT3LaunchBound2752.lean) counts HASH
blocks on the official keygen image for any fixed answer function
and any instruction budget. Its theorems are in
`Alias29.U2752.HT3.Launch`.

The [prefix](HT3Launch2752.md) starts at the loader and includes all
412 leaves and the first tip query. It reaches the first seek at
parent 256 with 380,724 blocks charged.
[Loaded.initial](../src/HT3LaunchStatic2752.lean) recovers the
installed root and child headers there. The proof uses preservation
across the tip record writes and both empty scans.

## The traversal still required

`Middle sk h budget` takes the state produced at that seek. It
requires an actual interpreter run under the same answer function
to a state covered by `Tail`. Its block count plus the corresponding
tail allowance must fit in `budget`.

| Entry to the remaining execution | Required facts | Block allowance |
| --- | --- | ---: |
| Right batch at frame 3 | Preserved words, incoming lists and closure for the next batch | 14,369 |
| Right batch with unfinished work on frame 2 | Preserved words and starts, incoming lists, completed lengths and cursor bounds | 21,552 − k |
| Left batch at frame 2 | Installed fields and loop input | 7,186 |
| Root scan | Root entry and alignment for a selected pair | 3 |
| Final packet path | Three-block final execution | 3 |

`Tail.bound` uses the initial header facts in the first three cases.
For a pending frame 2, k is its current record count. `Loaded.starts`
recovers the two child array starts from the installer. `Partial.ready`
combines these with the completed lengths, STEP and CUR to cover
remaining partner scans, new draws and insertions. The cheaper closed
case remains available when frame 2 needs no further work.
The final path comparison evaluates a sufficiently long execution,
then uses monotonicity for shorter runs.

Given `Middle`, `keygen_blocks` bounds the loader execution by
`380724 + budget`, including runs whose fuel expires inside the prefix
or traversal. It does not prove that the traversal reaches one of
these tails within a specified budget. The cycle limit and moment
estimate are also separate.
