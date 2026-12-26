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

At that seek, `Loaded.untouched` compares the entire frame table with
the original installation. Only two doublewords may have changed.
The tip at frame 512 holds START and END at `0x9a000`. Its parent at
frame 256 holds STEP and CUR at `0x96018`. For each of the other
821 frames, `Loaded.frame` gives all the installer’s readback facts.

`Loaded.beforeStep` recovers every 32-bit read from `0x92040` through
`0x96017`. On this interval `Loaded.common` uses one heap for the 19
earlier words and ten further fields needed by the last grandchild.
`Loaded.grandchild` gives the concrete values, including the START
words for frames 4 and 5.

## The traversal still required

`Middle sk h budget` takes the state produced at that seek. It
requires an actual interpreter run under the same answer function
to a state covered by `Tail`. Its block count plus the corresponding
tail allowance must fit in `budget`.

| Entry to the remaining execution | Required facts | Block allowance |
| --- | --- | ---: |
| [Last grandchild batch at frame 4](HT3Grandchild2752.md) | Preserved headers and starts, current lists, frame-3 closure and frame-2 cursor bounds | 23,044 − k |
| Right batch at frame 3 | Preserved words, incoming lists and closure for the next batch | 14,369 |
| Right batch with unfinished work on frame 2 | Preserved words and starts, incoming lists, completed lengths and cursor bounds | 21,552 − k |
| Left batch at frame 2 | Installed fields and loop input | 7,186 |
| Root scan | Root entry and alignment for a selected pair | 3 |
| Final packet path | Three-block final execution | 3 |

`Tail.bound` uses the initial header facts in the first four cases.
Here k is the current record count on frame 2. For `Tail.grandchild`,
the intervening run must preserve the fields in `Before.Preserved`
and `Grandchild.Same` up to the frame-4 full handler at `0x15f8`.
`Grandchild.Input` supplies the current counts, lists and cursor
bounds. `Grandchild.Closed` requires frame 3 to be full or exhausted.
The bound includes filtering frame 4, handling frame 3 and finishing
any pending work on frame 2.

For entry at frame 3, `Loaded.starts` recovers the two child array
starts from the installer. `Partial.ready`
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

## Resuming after the first parent insertion

[HT3LaunchInsertBound2752](../src/HT3LaunchInsertBound2752.lean)
moves the start of the remaining traversal to `0x13c4` in keygen.
[Loaded.first_insert](HT3LaunchInsert2752.md) executes the first
right draw and parent insertion with the same answer function as
the loader. It establishes `FirstInsertion` and charges two blocks.
The comparison requires no separate premise on the first partner,
HASH input or scan.

`AfterInsert sk h budget` requires the run from that resume point
and the cost of its chosen tail to fit in `budget`. The tail still
refers to the original loaded state, so all six cases remain
available, including the frame-4 batch. `AfterInsert.middle` gives
`Middle sk h (2 + budget)`. Thus `keygen_insert_blocks` bounds the
whole keygen execution by **380,726 + budget** for any fuel.
The run from the resume point to a verified tail remains conditional.
