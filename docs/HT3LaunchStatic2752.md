# Root headers at the first parent

[HT3LaunchStatic2752](../src/HT3LaunchStatic2752.lean) proves
`Launch.Loaded.initial` for both keygen and signing. It takes the
result of [the first parent run](HT3Launch2752.md) and recovers
`Before.Initial`, including x3, the root pointer, the caller's link
and the five HASH port registers. It also supplies the original heap
and equality of the 19 fields used by the later frame proofs.

`FirstEntry.Stored.snapshot` keeps the installed heap through the tip
HASH and record write. The next stores change END at frame 512 and
STEP/CUR at frame 256. The relevant words all lie below `0x92200`,
so neither store changes them. This establishes their values only up
to the first seek at frame 256. The subsequent traversal must still
preserve the required fields until the final batches.
