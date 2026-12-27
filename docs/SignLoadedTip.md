# Paid signer comparison from the third HT3 tip

[SignLoadedTip](../src/SignLoadedTip.lean) starts the remaining tree
obligation at the seek on frame 514. The continuation receives an
interpreter run from the exact initial signer state for this key
and message. The same run supplies the full retained mark range
and the step and cycle bounds of [the two descents](HT3LaunchDown2752.md).

The proof of `Signer.Scan.VisitData.cost_from_next_tip` binds that
prefix directly to the remaining tree execution. This lets the
continuation use the original input and the 389,340 execution
witnesses without proving a result for arbitrary tree entry states.
The prefix uses 380,726 HASH blocks. A zero return takes the reject
path. A nonzero return with `Chosen` runs the saved path and the
count tables, paying one more block for the seed. This gives the
setup condition `380727 + blocks ≤ T.setup`, where `blocks` pays
for the remaining tree execution to the return at `0x1010`.

The comparison accepts either of the two owner continuations in
`SearchTasks`. The remaining tree execution, `Chosen` on success,
the visit and retry conditions, and the numerical budget still need
to be supplied.
