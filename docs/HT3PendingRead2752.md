# Pending frame-2 reads after the right HT3 batch

The `Alias29.U2752.HT3.PendingRead` results extend the
[closed frame-2 case](HT3Before2752.md). Starting at full on frame 3,
they allow a live partner cursor, a fresh draw, or any mixture of
subsequent misses and insertions. Input registers and list metadata
are still the [installed fields and dynamic lists](HT3BeforeStatic2752.md).

## Inputs

[Ready](../src/HT3PendingData2752.lean) describes words on frame 2
and the children it reads, frames 4 and 5. START and COMPLETE must be
between `0x2060` and the end of memory and congruent to 16 modulo 32.
The sum of completed lengths, as computed by the machine, and STEP
are at most 2,984. A nonzero CUR must satisfy the same address bounds
and alignment, and STEP must then be less than 2,984. No label
comparison result or HASH answer is assumed.

[ready_of_lengths](../src/HT3PendingKeygen2752.lean) reads the two
starts from the installed heap at `0x1bc870` and `0x1d6c10`. It
requires that the starts are still present, that each COMPLETE
corresponds to a length of at most 1,492 records, and that STEP and
CUR satisfy the bounds above. The frame-3 batch preserves these
facts during filtering and transfer to frame 2.

## Execution

[prepare](../src/HT3PendingDraw2752.lean) handles the order of the
seek, join and batch draw tests, taking up to 26 ordinary instructions.
A saved cursor goes straight to the current row. A new draw can end
the pass if the sum of the two lengths has been reached.

[row](../src/HT3PendingScan2752.lean) checks the draw, clips the
partner range and executes the ordered scan. An exhausted row or a
draw outside the completed prefix increments STEP and clears CUR.
A hit orders the pointers, stores the incremented cursor, and reaches
the nonroot matched handler. Its one-block HASH, record stores, twin
scan and END update preserve the pending fields, link and previously
filtered right list. The new END increases the record count by one.

[loop](../src/HT3PendingLoop2752.lean) uses the decreasing integer
`(2984 − STEP) + (7183 − k)`, where k is the current record count.
The entire pending pass issues at most `7183 − k` calls. Each turn
costs at most 2,147,530 steps, allowing a scan across all of memory.
The final dispatch has a further 26-step allowance. The remaining
left batch and root selection take at most 113,175,002,102 steps by
substituting the two capacities in the existing structural bound.
These estimates are for termination and do not establish contest
cycle limits.

## Compression bound and remaining gap

[reach](../src/HT3PendingKeygen2752.lean) composes this loop with the
right batch in both actual images. Through the saved HT3 return,
calls equal blocks B, B is at most `21549 − k`, and cycles equal
steps plus 147B. Here k is the frame-2 record count at the frame-3
full entry. The signer result ends at the return. Keygen continues
through the three final one-block calls and public-key write to
successful HALT given sufficient fuel.

`keygen_bound` permits either the earlier `Before.Closed` condition
or `Ready`. It gives at most **21,552 − k blocks** from the frame-3
entry for every fuel and hash function. The earlier 14,369-block
estimate remains available when the pending pass is already over.
`installed_bound` links this to actual frame installation. Reaching
that frame-3 entry, the dynamic counts and cursors, and preservation
of the initial words through the intervening traversal remain caller
obligations.
