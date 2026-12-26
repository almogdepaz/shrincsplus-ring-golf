# Preserving signer data across the scan

The theorems below are in `Alias29.U2752.Signer.Scan`.

## Selected startup

`Chosen.run_counts` retains `Counts.Done`, including both ordinary
tables and the 42 zero padding words read while adjusting HT3.
It also gives `SaveTop.Saved` for each relocated record, from index
2 through 823. `saved_preserve` transports these records using a frame
on `[0x50040,0x56700)`. The previous `Chosen.run_table` result follows
by taking its HT0 projection.

`Counted.execute_rows` and `Counted.first_of_rows` expose the actual
`Narrow.Done` state before the seed HASH. All addresses from `0x10000`
upward agree with that state at the first live scan. This includes the
new narrow row. For addresses from `0x28000` upward the existing
`execute_high` and `first_of_high` also give the pre-narrow contents.

## Retry

`SignMemoryRetry` adds `withMemory entry h P` to combine the original
history invariant with a predicate `P` on the scan's memory projection.
`Stable P A` gives the addresses needed by `P` and proves that equality
on those addresses preserves `P`. Supported addresses lie within
`[0x10000,0x58000)` or at and above `0xff6000`. This excludes both
history bitmaps and the scratch buffer. `Stable.and` combines two such
predicates using the union of their supporting addresses.

`Live.failed_memory` handles the failed visit's bitmap stores, retry
branch and resumed header. The caller supplies a frame through the
failure site for the previous retry words, bitmap regions and support
of `P`. The width-54 case `Live.failed_table` now uses this theorem
with `stable_counts`. The count recurrence used there is valid for
any uniform width, so both of the signer's ordinary tables can use it.
