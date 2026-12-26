# One complete offer to an upper signer level

`SignUpperTree` composes the [lower tree call](SignUpperOffer.md),
[draw](SignOfferUpper.md), [split and both digit loops](SignUpperSplit.md),
[screen](SignUpperScreen.md) and caller return instructions.
The namespace is `Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback`.

For a fixed oracle, `run` takes the entry PC, x3 control pointer,
saved link, x2 state pointer, positive 32-bit count, bounds on the two
child records and the target level's `UpperDecode.Table`. It executes
one HASH and returns a `Completed` state. The index, refusal counter
and exit all refer to the original state and the answer to the actual
packet. There is no premise about what the callback does.

* The draw passes exactly when the low 144 bits pass the cutoff and
  the decoded carry equals the requested carry at `0x18f0`.
  `drawn_iff` relates this test to `Draw.decode`.
* A passing draw writes the unranked digits starting at `0x42000`.
  A screen refusal increments the word at `0x18f8`. Its new value
  yields status zero below 14 and four otherwise.
* `Completed.selected_iff` characterizes return to the caller with
  x10 equal to one. The draw must pass, the unranked word must satisfy
  `Screened` and the first-pass twin check must allow the selection.
* `Completed.table` preserves the count table for any of the three
  targets. `Done.count_frame` preserves each memory word from
  `0x10000` up to `0x42000` exclusive. `Completed.keeps` preserves
  the tokens and high memory required by the scan.

## Cycle bounds

A gate miss costs at most 267 cycles including the HASH and return.
For a passing draw with selected split sum `j`, the bound is
`194 + 3146 + screen budget + 20*j`. This includes 169 cycles through
the HASH, at most 76 at the gate, at most `3070 + 20*j` to split and
unrank, and at most 25 for the return instructions.

| Target | Maximum split sum | Screen budget | Complete offer bound |
| --- | ---: | ---: | ---: |
| HT1 | 396 | 386 | 11,646 |
| HT2 | 434 | 353 | 12,373 |
| HT3 | 397 | 452 | 11,732 |

`run` proves a common upper bound of 12,373 cycles and the separate
gate-miss and split-dependent bounds. With no remaining count,
`empty` takes five cycles and uses no HASH. These bounds cover one
offer. A later search after resumption starts at its own program counter.
