# Zero path padding at the first paid visit

The 36 third words of the [path triples](SignerPathWire.md) are at
`0x70d90 + 24*i` for `0 ≤ i < 36`. The proof follows one signer execution
with a fixed HASH. The initial memory supplies the zeros.

## From the loader to the first parent

[SignPadsLaunch](../src/SignPadsLaunch.lean) proves
`HT3.Launch.loaded_signer_pads` for every key, message and HASH.
The signer runs from the loaded image to the first parent seek at
`0x5a3c`, using 380,724 blocks, at most 31,226,469 instructions and
at most 89,047,881 cycles. The result includes the
[retained marks](HT3LaunchVisits2752.md), `Root.Workspace`, `SamePads`
and `ZeroPads` at that state.

The leaf run preserves the inputs, counters, count-table workspace,
history, padding and high data. The companion theorem
`FirstEntry.exact_run_ranges` in
[HT3FirstEntry2752](../src/HT3FirstEntry2752.lean) keeps both sides
of the first tip's writes. The two empty scans then preserve all the
necessary words. The original `exact_run_frame` follows by projection.

## From root combine to the attached entry

The remaining theorems are in `Alias29.U2752.Signer.Scan.PathWire`.
[SignPadsScan](../src/SignPadsScan.lean) starts at a ready root with
a readable first match, a caller workspace and zero padding. The
successful return preserves memory. The companion
`Chosen.run_counts_high` in [SignSelectedSetup](../src/SignSelectedSetup.lean)
preserves words from `0x58000` upwards through saving the heap and both
count calls. The original `Chosen.run_counts` follows by projection.
The row and seed executions then supply `root_setup` with the usual
[visit data](SignVisitData.md) and a padded live scan. This takes one
HASH block and at most `successCost n i j + 55655` cycles.

[SignPadsFirst](../src/SignPadsFirst.lean) proves `admitted` for any
number `r` of skipped salts before a specified hit. Each traced scan
costs one HASH block and at most 248 ordinary cycles. Including the
310 instructions from `0x13c0` to `0x1b48` gives `r + 1` blocks and
at most `378*(r+1) + 424` cycles. The result `Admitted` gives the live
state that issued the successful query, its visit data, the decoded
`AttachedEntry` and zero padding both before the query and at entry.

## Remaining traversal

[SignPadsBridge](../src/SignPadsBridge.lean) combines the two runs in
`loaded_admitted`. Its `ToRoot` premise covers the search from the
first parent seek to root combine. That search must preserve the
workspace and padding, reach a ready root with a readable first match
and determine the scan token. Its cycle allowance includes the root
comparison and return. The theorem also requires the skipped and
admitted digest decisions. It does not establish that either search
succeeds. Preservation through a failed paid visit and retry and
through the calls between path strips remains separate.
