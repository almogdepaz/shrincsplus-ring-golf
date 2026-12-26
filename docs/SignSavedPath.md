# From the selected HT3 return to a paid path

[SignSavedPath](../src/SignSavedPath.lean) connects
[the selected setup](SignSelectedSetup.md),
[the stored moduli](SignerPathTables.md) and
[the paid walk](SignerHT3Path.md). The namespace is
`Alias29.U2752.Signer.Scan`.

`Chosen.execute_saved` starts from the successful return branch
at `0x1018`. It uses the same `Chosen` inputs as the original setup.
The source pointers must have the required bounds, the selected
pair must give the supplied mark, and the caller must preserve the
startup words and count workspace from the loaded signing input.
The run reaches the first live scan in at most 55,507 instructions
and 55,654 cycles including one seed HASH.

The extra memory invariant relates all 822 relocated records to their
actual sources, including the leaf metadata and the child pointers
rewritten into the saved heap. The same invariant gives all seven
path rows from the loaded image. `SavedPath.stable` uses only
[`0x50040`, `0x56700`) and [`0xffb300`, `0xffb3d0`).
It can be used with [the retry frame](SignMemoryRetry.md).

For a live scan with this invariant, `Live.saved_to_ht2` takes a
selected digest and its paying path. It discharges the heap-link
and modulus-table premises of `Live.to_ht2` and returns the same
saved records and tables at both the attached entry and the HT2 call.
The bound from `0x13c0` is 5,833 instructions and 6,058 cycles with
no HASH. The proof leaves the HT3 tree invocation before setup and
the work of the three lower trees after the call separate. A caller
returning from a failed visit must preserve the two ranges above.
