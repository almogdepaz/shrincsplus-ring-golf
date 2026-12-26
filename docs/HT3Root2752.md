# HT3 root combination and return

The [shared return proof](../src/HT3RootReturn2752.lean) connects
[combine_root](TopBatchCombined2752.md) to the [return stubs](TopCall2752.md)
in both images. The lemmas live in `Alias29.U2752.HT3.Root`.

| Boundary | Keygen | Signing |
|---|---:|---:|
| Root combine | `0x1640` | `0x5d00` |
| Offer | `0x1708` | `0x5dc8` |
| Miss | `0x1728` | `0x5de8` |
| Return address | `0x1020` | `0x1010` |

`Ready` requires the root PC, x4 = x6, two readable child lists
with lengths m and n, and the saved link at the control pointer.
The search compares labels at offset 24 in row-major order. The first
equal pair is unique. Its two pointers must be 8-byte aligned for the
loads. The scan sets x7 to two, so a previous twin indication in x26
cannot send this offer back to batch.

The returned limbs are the two original 128-bit values at the selected
pointers, or four zero words on exhaustion. Both paths preserve the
entire incoming memory through the return. For zero-based indices
i and j, success costs `(8n + 6)i + 8j + 24` steps and cycles.
Exhaustion costs `(8n + 6)m + 13`. Neither path consumes a hash block.

## Key generation

[HT3RootKeygen2752](../src/HT3RootKeygen2752.lean) proves `keygen`
on the concrete submission. The first pair determines the root
packet. Exhaustion uses the same computation on two zero nodes.
The resulting `Keygen.FinalPath` includes the scan, return and three
one-block calls. It reserves 94 ordinary cycles after the return,
excluding the final halting instruction.

## Signing

[HT3RootSigner2752](../src/HT3RootSigner2752.lean) proves `signer`.
A miss reaches failure five cycles after the return with zero calls.
On success `Readable` requires valid addresses for the 822 records
reached by following the original pointers. The address calculation
uses the incoming memory and the first pair. It also implies the
alignment of both selected pointers.

The branch and copy add 14,383 cycles and instructions, ending at
`0x107c`. The copy retains all 822 node values. It relocates internal
links and preserves leaf metadata. The original heap is unchanged.
Only addresses in `[0x50040, 0x56700)` may be written.

[HT3RootScan2752](../src/HT3RootScan2752.lean) ties both token inputs
to the selected pair. With the caller's state pointer and startup words
preserved, `counts` keeps the 822 saved records through both count
calls. `live` reaches the first scan with the mark computed from the
original pair, using at most 55,508 instructions and 55,655 cycles
after the return. Only the seed call consumes a block in this interval.

These claims begin at root combination. Establishing the input lists,
link and selected subtree bounds from earlier traversal is a separate
obligation.
