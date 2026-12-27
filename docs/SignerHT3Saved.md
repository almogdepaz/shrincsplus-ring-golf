# From the original HT3 records to the first paid opening

[Roots.from_root](../src/SignHT3SavedRoot.lean) connects the signer's
[HT3 root routine](../src/HT3RootScan2752.lean) to the
[opening at HT2 entry](SignerHT3OpenPath.md). The namespace is
`Alias29.U2752.Signer.Scan.HT3.Opening`. The result applies to any
fixed HASH and any amount of trailing interpreter fuel.

## Source representation

[Roots](../src/SignHT3SavedSource.lean) describes the two original
subtrees of `OpenScan.chosen t.out`. At the incoming root scan,
`HT3.Root.chosen s i j` puts the pointers at the selected row and
column into x17 and x18 without changing memory. From there
`SaveTop.source` follows each record's child pointers.

* Every visited address is 8-byte aligned, at least `0x80000` and
  readable for 24 bytes. Its first two words store the specified
  node with value below `131 * 2^120`.
* Internal nodes occupy logical indices 2 through 411. Their two
  children have indices `2*i` and `2*i+1`. Leaves occupy indices 412
  through 823 and store their nonce below five in the low 32 bits
  of the third word.

`Roots.selected` derives all 822 source address checks. `Roots.pair`
identifies the two root values with `OpenScan.pair`. `Roots.copied`
derives the opening's `Copied` predicate from the
[stored records](../src/SignSavedPath.lean), using the relocated
links and the verbatim leaf metadata supplied by `SaveTop.Saved`.

## Execution and costs

The combined theorem takes the existing `Ready`, `TopCombine.First`
and `Workspace` premises alongside `Roots`. For a salt index
`r < 2^25`, it assumes that `Digest.select` skips every earlier
index and admits the specified place at `r`, with empty history.
Write `R = HT3.Root.successCost n i j` for the root routine.

| Segment | Instructions at most | Cycles at most | HASH blocks |
|---|---:|---:|---:|
| Root scan, return and branch to `0x1018` | R + 1 | R + 1 | 0 |
| [Copy, split, tables and startup](../src/SignHT3SavedStart.lean) | 55,507 | 55,654 | 1 |
| [Scans through admission](../src/SignHT3SavedScan.lean) | 249 (r + 1) | 378 (r + 1) | r + 1 |
| [Paid decoder and HT3 opening](../src/SignHT3SavedPaid.lean) | 5,833 | 6,058 | 0 |

At PC `0x4d18`, `Admitted` supplies the issuing live scan and
`Paid` supplies both the decoded `AttachedEntry` and the corresponding
`AtHT2`. These give the actual `open3` result, its path and the
quotient and remainder of the first sibling divided by 55,304.
`Cache` retains the heap and path table along with the two gate
tokens and four quotient words at addresses 4992 through 5032.
The frame also retains the bitmap and retry words.

`Roots.first` starts at `0x1018` if the caller already has the
selected state and loader frame. `Roots.admitted` covers skips from
a live scan with the cache projection and an arbitrary history.
Constructing the input trees, finding an admissible digest, the HT2
search and preservation across a failed paid visit are separate
obligations.

## Retained marks through the first opening

[Roots.from_root_kept](../src/SignHT3SavedRoot.lean) additionally
proves `Retained.Kept` from the root scan to PC `0x4d18` with the
same inputs and costs. All 389,340 low pairs and corresponding
32-bit high words agree. The copy, token split, table setup and
paid path preserve both banks by their memory frames. On each
skipped salt, `watched` tracks the banks alongside the saved
projection. Every bank address lies outside the digest writes.
`Roots.start_kept`, `Roots.admitted_kept` and `Roots.first_kept`
provide the corresponding intermediate results. The original
`Cache` and scan interfaces remain available.

[Admitted.row](../src/SignHT3Keep.lean) identifies x11 and the
word at `0x1100` with the selected `open3` index. Given a
[retained range](LeafRetained.md) up to the root scan,
`Admitted.marks` extends the execution witnesses through HT2 entry
for all 945 steps on that row. This includes the initial and
endpoint stores for each of the 22 chains.

The earlier tree traversal must still supply the range at root
entry. For the later [reveal](../src/LeafRetainedReveal.lean),
`Admitted.for_reveal` requires the row word and just the 22
eventually selected records to survive from HT2 entry to the
reveal call. It makes no assumption about the digits at HT2 entry.
