# HT3 matched pair insertion

The `Alias29.U2752.HT3.Matched` lemmas connect [partner search](TopSeek2752.md)
and [repeated batch combination](TopBatchNext2752.md) to the
[pair request and stores](TopHash.md), the [twin scan](TopTwins.md)
and the [output update](TopCombine2752.md). Use `Matched.keygen` or
`Matched.signer` for the checked instructions in the two images.

| Boundary | Keygen | Signing |
|---|---:|---:|
| partner | `0x1418` | `0x5ad8` |
| matched | `0x1508` | `0x5bc8` |
| pair HASH | `0x153c` | `0x5bfc` |
| twins | `0x15b4` | `0x5c74` |
| use | `0x16a0` | `0x5d60` |
| right_out | `0x1658` | `0x5d18` |
| filter | `0x16c4` | `0x5d84` |

## One nonroot pair

[HT3Matched2752](../src/HT3Matched2752.lean) proves `run` from matched.
The caller gives the hash ports, nonroot frame, readable child values,
space for the new record and a fitting parent modulus. START and END
delimit n aligned 32-byte entries after the frame. The proof derives
the twin scan layout and the words compared from the actual reply.
The scan costs k ordinary cycles with k ≤ 7n + 8. The complete path
uses 43 + k instructions, 190 + k cycles, one query and one block.
The next PC is resume in mode zero, seek in mode one, and use otherwise.

[HT3MatchedFields2752](../src/HT3MatchedFields2752.lean) proves
`Inserted.fields`. The fresh record retains its two value words,
pointers and label. In the absence of an equal value the new flag
is zero and x26 is unchanged. Otherwise the first equal earlier
record and the new record both carry flag one, and x26 is set.
The comparison is with the original values in the incoming list.

[HT3MatchedUse2752](../src/HT3MatchedUse2752.lean) proves `batch`
from matched in mode two. The output cursor and STOP are unchanged
through insertion. The use sequence appends the original END pointer,
increments USED and reaches right_out in six more cycles if space
remains, or filter in seven otherwise. It requires a writable output
word beyond the frame. [HT3MatchedOutput2752](../src/HT3MatchedOutput2752.lean)
proves `Appended.fields` when that word also follows the fresh slot.

## Two incoming paths

- `partner` in [HT3MatchedSeek2752](../src/HT3MatchedSeek2752.lean)
  starts at the partner test with i unequal labels followed by a match.
  The ordered children must be readable and above the frame. The
  parent modulus must be separate from the saved cursor. The proof
  includes the cursor write and determines the exact packet from the
  original memory and side register. The prefix adds 4i + 9 cycles
  and instructions.
- `next` in [HT3MatchedNext2752](../src/HT3MatchedNext2752.lean)
  starts at right_out. Its `Available` inputs include the frame and
  insertion layout before the scan, a preceding parent frame, two
  lists of readable child values above the packet, and an in-memory
  word at STOP. The scan either completes filtering or issues the
  first new pair. In the latter case the simulation starts at the
  original right_out and includes all skipped labels, reuses and row
  transitions through the request and output stores. The query uses
  the machine state reached by the checked scan.

The proofs leave deriving these entry invariants from the outer tree,
updating the live TWIN information for prior output pointers after a
new insertion, and executing subsequent new requests to the caller.
