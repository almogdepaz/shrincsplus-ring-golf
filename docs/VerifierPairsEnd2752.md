# From the typed plain bank to leaf entry

[`VerifierPairsEnd2752`](../src/VerifierPairsEnd2752.lean) joins
[`FirstPlain.Done`](../src/VerifierPlainResult.lean) at PC 9212 to
[`Absorb.AtLeaf`](../src/VerifierAbsorb2752.lean) at PC 10772. The
namespace is `Alias29.U2752.Verifier.PairsEnd`.

## Inputs and endpoints

`advance` takes the completed plain bank at `u`, the original draw
entry at `s`, both unpacked record tables at `s` and the halfword
selector table there. These hypotheses work for each of the four
layers. Successful decoding and coverage are already part of the
plain result.

[`read` and `fields`](../src/VerifierPairsEndFields.lean) identify
the nine suffix values with the typed signature. For a record index
below 131, the value is a member of `w.marks`. The final HT3 record
is `w.lastTip`. Its bound of 2¹²⁰ × 262 equals 131 × 2¹²¹.
The resulting field bounds supply the hypotheses of
[`Absorb.enter`](../src/VerifierAbsorbFields.lean).

`endpoints` starts with `FirstPlain.endpoints` and updates the bank
in increasing order of the nine suffix positions. Each update uses
the accepted digest address, decoded digit, typed tip and previously
completed endpoints. `ends` proves that this fold agrees with the
three executed groups of four, two and three digits.

## Execution and memory

For `n = FirstPlain.remaining l v` and `c = Pairs.cost l + 1`,
`run` proves the following exact costs for the existing image and
any fixed hash function.

| Quantity | Cost |
| --- | ---: |
| Instructions | `c + 546 + 21*n` |
| Ordinary cycles | `c + 546 + 23*n` |
| Compressions | `n` |
| Total cycles | `c + 546 + 153*n` |

The initial [pair writer](VerifierPairs2752.md) and limit increment
cost 98 or 111 cycles. The [absorbing groups](VerifierAbsorb2752.md)
include both later pair writers. `advance` gives the corresponding
`FixedSegment` ending at the same state `z`.

[`Done`](../src/VerifierPairsEndFrame.lean) includes the complete
endpoint bank, saved path cursor, sibling words, rank tables and
signature records. Record preservation uses the two ranges
`[8192,12768)` and `[20480,21632)`. The fixed public words
`[32,48)`, layer metadata `[4320,4400)` and image data from
`Verifier.base` onward retain their values from draw entry.
The leaf HASH and the subsequent tree path follow this segment.
