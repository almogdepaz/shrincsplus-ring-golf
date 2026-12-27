# From the digest gate to the ring digits

[VerifierPosition2752](../src/VerifierPosition2752.lean) continues the
[verifier image](VerifierImage2752.md) from the branch at PC 4368.
The theorems are in `Alias29.U2752.Verifier.Locate`. They use the public
image, arbitrary verification inputs and an arbitrary fixed hash function.

[Locate.start](../src/VerifierPositionLoaded.lean) retains the digest and
a memory frame across the original 68 instructions. The HASH input is the
tag-3 query formed from the low 92 signature bits and the message.

* If the digest fails `Uniform2752.Digest.good`, `rejected` proves that
  `Submission.run` returns `none` after 219 cycles and one compression.
  The branch, two ADDIs and HALT take the total to 72 instructions.
* If the digest passes, `accepted` gives the machine state just before
  `ringDigits` at PC 4728. For any remaining fuel it rewrites execution
  to the suffix with the exact prefix charge. This is an intermediate
  digest check. The verifier can still reject the signature later.

## Exact prefix costs

The selector uses unsigned comparisons of the weighted cell index in
x9. [Locate.packet](../src/VerifierPositionWords.lean) relates the cell
to `Uniform2752.Digest.layout`. All ranges below include both endpoints.
Each path has one compression and the totals include the initial HASH.

| Cell index | Profile | Column | Row | Instructions | Cycles |
|---|---:|---|---|---:|---:|
| 0–223,142,399 | 0 | 0–959 | 0–311 | 110 | 284 |
| 223,142,400–231,329,279 | 1 | 960–991 | 0–311 | 115 | 289 |
| 231,329,280–310,049,279 | 2 | 0–959 | 312–411 | 119 | 293 |
| 310,049,280–312,698,879 | 3 | 960–991 | 312–411 | 120 | 294 |

[The checked paths](../src/VerifierPositionCode.lean) include the jumps
out of each nested branch. The six MUL, DIVU or REMU instructions in
the index calculation and three in the selected box add 27 cycles above
the additional instruction count.

## State available to the next proof

`Located` puts the packet column in x16, the row in x12 and the second
9-bit digit in x13. `firstDigit` recovers the first 9-bit digit from the
HASH output at 4160. The full output, typed verification inputs and
`RankFront.Loaded` tables survive. The two new stores write x17's token
at 4384 and the path profile at 4392. The low profile bit selects
columns from 960, and the high bit selects rows from 312.

`advance` also specifies register preservation and all unchanged memory
words relative to PC 4368. `Located.next` gives `CodeAt` for the next
block. Execution of that block and the remaining verifier is still open.
