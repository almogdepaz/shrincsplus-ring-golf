# Verifier ring walk from the guard to the owner opening

[RingWalk.to_owner](../src/VerifierRingWalk2752.lean) takes the
[loaded sibling state](VerifierLoadedGuard2752.md) at PC 7040 and
runs all 46 rows through PC 7260 under the same fixed HASH function.
The namespace is `Alias29.U2752.Verifier.RingWalk`.

## Ordered output

[descend](../src/VerifierRingWalkModel.lean) computes the two output
labels from the accepted digest, the decoded guard, the first 46 marks
and the quarter nonce. It starts with the completed guard at row 45.
At each row it follows the sibling chain and uses the route bit to order
the owner and sibling. For a nonzero row the two labels supply the
pair call one row lower. That row's cap gives the number of owner unary
calls. At row zero the ordered labels are the output.

[Ready.sibling](../src/VerifierRingWalkSibling.lean) uses the
[sibling execution](VerifierRow2752.md) and identifies its request
words and reduction with the ordinary unary calculation.
[Known.pair](../src/VerifierRingWalkPair.lean) connects the
[pair reply](VerifierRingPair2752.md) to the
[unary loop](VerifierGuard2752.md). The cap is positive and the saved
column is below 2,049. The live guard limit in x24 therefore rules
out any further radix changes. Row 1 includes the nonce in the pair
packet only.

[walk](../src/VerifierRingWalkLoop.lean) iterates these transitions.
`AtOwner.pair` identifies x13–x15 and x16–x18 with the two calculated
labels. The original inputs, decoded records, row metadata, rank bank
and image data survive. The owner opening beginning at 7260 is outside
this proof.

## Exact charges

[The cost functions](../src/VerifierRingWalkCost.lean) start with the
sibling of row `i`. The block count is the sum of sibling digits at rows
0 through `i`, plus the sum of caps at rows strictly below `i`, plus
`i` pair calls. The guard chain has already run.

| Component | Instructions | HASH blocks |
| --- | ---: | ---: |
| Sibling with digit d | 15 + 25d + order | d |
| Pair and owner with cap c | 42 + 27c + extra | 1 + c |

The order cost is 15 for a zero route bit and 9 otherwise. The extra
instruction occurs only on row 1. For `k` instructions and `b` blocks,
the ordinary budget in `FixedSegment` is `k + 2b`. The theorem `resume`
charges exactly `k + 132b` cycles and `b` blocks for every remaining
fuel. The difference accounts for 130 cycles per HASH block.
