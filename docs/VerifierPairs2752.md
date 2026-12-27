# Pair writes in the 2,752-byte verifier

[`VerifierPairs2752`](../src/VerifierPairs2752.lean) follows the
[plain chains](VerifierPlain2752.md) to the first absorbing loop body.
The namespace is `Alias29.U2752.Verifier.Pairs`.

## First group

[`write`](../src/VerifierPairWriter.lean) starts at PC 9212 with the
completed [endpoint bank](../src/PairWriteCode.lean) and its length in x3.
Five setup instructions initialize x20, x21 and x22. Six full pairs take
90 instructions. [The test at 9592](../src/VerifierPairCode.lean) masks
x3 and branches over the padded writer for even lengths. Both paths
reach PC 9652. [`run`](../src/VerifierPairEntry.lean) also executes the
increment of x3 by four, reaching the first loop body at PC 9656.

| Layers | Endpoints | Slots | Cycles to 9652 | Cycles to 9656 |
| --- | ---: | ---: | ---: | ---: |
| HT0, HT2 | 12 | 6 | 97 | 98 |
| HT1, HT3 | 13 | 7 | 110 | 111 |

`Ready` gives the unchanged endpoint bank, x24 mask bound and the
[`PairWrite.Prefix`](../src/PairWriteTier.lean) for absorbing digit zero.
On odd layers, `Ready.padded` puts endpoint 12 and zero in slot 6.
The right stores use x0 and x20 advances to endpoint 13. Each slot starts
at `0x3600 + 72*p`. The only possible writes are the packed high bits,
tree and four low limbs at offsets 0, 16, 40, 48, 56 and 64. The three
mutable words at offsets 8, 24 and 32 retain their prior contents.

x1 holds the layer, x4 the control row and x9 the first selector pointer
location. x25 still indexes the first absorbing digit. The result retains
the leaf and tree, saved path pointer, sibling, decoded digits, rank
tables and control rows. [`initial`](../src/VerifierPairSelectors.lean)
locates the 580 halfwords in the loaded image at `base + 0x2208`.
`Ready.selector` verifies all nine addresses read via x9.

## Costs and scope

`fromDraw` starts at PC 8188 with the same assumptions as
`Plain.fromDraw`, including the successful draw, quotient and sibling
bounds, coverage and plain field bounds. It adds the cycles to 9656
above to both the instruction count and physical cycle cost. The number
of compressions stays at one plus the sum of the plain digits. If the
selector table is present at draw entry, it is still present at 9656.

[`Later.run`](../src/VerifierPairLater.lean) handles both later writer
sites. It assumes that the intervening loop has supplied x3, the extended
bank, the previous prefix and the old x20 and x21 pointers. The first
two instructions rebuild x22 from x24. The remaining instructions
append the new slots and preserve all earlier slots.

| Completed absorbing digits | PC interval | New slots | Instructions and cycles |
| ---: | --- | ---: | ---: |
| 4 | 9960 to 10088 | 2 | 32 |
| 6 | 10396 to 10464 | 1 | 17 |

The later results leave the next group limit increment to the caller.
The absorbing loops themselves remain separate obligations.
