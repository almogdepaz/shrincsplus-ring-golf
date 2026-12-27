# The last HT3 edge of the 2,752-byte verifier

[VerifierTop2752](../src/VerifierTop2752.lean) proves the verifier
suffix from PC 12000 through HALT in `Alias29.U2752.Verifier.Last`.
[VerifierTopCode](../src/VerifierTopCode.lean) locates all 69 words of
[`Verifier.top`](../src/VerifierImagePath.lean) in the actual
[image](VerifierImage2752.md). The proof follows each branch.

## Entry at PC 12000

[`Entry`](../src/VerifierTopSteps.lean) requires the following values.
Addresses are in bytes, and each pair lists the low word first.

| Location | Value |
|---|---|
| x20, x21 | Current child `x`, any 128-bit node |
| 12608, 12616 | Quotient `q` in `[0, 2^62 * 190214365)`, the type of [wire field 139](../src/Wire2752Sig.lean) |
| 4384 | Digest token `m` in `[0, 75723)` |
| 32, 40 | Supplied public key `pk`, both words |

Any x22 is allowed. The caller still has to reach this PC, supply the
unpacked quotient and current node, retain the token and key, and
relate x22 to the path. These results cover only the suffix.

## Reconstruction and order

[VerifierTopWords](../src/VerifierTopWords.lean) gives the
natural-number calculation. Division rounds down.

```
digit = (pk % 5 + 5 - (x / 2^19) % 5) % 5
y = ((q * 75723 + m) * 5 + digit) * 2^19 + x % 2^19
```

The two multiply-adds and the shift fit in 128 bits even for the padded
last quotient. The check before inserting the low 19 bits is equivalent
to testing the entire `y` against `131 * 2^120`. The `cutoff` example
checks consecutive candidates immediately below and at this threshold
with the same quotient and token.

* At or above the threshold, `Entry.reject` and `Rejected.execute`
  give a failing HALT at PC 12208 with x10 = 1 and no HASH.
* Below the threshold, `Entry.advance` supplies
  [`Compare.Entry`](VerifierCompare2752.md) at PC 12276. An even x22
  selects `(x, y)` and an odd x22 selects `(y, x)`. Both paths preserve
  all memory up to the comparison or the early HALT.

`Entry.sim` and `Entry.execute` follow the three
[`Pk.root`](../src/Alias29PkQueries.lean) queries on that pair. The
machine succeeds with x10 = 0 exactly when the result equals `pk`.
A mismatch gives failure with x10 = 1. Both preserve the supplied key.

`Entry.roundtrip` specializes this result to a sibling below the node
radix, with matching low 19 bits, its own quotient and token as in the
[signer's split](../src/Top2752Retained.lean), and the supplied key
equal to the ordered pair's root under the same answer function.
It derives the missing base-five digit from that key and proves success.

## Exact costs from PC 12000

| Path | Top instructions | Top cycles | Instructions through HALT | Cycles through HALT | HASH blocks |
|---|---:|---:|---:|---:|---:|
| Out of range | 53 | 86 | 53 | 86 | 0 |
| Current child first | 61 | 94 | 140 | 584 | 3 |
| Reconstructed child first | 62 | 95 | 141 | 585 | 3 |

The odd path executes an extra jump. The comparison adds 79
instructions and 490 cycles for either key outcome. `stage` bounds the
last edge by 95 ordinary cycles and zero blocks.
`Entry.within` composes it with `Compare.finish` to bound every fuel
cutoff by 195 ordinary cycles and three blocks.
