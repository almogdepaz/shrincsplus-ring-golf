# Top-child tokens in the 2,752 signer

[`SignTopTokens.lean`](../src/SignTopTokens.lean) proves the final part of
[`save_top`](../generators/sign_image_2752.py) in step 1 of the
[signer run](SignerImage2752Run.md). The namespace is
`Alias29.U2752.Signer.TopTokens`.

`run` starts at PC `0x107c`, immediately after the copy loop. It assumes
only that PC, the state pointer `x2 = 0x18d0` and the saved heap base
`x3 = 0x50000`. The first two words of heap entries 2 and 3 give the
left and right children as unsigned little-endian values. Their pointer
words play no role. The proof checks the instruction slices against
`Signer.image`, including the 18 instructions at `0x151c` used by
both calls to [the 128/64 divider](../src/Alias29StartDiv.lean).

For a child `x`, the operand is `h = x / 2^19`. The final DIVU computes
`(h % (5 * 75723)) / 5`, equal to `(h / 5) % 75723`. The quotient from
the subroutine survives the DIVU. `Exit.stored` identifies all six words
with the [retained top split](../src/Top2752Retained.lean).

| Child | Input words | Token | Quotient, low then high |
|---|---|---|---|
| Left | 327744, 327752 | 4992 | 5008, 5016 |
| Right | 327776, 327784 | 5000 | 5024, 5032 |

`Stored.bounds` gives both token bounds below 75,723. `Stored.tokens`
supplies the token lookup used by [`Scan.TargetReady`](../src/SignGateTarget.lean).
For an HT3 leaf below 256 it reads the right child's token, otherwise the
left child's, exactly as in `Top.markFor`. `Stored.tokens_of_keeps`
transports that lookup through [`Scan.Stores.Keeps`](../src/SignStoreFrame.lean).

Execution reaches the first count-table setup at PC `0x10ec` within
1,324 ordinary instructions and 1,342 cycles. Memory outside
`[4992, 5040)` and all registers except x1, x5–x7, x10–x13 and x28
are preserved.

The input words may be arbitrary. To identify them with a particular
pair of 129-bit tree nodes, `pair_eq` takes the four word equalities
and a bound below `2^128` for each node. The preceding tree and copy
steps must supply that connection. The stronger bound for the wire
field and execution of the count tables are separate obligations.
