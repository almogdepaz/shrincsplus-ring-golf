# From a path exit to the next draw in the 2,752-byte verifier

[VerifierDraw2752](../src/VerifierDraw2752.lean) connects the
[repeating parent reader](VerifierParent2752.md) to the
[WOTS draw](VerifierLayerDraw2752.md) and the first instruction of the
split decoder. The namespace is `Alias29.U2752.Verifier.DrawEntry`.

## Inputs and path

[`Data.of_loader`](../src/VerifierDrawEntry.lean) uses the accepted
digest at unpacker entry, agreement with that state at words 4320
through 4352, and agreement with the loader from `Verifier.rows` upward.
It supplies the four control rows, the split tables, and the tree and
leaf positions for each layer. `Data.keep` transports these facts across
states preserving those regions.

Both paths take `Parent.Ready` for a positive number `m` of repeating
edges starting at path slot `i`, with another slot `j = i + m < 36`.

| Theorem | Reader PC | Additional inputs | Draw layer |
| --- | ---: | --- | --- |
| `owner` | 7464 | None | 0 |
| `nextLayer` | 11264 | x23 holds layer `l < 3` and x4 points to its row | `l + 1` |

`bridge` derives the draw entry at PC 8188 from `Parent.Drawn`. The
ordered children come from the final repeating parent in x20 and x21,
its shifted direction in x22 and the sibling recovered using the field
and modulus at slot `j`. `Entry.atHash` identifies the one-block request
at PC 8280 as `wireHWots` with counter zero, both children extended to
129 bits and the tree and leaf selected by the digest.

## Branches and costs

[`gate`](../src/VerifierDrawSegment.lean) evaluates the actual request
for any fixed answer function and any continuation fuel. It charges
one compression and the exact `LayerDraw.instructions` and
`LayerDraw.cycles` for the low 144 bits of that answer.

* At or above the cutoff, `Entry.reject` adds three instructions and
  three cycles. Execution halts with failure at PC 8416 and x10 equal to 1.
* Below the cutoff, [`Decoder`](../src/VerifierDrawPass.lean) supplies
  the code at PC 8420, the loaded bank and the register words required
  by [`SplitDecoder.fromDraw`](../src/SplitDecoderDraw.lean). The remainder
  is the decoded rank. Reducing the quotient in x29 modulo `newCT` gives
  the decoded carry. The tree and leaf remain in x27 and x26.

[`Entry.segment`](../src/VerifierDrawTail.lean) covers every possible
reply. From PC 8188 the gate takes at most 196 cycles including the
130-cycle HASH. Allowing for rejection gives 69 ordinary cycles and
one block. Both paths add these to the corresponding parent budget,
so each allows `m + 1` blocks. Continuing states satisfy `AtDecoder`.
The next path slot pointer is in x24 and at 4400. All 36 path records
survive. `Saved` preserves registers outside `clobber` and all memory
outside `[4096,4192)` and the word at 4400, relative to the first reader.

The segment uses an existential reply to bound costs. The exact
answer-function evaluation starts at PC 8188. Establishing the initial
reader conditions and running the decoder and later checks remain
separate tasks.
