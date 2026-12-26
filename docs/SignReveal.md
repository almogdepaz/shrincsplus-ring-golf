# Retained marks in the 2,752-byte signer

[SignReveal](../src/SignReveal.lean),
[SignRevealTopCode](../src/SignRevealTopCode.lean) and
[SignRevealTop](../src/SignRevealTop.lean) check the three calls to
`reveal` in [the attached code](../generators/sign_image_2752.py)
against `Signer.image`. In the namespace
`Alias29.U2752.Signer.Scan.Reveal`, `Lower.run` handles layers 1 and 2
and `Top.run` handles layer 3. Each run includes setup, all chain
iterations and the final untaken branch. The end PC is the next
instruction to execute.

| Layer | Start PC | End PC | Instructions | Cycles | Output range, end excluded |
|---|---|---|---:|---:|---|
| 3 | `0x1d68` | `0x1e00` | 563 | 566 | `0x70a80` to `0x70c90` |
| 2 | `0x1f0c` | `0x1f64` | 342 | 405 | `0x70888` to `0x70a80` |
| 1 | `0x2054` | `0x20ac` | 358 | 424 | `0x70678` to `0x70888` |

Each proof assumes the start PC and bounded digits in consecutive
doublewords from `0x42000`. Each digit is strictly below its chain's
width. Layer 1 has 22 chains of width 43, layer 2 has 21 of width 54,
and layer 3 has one of width 42 followed by 21 of width 43. Layer 3
also needs x2 equal to `0x18d0` and a leaf below 412 at `0x1100`.

For each digit the proof reads mark `width - 1 - digit` within that
chain. Layers 1 and 2 read three doublewords from 24-byte records at
`0x810000` and `0x820000`. Layer 3 selects a group of 945 marks by
leaf. Its two low doublewords come from the bank at `0x830000` and
the zero-extended 32-bit word comes from `0xe40000`. `Written` relates
the resulting three output words to the actual entry memory.

The runs preserve x2 and all memory outside the output range.
`Frame.saved` specializes this to `RetryWord`, the history bitmaps,
the saved counter and paid count, both failure pointers and their mask.
The calling path still needs to reach each setup with the digit and leaf
bounds. [HT3 retention](LeafRetained.md) supplies the actual earlier
mark values given preservation across the intervening path.
