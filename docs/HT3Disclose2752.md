# HT3 disclosure in the 2,752-byte signer

[HT3Disclose2752](../src/HT3Disclose2752.lean) connects the signer's
[retained-mark copy](../src/SignRevealTop.lean) to
[disclose3](../src/Uniform2752VisitHT3Open.lean). The namespace is
`Alias29.U2752.Signer.HT3Disclose`.

## What runs

Starting at `0x1d68` with `x2 = 0x18d0`, the signer reaches `0x1e00`
in **563 instructions, 566 ordinary cycles and zero HASH calls**.
[Run](../src/HT3DiscloseRun.lean) gives the actual `Steps`. Its `eval`
lemma works for any hash and remaining fuel. Its `sim` lemma gives
`SimRun` against `disclose3M`. The `trace` and `piece` lemmas expose the
same result as a `TFixed` with the ideal query list (empty) and a
zero-block `PaidSign.Piece`.

The signer preserves `x2` and memory outside `[0x70a80, 0x70c90)`,
including the leaf index at `0x1100`, all 22 digits and the retained
banks. Each of the 22 output records has three 64-bit words. The
[record lemmas](../src/HT3DiscloseRecords.lean) identify each
`PackValue.inputs` entry 112 through 133 with the corresponding 129-bit
disclosed mark. They prove the wire bounds for all four profiles.
The last field uses 120 low bits and radix 262, with the same capacity
as 121 low bits and radix 131.

## Inputs and remaining proof

Both `from_cache` and `from_marks` take successful `Top.cached` and
`open3` results. At entry, `Ready` requires the opened leaf index and
`UpperDecode.Output .three` for a rank below `newNX 3`.
[Decoded.of_output and Shape.cached](../src/HT3DiscloseDigits.lean)
give the chain widths, digit bounds and small marks. Every selected
step `width i - 1 - digit i` lies inside its chain.

* `from_cache` takes [Loaded](../src/HT3DiscloseBank.lean) for one leaf.
  At slot `k` it represents the low two words at `0x830000 + 16*k`
  and the high bit in the 32-bit word at `0xe40000 + 4*k`.
* `from_marks` uses the actual [retained trace](../src/LeafRetainedReveal.lean)
  and preservation of just the 22 selected slots. It also gives
  `Retained.Revealed`, linking each copy to a register state at an
  earlier store. The remaining `SelectedLabels` hypothesis says that
  `x13`, `x14` and `x15` at those stores hold the corresponding ideal
  chain values. Establishing this requires the earlier chain computation.

The surrounding signer must still establish the entry and preservation
facts. Sibling recovery, carry handling and subsequent packing are
outside this segment.
