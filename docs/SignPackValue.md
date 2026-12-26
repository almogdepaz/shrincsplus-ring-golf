# What a successful signer pack call writes

The theorem `Alias29.U2752.Signer.PackValue.success` in
[SignPackValue](../src/SignPackValue.lean) starts at
`0x74a4` on the official signer image with x2 equal to `0x18d0`.
If that execution succeeds with at least 80,441 instructions of fuel,
the entire 2,752-byte buffer at address 80 satisfies `Encoded`.
The statement uses the entry memory for every input field. It requires
no digit, loop, or accumulator hypotheses. [SignPackRun](SignPackRun.md)
separately covers the cost, rejection, and truncated executions.

## Reading the result

The profile word at `0x1900` is one of 0 through 3. The input for
field `i` is the little-endian concatenation of the three words at
`0x70000 + 24*i`, `0x70008 + 24*i`, and `0x70010 + 24*i`.

[SignPackValue](../src/SignPackValue.lean) defines `encode`, which
starts with zero low bits and high value zero. It processes fields in
descending order, first the 36 path fields with the selected profile,
then the [144 common fields](SignPackCommon.md). For width `w`, radix
`r`, absolute bit offset `p`, and input `x`, each step

* ORs the low `w` bits of `x` into the positions from `p` through
  `p + w - 1`. Width zero leaves the low strip unchanged.
* Replaces the high value `H` by `H * r + floor(x / 2^w)`.

The first 2,549 output bytes contain the 20,392 bits beginning at
absolute offset 640. The last 203 bytes contain the exact final
high value in little-endian order. Each accepted high digit is
smaller than its radix. This keeps the running value below the
product of the radices processed so far. The kernel checks that
each profile's full product is at most `2^1624`, so copying 203 bytes
from the 208-byte accumulator loses no significant bits.

## Machine proof

The theorem `computed` instantiates
the two caller schedules with the per-digit proof. After clearing the
destination buffers, the invariant tracks each bit in the low strip,
the numeric accumulator, its bound, and preservation of all words
outside the output and scratch regions. In particular, the 180
source triples remain unchanged. The final step uses the checked
byte-copy proof to transfer those facts to `readBuffer`.

The theorem is conditional on success. Showing that a particular
upstream signer state supplies admissible fields and always reaches
this call is a separate obligation. The recurrence is specified in
Lean. The Python `reference_pack` function is not imported into the
logic.
