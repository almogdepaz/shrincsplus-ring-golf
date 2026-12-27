# Columns in the verifier's 46 forward records

[Forward.to_positions](../src/VerifierForwardPositions2752.lean) interprets
the [forward pass](VerifierForward2752.md) from PC 6496 to guard entry at
PC 6928 in the 2,752-byte verifier. The result gives all 46 records in
memory, the `Guard` postcondition, and the original bound of 918–1,010
ordinary cycles with zero HASH blocks. The namespace is
`Alias29.U2752.Verifier.Forward`.

## One route bit per row

[Guard.read](../src/VerifierForwardRead.lean) only needs the initial
owner word at 4368 to be below 2,049. The route word at 4360 is consumed
least significant bit first. Write `x` for the current column and
`b = route / 2^i % 2` for the bit at row `i`. The word at `5184 + 8*i`
contains the following values.

| Bytes | Value |
| --- | --- |
| 0–1 | Active child `(2*x + b) % 2049`, the column for the next iteration |
| 2–3 | Sibling `(2*x + (1-b)) % 2049` |
| 4 | Direction `b` |
| 5 | Cap byte at `0xfe8116 + i` |
| 6 | Digit byte at `5120 + i` |
| 7 | Original byte 7 of the same word |

The sibling toggles the low bit **before** reduction. Both unreduced
children are below 4,098, so one conditional subtraction per child is
sufficient. [The recurrence](../src/VerifierForwardColumns.lean) proves
the stored columns are distinct and below 2,049. With an owner below
`2^d`, both are below `min (2^(d+i+1)) 2049`.

## Digest and image data

[Inputs.of_unpack](../src/VerifierForwardInputs.lean) uses the
[ring digit stores](../src/VerifierRing2752.lean) for an accepted digest.
The caller supplies preservation of the two route words and doublewords
in `[5120,5168)` up to PC 6496, together with the cap table there.
[Caps.initial and Caps.keep](../src/VerifierForwardCaps.lean) establish
the table from the image and transfer it using the aligned words in
`[0xfe8110,0xfe8148)`.

`Guard.position` identifies the owner with the first route component
reduced modulo `2^d`, where the two digest coordinates select depth
4, 5 or 6. The second component supplies all 46 direction bits. Each
stored digit is the corresponding alphabet digit and is at most the
stored cap. Rows 0–44 use [Calls.cap](../src/Uniform2754CallsTrace.lean).
Row 45 stores 13. The separate guard digit at 5166 is at most 22 and
the three final digits at 5164–5166 sum to 22.

## Serials

* On rows 0 and 1 either halfword fits in eight bits. `Position.wire`
  relates the selected site to [Ring.serial](../src/Uniform2754CallsAddress.lean)
  for any legal degree, nonce, position and labels.
* At row 45, `Guard.serials` identifies x29, x24 and x28 with degrees
  0, 34 and `13 + guard digit` at the active site. `Inputs.first_serial`
  identifies the serial after the first decrement with degree
  `12 + guard digit`. These use the address
  `row * 2^26 + site * 2^14 + (degree+1) * 2^8`.

Execution through unpack and processing the guard reply are separate
from this interpretation of the saved words.
