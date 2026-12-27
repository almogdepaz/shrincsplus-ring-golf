# The verifier's 36 path records

[PathLoop.run](../src/VerifierPathLoop2752.lean) follows the 2,752-byte
verifier from PC 6192 through dispatch and all 36 path descriptors to the
test at PC 6480. The results are in `Alias29.U2752.Verifier.PathLoop`.

## At the end of the fixed loop

`Entry s k sig m` requires x12 at fixed slot 143, the selected profile
`k : Fin 4` at address 4392, [descriptor tables](../src/VerifierDescriptors2752.lean)
in memory and the signature bytes `sig` at address 80. The active high
span has `m+1` limbs, between 1 and 51. Its value must equal

```
sig.toNat / 256^2549 / Wire.highStart (Wire.layout k) 144
```

These are conditions on the caller at PC 6192. The result works for
arbitrary input bytes and does not require successful decoding.

## At each descriptor

[Cursor.step](../src/VerifierPathLoopStep.lean) divides the high span by
the selected radix, reads 104 low bits at offset `16648 + 104*i` and
stores a 32-byte record at `0x5000 + 32*i`. The descriptor and output
pointers each advance by 32. The branch returns to PC 6224 until slot 35.

[Cursor.iterate](../src/VerifierPathLoopRecords.lean) proves the result
for any prefix of up to 36 slots starting at PC 6224. After `i` slots the
dividend uses the stride for field `144+i`. Every earlier record still
contains its decoded value and modulus. Memory outside the completed
output records and the high span at `[0x6000, 0x60cc)` is preserved,
including the signature, descriptor tables and fixed records.

## At the final test

`Prefix.range` proves that x26 is zero exactly when `Wire.unpack k sig`
succeeds. [The final quotient](../src/VerifierPathLoopDigits.lean) is
`sig.toNat / (256^2549 * highProduct k)`.

* `Entry.advance` reaches the first ring instruction at PC 6496 with
  x13 and x14 both at `0x5480`. For a parse yielding `parsed`,
  `Complete.fields` identifies the first three words of each record
  with field `144+i` of `Wire.fields parsed` and its fourth word with
  `Wire.pathMod k i`.
* `Entry.denied` preserves the loop results through the rejecting branch.
  `Entry.reject` gives a failing execution with x10 equal to 1, including
  the ECALL at PC 6492, for any fuel at least the exact instruction count.

Passing this test establishes wire canonicality. The ring and later
verification stages still determine acceptance.

## Charges

`steps` and `cost` sum the exact instruction and ordinary cycle counts
using the [live limb count and trim](VerifierPathDivide2752.md) at each
division. The five aligned extractions cost 28 cycles each through the
stores and branch. The other 31 cost 36 each, for a total of 1,256 cycles
outside the divisions in the loop.

| Part | Ordinary cycles |
| --- | ---: |
| Dispatch | 11 |
| 36 divisions with at most 51 limbs each | ≤ 27,828 |
| Extraction, reconstruction, stores and loop branches | 1,256 |
| Final branch to the ring or through rejecting HALT | 1 or 4 |

`Entry.segment` covers both exits from PC 6192 with at most 29,099
ordinary cycles and zero HASH blocks. `cost_le` also bounds any prefix
in terms of the incoming limb count.
