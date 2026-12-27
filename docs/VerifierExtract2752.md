# Low-strip reads and the first verifier record

[VerifierExtract2752](../src/VerifierExtract2752.lean) continues
[the first division](VerifierDivide2752.md) on the existing 2,752-byte
image. The results are in `Alias29.U2752.Verifier.Extract`.

## From the loader

`fromInput` assumes that the initial digest passes the quotient test.
[Locate.rejected](VerifierPosition2752.md) covers the other branch.
No condition on the signature format is needed.

Starting at PC 6004, the verifier reads at bit 92, including a shift of
28 bits within the second word. It executes 18 instructions for the
read, 17 for [combine](VerifierCombine2752.md) and one for the taken
loop branch. Each costs one cycle with no HASH. The machine is back
at PC 5936 with the next descriptor, x13 at `0x2020` and the original
output limit. For signature integer `z`, the first three little-endian
words at `0x2000` represent

```
((z / 2^92) % 2^121) + 2^121 * ((z / 256^2549) % 135)
```

Division rounds down. The fourth word is zero. For `Wire.pack sig`,
`Guard.packed` gives `sig.guard.val` in that record for any profile.
The remaining dividend `q = z / 256^2549 / 135` is available with the
trimmed active span from the first division, and x26 is zero exactly
when `q = 0`. The typed inputs, image data and decoder tables survive.

The totals from the loader include one compression and allow arbitrary
continuation fuel. Let `k` be [the position count](VerifierPosition2752.md),
respectively 42, 47, 51 and 52 for profiles 0 through 3.

| First quotient | Instructions | Cycles |
| --- | ---: | ---: |
| `q < 2^1600` | 1,883 + k | 2,477 + k |
| `q ≥ 2^1600` | 1,881 + k | 2,475 + k |

## Reuse at either loop

[VerifierExtractSteps](../src/VerifierExtractSteps.lean) times the
intermediate states of [ExtractRun](../src/ExtractRun.lean). The first
ten instructions load three descriptor words and two signature words,
then branch. A position divisible by 64 ends the read there. Otherwise
eight more instructions load the third signature word and splice the
two result words.

[VerifierExtractWindow](../src/VerifierExtractWindow.lean) proves the
loads are in bounds for any start up to bit 20,392 and that the result
is the signature's 128-bit window starting at that bit. A window may
extend into the high strip. Only the selected width contributes to
the field. [VerifierExtractRun](../src/VerifierExtractRun.lean)
gives `Combine.Digits` from the input buffer, descriptor position and
width, and preceding remainder in x17. The read preserves all memory.

[VerifierExtractStore](../src/VerifierExtractStore.lean) runs the read,
combine and BLTU for one fixed or path field. The caller supplies
readable descriptor addresses, live field data, the width and strip
bounds, and the output pointers. The result advances both pointers,
stores the decoded field and descriptor modulus, and preserves all
words outside the 32-byte record. `Stored.active` carries the quotient
and both limb pointers across this entire step.

| Fields | Read PC | Combine PC | Repeat PC | Exit PC | Sum of tail cycles |
| --- | ---: | ---: | ---: | ---: | ---: |
| 143 fixed | 6004 | 6076 | 5936 | 6192 | 5,058 |
| 36 path, each profile | 6292 | 6364 | 6224 | 6480 | 1,256 |

`costs` gives static sums over the descriptors, including each BLTU
and excluding division. Proving the full sequence from the second
descriptor through the last path record and checking the final
residual quotient remain separate obligations.
