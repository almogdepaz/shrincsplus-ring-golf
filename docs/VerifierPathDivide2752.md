# Path division and the verifier's final unpack check

[VerifierPathDivide2752](../src/VerifierPathDivide2752.lean) follows the
2,752-byte verifier from its last path division to either a rejecting
HALT or the start of the ring. The results are in
`Alias29.U2752.Verifier.PathDivide`.

## One division at either site

[FirstDivide.runAt](../src/VerifierDivideSpan.lean) uses the 17 words of
`divide` wherever they occur in this image. The [first division](VerifierDivide2752.md)
at PC 5936 and [PathDivide.run](../src/VerifierPathDivide.lean) at PC 6224
share the same [timed loop](../src/VerifierDivideLoop.lean) and
[trim](../src/VerifierDivideTrim.lean). Each finishes 68 bytes after entry.

The caller provides an active span of `L` limbs with value `x`, where
`1 ≤ L ≤ 51`, and a readable divisor `d` at x12 with `1 ≤ d ≤ 2^28`.
The result gives the remainder in x17 and the quotient in the updated
span. The flag x26 is zero exactly when the quotient is zero. The
division preserves registers outside x11, x15–x18 and x26, all memory
words outside the scratch area, and the neighboring 32 bits at `0x60cc`.

The division takes `4 + 9*L + T` instructions and `4 + 15*L + T` cycles.
The trim cost `T` is 2 for a nonzero top quotient limb, 3 for a zero
single limb, and 4 when the code drops one zero limb. It always leaves
at least one limb.

## Last path field

`Entry` requires PC 6224, the active span, the descriptor pointer and
its four words, the final output pointer at `0x5460` and the limit at
`0x5480`. All four profiles end in the same descriptor. Its radix is
33,536, its low offset is 20,288 bits, its width is 104 and its sibling
modulus is 256.

[Entry.last](../src/VerifierPathDivideLast.lean) executes the division,
then reads two aligned signature words at 2616 and 2624. The branch
skips all eight splice instructions. [Combine.path_run](VerifierCombine2752.md)
stores the low 104 bits combined with the remainder and writes 256 to
the fourth word. The loop exits with the zero test still live. Earlier
records and all words outside the final record and division scratch area
are preserved.

| From PC | To | Additional instructions and cycles | HASH blocks |
| --- | --- | ---: | ---: |
| 6292 | 6364 after aligned extraction | 10 | 0 |
| 6364 | 6480 after the stores and loop branch | 18 | 0 |
| 6480 with x26 zero | 6496 at the ring | 1 | 0 |
| 6480 with x26 nonzero | Rejecting HALT at 6492 | 4 | 0 |

`Entry.advance` reaches the ring when `x < 33536`. Otherwise
`Entry.reject` gives failure with x10 equal to one, including the
last ECALL. The total after the division is 29 or 32 cycles respectively.
`Entry.segment` covers both outcomes from PC 6224 on this last visit
with an allowance of 805 ordinary cycles and zero HASH blocks.

## Relation to the wire decoder

For profile `k` and arbitrary signature bytes `b`, the required incoming
dividend is

```
(b.toNat / 256^2549) / Wire.highStart (Wire.layout k) 179
```

[Stored.residual](../src/VerifierPathDivideWire.lean) proves that x26
is nonzero exactly when `Wire.unpack k b = none` for this dividend.
`Entry.invalid` gives the corresponding machine failure. For the same
dividend and the packed signature in the input buffer, `Entry.packed`
identifies record 35 with field 179 of the [wire codec](../src/Wire2752Read.lean).

The caller still needs to reach this visit with the selected descriptor,
pointers and dividend after the preceding fields. Execution of the ring
and later stages is separate. Passing this check establishes that the
encoding is in range. Signature acceptance still depends on those stages.
