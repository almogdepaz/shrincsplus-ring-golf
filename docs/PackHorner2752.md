# Signing image mixed-radix update

[`PackHornerRun2752`](../src/PackHornerRun2752.lean) proves execution of
the `horner` and `limb` labels in
[`generators/pack_image_2752.py`](../generators/pack_image_2752.py).
The namespace is `Alias29.U2752.Signer.PackHorner`. The theorem `code_at`
checks the 13 instruction words at `0x6998` in the committed 2,752-byte
signer image.

Write `H` for the little-endian value of the 26 doublewords starting at
`0x72000`, `r` for unsigned x7 and `d` for unsigned x14. The target value
is `H*r + d`. All paths start at `0x6998`. For the two paths which use
the accumulator, x5 must equal `0x72000` and x8 must equal `0x720d0`.

| Theorem | Input condition | Destination | Steps | Cycles |
|---|---|---|---:|---:|
| `invalid` | `d ≥ r` | `0x68dc` | 1 | 1 |
| `overflow` | `d < r`, target at least `2^1664` | `0x68dc` | 237 | 393 |
| `run` | `d < r`, target below `2^1664`, even x31 | x31 | 238 | 394 |

An invalid digit only changes the PC. A valid digit updates the accumulator
in place, leaving the remainder modulo `2^1664` in memory and the quotient
in x14. On success x14 is therefore zero. Memory outside the accumulator
is unchanged. The only registers that can change are x14 and x16–x21.

[`PackLimb2752`](../src/PackLimb2752.lean) includes the low-word carry in
the high word of the unsigned product. The loop body, through its branch,
takes nine instructions and 15 cycles because MUL and MULHU each cost four
cycles. [`PackHorner2752`](../src/PackHorner2752.lean) composes the steps
over any positive aligned in-bounds limb span. `Written.value` gives the
exact integer equation including the outgoing carry.

The `buffer` theorem relates `high` to `readBuffer` of all 208 bytes.
The tail accesses a shorter span. The `copied` theorem identifies
`readBuffer s 0x72000 203` with the low 1,624 bits of `high s`.
A caller proving lossless packing must establish the stronger 203-byte
bound on the final value. Digit extraction, radix scheduling and copying
the output are separate proof obligations.
