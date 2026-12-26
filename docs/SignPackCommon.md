# The common digit calls in the 2,752-byte signer

The four paths through [the packing generator](../generators/pack_image_2752.py)
meet at `0x67fc`. [SignPackCommonCode](../src/SignPackCommonCode.lean)
checks the 46 words from that address through the JAL at `0x68b0`
against `Signer.image`. [SignPackCommon](../src/SignPackCommon.lean)
composes the calls with the intervening digit bodies. Both use
`Alias29.U2752.Signer.PackCommon`.

At entry to `run`, x3 points to field 143 at `0x70d68`, x4 contains
the bit cursor 17,288, x5 and x8 bound the high accumulator at
`0x72000` and `0x720d0`, and the memory invariant holds for 144
remaining fields. The theorem accepts arbitrary x1 and x2.

| Fields in call order | Width in bits | Radix |
|---|---|---|
| 143, 142, 141, 140 | 101, 100, 100, 101 | 1,242, 1,233, 1,237, 1,263 |
| 139 | 62 | 190,214,365 |
| 138, 137, 136, 135, 134 | 0 | 5, 5, 8, 3, 8 |
| 133 | 120 | 262 |
| 132 through 2 | 121 | 131 |
| 1 | 121 | 135 |
| 0 | 92 | 1 |

Each call reaches `0x68e4` with x6 and x7 holding the width and radix
and x31 holding an even return address. The first call for field 132
also sets x9 to 131. Each return to `0x6894` decrements x9 and branches
back to `0x6890` while the counter is nonzero. The final iteration
continues at `0x689c` for field 1. The proof checks the register
values including the reused width and radix at every iteration.

## Remaining digit contract

`Digit I` is a hypothesis on one digit body from its actual arguments
and memory invariant. The body takes at most 432 cycles of ordinary
instructions, preserves x1 and either reaches `0x68dc` or returns to
x31. A return advances x3 down by 24 bytes, subtracts the width from
x4, preserves x2 and x5 through x9, and establishes the memory invariant
for the remaining fields. A caller can use the invariant to specify
the accumulator and low strip at each step. This theorem leaves the
individual digit calculation to that contract.

For instruction and cycle bounds, `digitOfMachine` specializes this
contract to the always-true memory invariant. It discharges the input
bounds, alignment, accumulator endpoints, and even-link hypotheses of
`MachineDigit` for every call. The external proof of `MachineDigit`
is still required, and this specialization makes no claim about the
bytes written by the digit routine.

On success the caller reaches the copy setup at `0x68b4` with x3
equal to `0x6ffe8`, x4 equal to 640, the original x1, x2, x5 and x8,
and the final memory invariant. Failure reaches `0x68dc` with the
original x1. The complete schedule adds 436 caller cycles to at most
144 times 432 digit cycles, for a bound of 62,644 cycles with no
HASH instructions. An early failure also fits this bound.
