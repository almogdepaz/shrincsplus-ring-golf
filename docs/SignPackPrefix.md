# Signer packing through the path fields

[SignPackPrefix](../src/SignPackPrefix.lean) covers the signing image
from `0x621c` to `common` at `0x67fc` or `fail` at `0x68dc`. The
corresponding source is [pack_image_2752.py](../generators/pack_image_2752.py).
The Lean namespace is `Alias29.U2752.Signer.PackPrefix`.

* [SignPackInit](../src/SignPackInit.lean) proves that profiles outside
  0 through 3 branch to `fail` in two steps. For a valid profile it
  [clears](../src/SignPackClear.lean) all 344 aligned signature words
  at byte 80 and the 26 scratch words at `0x72000`. This takes 1,124
  ordinary instructions including the profile guard and pointer setup.
* [SignPackDispatch](../src/SignPackDispatch.lean) sets x6 to 104 and
  selects the schedule according to x10. The schedule visits fields
  179 through 144, high index first.
* [SignPackProfile](../src/SignPackProfile.lean) checks the instructions
  of all four schedules directly against the image. Each call reaches
  `digit` at `0x68e4` with x7 set to the corresponding verifier high
  radix. The theorem `pathRow` connects each schedule to the verifier
  descriptors, including the low strip offset and width.

| Profile | First schedule PC | Dispatch cycles | Schedule instructions outside digit |
|---|---|---|---|
| 0 | `0x6278` | 3 | 87 |
| 1 | `0x63dc` | 5 | 87 |
| 2 | `0x6540` | 7 | 88 |
| 3 | `0x66a0` | 7 | 87 |

[SignPackSchedule](../src/SignPackSchedule.lean) proves that a checked
schedule runs under `Digit update`. This hypothesis covers the split,
insertion and Horner subroutine, including the return through x31 or
early exit to `fail`, the cursor and register facts, and at most
432 cycles per digit. The parameter `update` describes the memory
effect for one successful digit by field index and radix.
`Effects.invariant` transfers an indexed memory invariant over the
completed schedule. For a register and cycle result alone,
`of_call` specializes the general digit routine contract, using
`Ready.arguments` and `Ready.advance` to discharge the address and
cursor conditions. This use of the contract leaves the memory effect
unconstrained.

With the digit hypothesis, `run` bounds the prefix by 16,771 ordinary
cycles and preserves x1. On reaching `common`, it also preserves
x2 and x10 and supplies x3 = `0x70d68`, x4 = 17288, x5 = `0x72000`,
x6 = 104 and x8 = `0x720d0`. The digit hypothesis, the common suffix
and readback of the packed signature are separate obligations.
