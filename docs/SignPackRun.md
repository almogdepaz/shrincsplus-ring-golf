# The complete packer call in the 2,752-byte signer

[SignPackRun](../src/SignPackRun.lean) checks the call made at
`0x74a4` in [the signer](../generators/sign_image_2752.py) through
both terminal paths. Its namespace is `Alias29.U2752.Signer.PackRun`.
The entry conditions are the program counter and x2 equal to
`0x18d0`. The profile word loaded from `0x1900`, all 180 unsigned
triples, and the other registers and memory are arbitrary.

| Component | Maximum cycles | Proof |
|---|---:|---|
| Load profile and call | 2 | `PackTail.enter` |
| Clear, dispatch, 36 profile-dependent calls | 16,771 | `PackPrefix.run` |
| 144 common calls and marks loop | 62,644 | `PackCommon.run` |
| Copy, return, check status, and HALT | 1,024 | `PackTail.packed` |
| Total | 80,441 | `PackRun.run` |

Both schedules use the concrete [digit and Horner call](../src/SignPackCall.lean).
There is no outstanding digit contract in `body`, `call`, `run`, or
`terminal`. Earlier failures reach `0x68dc` and use the seven-cycle
rejection tail. An out-of-range profile exits in exactly eleven
cycles from the caller and leaves memory unchanged, as shown by
`invalid`.

With at least 80,441 instructions of fuel, `run` gives a single exit,
final machine state, and cycle count for every hash function and all
surplus fuel. There are zero HASH instructions. The proof `terminal`
also supplies a `FixedSegment` covering partial executions.

On success, `Output` ties the signature to the machine state reached at
the copy setup. It reads the 2,549 low bytes from the signature region
and the 203 high bytes from the accumulator. Every byte outside the
high destination block survives the copy and return. These conclusions
do not by themselves prove equality to the mathematical wire encoder
or success for a prescribed set of input fields.
