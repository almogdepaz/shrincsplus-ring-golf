# Complete signer digit call

[SignPackCall](../src/SignPackCall.lean) joins
[the low-strip stores](SignPackDigit.md) to
[the high accumulator](PackHorner2752.md) for a call at
`0x68e4` in the 2,752-byte signer. Both proofs use `Signer.image`.
The namespace is `Alias29.U2752.Signer.PackDigit`.

`success` uses the entry field and the 26-word accumulator. Given
width `w`, the field divided by `2^w` must be below x7. The old
accumulator times x7 plus this digit must fit in 1,664 bits. The
result returns to x31, with that exact accumulator value and the
OR updates to the low strip. `Return.bit` identifies the new bit at each
position in the designated interval as the OR of the original bit and
the corresponding field bit. All other positions in the signature stay
unchanged. `Return.digit` certifies that the high digit was below x7.
`Return.frame` gives unchanged memory
outside the signature and the accumulator. The cycle count is the
split and insertion price plus 394. The instruction count adds 238.

`checkedCall` admits arbitrary field values, radix and accumulator
contents. It reaches either `fail` at `0x68dc` or the return address in at most
432 cycles. In either case x1 survives. On return x3 decreases by 24
and x4 by the width. Registers x2, x5 through x10 and x31 survive.
The success case includes the same memory and arithmetic result as
`success`. The register projection `call` supplies a schedule that only
needs the control and cost facts. Failure can occur before any stores,
after updating the low strip, or after writing the reduced accumulator.

All three results assume an eight-byte-aligned field pointer in
`[0x70000, 0x710c8]`, width below 128 other than 64, the prescribed
accumulator bounds in x5 and x8, and even x31. The caller supplies
room for the low bits. For `call` the incoming cursor ranges from
`640+w` through 21032. The proof begins at the callee and stops
before the next caller instruction or either failure-handler
instruction. Building a sequence of such calls for the 180 fields
requires the surrounding schedule.
