# High bytes and the final signing exit

[SignPackHigh](../src/SignPackHigh.lean) and
[SignPackExit](../src/SignPackExit.lean) check the end of the
[packer](../generators/pack_image_2752.py) and the last caller in
[the signer](../generators/sign_image_2752.py) against the actual
`Signer.image`. The theorems are in `Alias29.U2752.Signer.PackTail`.

`enter` starts at `0x74a4` with x2 equal to `0x18d0`. The caller loads
the profile from `0x1900` into x10 and jumps to `0x621c` with return
address `0x74ac` in x1. The intervening digit loop still has to
establish the values in the low strip and high accumulator, preserve
the link and, on success, leave x5 pointing at the accumulator.

## Successful copy

`transfer` starts at `0x68b4`, after the final digit, with x5 equal
to `0x72000`. The three setup instructions and 203 iterations of the
five-instruction loop at `0x68c0` take 1,018 cycles. Each LBU and SB
copies one byte of the accumulator to the corresponding address in
2,629 through 2,831, inclusive. The proof preserves every byte outside
that interval. In particular, the low strip ends in the same doubleword
where the high strip begins. The shared
[`Scan.Bitmap.byte_store`](../src/SignHistoryBitmapUpdate.lean)
lemma now exposes the byte-level effect of SB for both uses.

With the caller link in x1, `packed` also covers the success status,
JALR, caller branch and successful HALT. It proves success in 1,024
cycles with zero compressions. The final 2,752-byte `readBuffer` at 80
is the original 2,549-byte strip followed by the first 203 bytes
of the accumulator. In the little-endian bit vector, the accumulator
occupies the high bits.

## Failure and status

Starting at the shared failure PC `0x68dc` with the same link,
`rejected` proves a failure exit in seven cycles with zero compressions.
From the return PC alone, `zero` and `nonzero` cover every status value.
Zero takes the jump to `0x136c` and exits in five cycles. Every nonzero
status falls through and exits successfully in four. All exit counts
include the terminal ECALL and assume enough instruction fuel.
`terminal` gives a closed fixed-hash segment with zero compressions
for both routes, including a prefix cut short by the fuel limit.
