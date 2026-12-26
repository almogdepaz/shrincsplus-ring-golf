# When the 2,752-byte signer packer succeeds

[SignPackValid](../src/SignPackValid.lean) proves a sufficient
condition for successful packing on the official signer image.
The entry point `0x74a4` loads the profile and calls the packer.
`Alias29.U2752.Signer.PackValid.run` assumes x2 is `0x18d0`, the
word at `0x1900` contains a profile `k` from 0 to 3, and each of the
180 input triples fits its entry in [the wire layout](../src/Wire2752Sig.lean).

[SignPackValidBounds](../src/SignPackValidBounds.lean) defines the
arithmetic condition `Valid`. An unsigned 192-bit input `x` at
`0x70000 + 24*i` must satisfy `x < 2^w * r` where `(w, r)` is
entry `i` of `Wire.layout k`. The 92-bit salt has radix one.
The ring guard has width 121 and radix 135. The adjusted path
radix at modulus 131 is 65,537. The kernel checks all common
and profile-dependent arguments against the layout, which
`Wire.layout_eq` connects to the verifier descriptors.

## Execution

* `prefixRun` checks the selected path schedule, carrying the
  remaining digit bounds through the actual radix loads and jumps.
* `body` continues through the 144 common digits. The shared lemma
  `PackCommon.advance` handles a successful return and the marks
  countdown in both the unrestricted and valid-input proofs.
* Each accepted digit preserves the original field memory and the
  bit-level accumulator invariant. Its current high value stays
  strictly below the product of radices used so far. That product
  increases up to the checked full-layout capacity, so every update
  fits the 26 limbs and the final value fits the 203-byte copy.
* `run` includes the final byte copy, status check and successful
  HALT. For every hash function and at least 80,441 instructions
  of fuel it returns a fixed state, uses at most 80,441 cycles
  and makes zero HASH calls. The entire returned buffer satisfies
  [the exact field encoding](SignPackValue.md).

This is a local result from the signer call site. Establishing
that an earlier signing path reaches it and supplies admissible
triples is a separate task.
