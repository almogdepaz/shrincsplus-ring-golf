# Signer output and the typed 2,752-byte codec

In `Alias29.U2752.Signer.PackValue`, the theorem `Encoded.wire` in
[SignPackWire](../src/SignPackWire.lean) connects the
[signer result](SignPackValue.md) to [Wire.pack](../src/Wire2752Sig.lean).
For a signature `sig : Wire.Sig2752 k` it assumes the following entry
conditions.

* The word at `0x1900` is the profile number `k.val`.
* `inputs s.mem = Wire.fields sig`. The list reads 180 unsigned
  little-endian triples, 24 bytes each, starting at `0x70000`.

Given `Encoded s t`, the theorem concludes
`readBuffer t 80 2752 = Wire.pack sig`. The corollary `success_wire`
uses a successful execution from `0x74a4` with x2 equal to `0x18d0`
and at least 80,441 instructions of fuel.

[SignPackFields](../src/SignPackFields.lean) also proves `fields_valid`
from the second condition alone. Every triple lies below the product
of its low radix and its high radix.

## Comparing the two representations

`encode_eq` compares the machine's descending field order to the
reference codec's ascending list. At each iteration the high value
equals the reference value of the already processed suffix. The low
bits before the cursor remain clear. Starting at the cursor, the
low strip agrees bit for bit with the suffix's low natural number.
Thus OR inserts the next field exactly, including at a width of zero.

The comparison checks the path radices for each of the four profiles
and all 144 common sites. At field zero the cursor is at bit 640,
the beginning of the signature. The 2,549 low bytes and the 203 high
bytes therefore combine to the natural number specified by
`Wire.pack_toNat`. Equality of the resulting bit vectors yields the
full buffer equality.

These results use the supplied field list and profile. The earlier
signing stages must still establish those entry conditions.
