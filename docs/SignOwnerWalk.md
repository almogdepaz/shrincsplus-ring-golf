# From the five sibling strips to signer output

[SignOwnerWalk](../src/SignOwnerWalk.lean) proves
`Alias29.U2752.Signer.Scan.OwnerCodec.walk` starting at the return of
the successful owner call. It computes the last 36 typed fields
from actual siblings in the HT3, HT2, HT1, HT0 and owner walks.
For each field it supplies the source pair and identifies the value
with `Wire.pathField` for that profile and slot.

The proof uses the [path slot correspondence](SignerPathWire.md).
The owner path is executed inside the proof. `Earlier` supplies the
other four walk outputs, their tables, and preservation of the
completed words between walks. With the sibling values below
`131 * 2^120` and the third words zero at owner return, the 36
path triples encode the quotients. The owner traversal preserves
even the unused words inside its own output region.

[SignOwnerHead](../src/SignOwnerHead.lean) describes the remaining
144 fields. `Head.agrees` compares those typed values with the
owner return memory after accounting for the opening's two
siblings, nonce and 21 mark selections. `Head.join` combines
the fixed fields and the derived path into one typed signature.

The [owner return and opening conditions](SignOwnerCodec.md)
and profile word at `0x1900` still come from the caller, along with
the earlier walk facts, padding, sibling bounds and `Head.agrees`.
The successful HALT uses at most `676*h + 80889` cycles and no
additional HASH operations. The 2,752 output bytes equal the
packing of the combined signature, and unpacking at the selected
profile recovers it.
