# From owner success to the 2,752-byte signature

[SignOwnerCodec](../src/SignOwnerCodec.lean) proves
`Alias29.U2752.Signer.Scan.OwnerCodec.run` for the actual signer.
The initial state is the return from a successful owner call.
The result is a successful HALT with zero additional HASH operations.
Every output byte in the buffer at address 80 agrees with
`Wire.pack sig`, and `Wire.unpack` at the same profile returns
`some sig`.

| Owner height | Return PC | Earlier path fields for success | Success cycles at most | Cursor mismatch cycles at most |
|---|---|---:|---:|---:|
| 4 | `0x7190` | 32 | 83,593 | 2,717 |
| 5 | `0x7248` | 31 | 84,269 | 3,393 |
| 6 | `0x7300` | 30 | 84,945 | 4,069 |

The [owner path](SignerOwnerPath.md) costs at most `676*h + 6`
cycles, then the [opening](SignOpening.md) costs 444 cycles including
the call. `PackCodec.entry` starts after that call at `0x621c` and
uses the executable [packer](SignPackCodec.md) through its return
and HALT in at most 80,439 more cycles. The theorem quantifies over
all hash functions and all fuel at or above the success bound.

## Entry data

`Returned` states the PC, status one in x10, x2, row word, path
cursor, the bound of 32 earlier path fields, both pointers, the
owner trail and the division table. The success theorem assumes
the path ends at field 144, the profile word at `0x1900` equals
the given profile, and the opening's record bounds, selector bits
and digit bounds hold in entry memory with the selected tip in x17.
[SignOwnerOpening](../src/SignOwnerOpening.lean) proves these reads
survive the path writes and identifies all the packer arguments.

The typed input condition equates `Wire.fields sig` with
`OwnerCodec.fields` computed in [SignOwnerFields](../src/SignOwnerFields.lean)
entirely from the owner return. It includes all 180 little-endian
triples starting at `0x70000`, with the following changes.

* Fields 144 through `143 + h` receive the two quotient words of
  the owner siblings in reverse traversal order. Their third words
  retain the entry values.
* Fields 2 and 3 receive the opposite half and quarter records.
* Fields 48 through 68 receive the 21 marks selected by the digits.
* Field 138 receives the selected quarter's zero-extended nonce in
  its low word. Its other words retain the entry values.

The caller still needs to identify those values with a typed
signature and supply the owner and opening data.

## Rejection and cost

When the cursor misses field 144, `mismatch` reaches the rejecting
HALT seven cycles after the owner path finishes. It requires only
`Returned` and the mismatch. The memory retains all path writes,
including any below field 144. `terminal` bounds cycles and HASH
operations for every fuel value, even with arbitrary profile and
field contents. It requires opening readiness only when the
cursor check passes.

## Profile selection

[SignOwnerProfile](../src/SignOwnerProfile.lean) specializes the
results to the [cursor schedule](SignerPathWire.md). `profile`
uses the 32, 31, 31 or 30 earlier path fields of profiles 0 through
3 and their corresponding owner heights. With that same starting
cursor and a different height, `wrongHeight` proves rejection.
