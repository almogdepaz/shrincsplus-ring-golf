# Owner offers to HT0

[SignOwnerOfferCode](../src/SignOwnerOfferCode.lean) checks the 58
instructions of `_offer` against each copy in the 2,752-byte signing
image. The proofs are in
`Alias29.U2752.Signer.Scan.Stores.OwnerOffer`.

| Height | Offer entry | Callback continuation | Tree return | Seek | Second-pass continuation |
| --- | --- | --- | --- | --- | --- |
| 4 | 0x7b40 | 0x7b98 | 0x7190 | 0x7798 | 0x7a54 |
| 5 | 0x8324 | 0x837c | 0x7248 | 0x7f7c | 0x8238 |
| 6 | 0x8b88 | 0x8be0 | 0x7300 | 0x87e0 | 0x8a9c |

At offer entry, x3 points to the owner control block at `0x100000`.
[SignOwnerOfferCall](../src/SignOwnerOfferCall.lean) proves that a
positive 32-bit count at offset 16 leads to the HT0 callback at
`0x20ec` in 22 instructions. Both child pointers must be eight-byte
aligned with 32-byte records in `[0x104000, 0x800000)`. The code
decrements the count, saves all eleven live registers, passes the
position in x11, and loads the two children into x12/x13 and x15/x16.
The save area and count occupy offsets 16 through 111. All other
memory and x2 survive.

[SignOwnerOfferHash](../src/SignOwnerOfferHash.lean) continues the
nonempty case through the first HT0 HASH, additionally requiring
x2 = `0x18d0`. The query uses the position words at 4328 and 4320,
the ordered children and two zero words. For any fixed oracle and
remaining fuel, `through_hash` reaches `0x2134` in 40 instructions,
169 cycles and one block. It gives the four reply words at `0x4040`,
the continuation link in x1, the original x2 and the saved registers
and updated budget. The request and reply use
`[0x4000, 0x4060)` and leave the owner control block untouched.

[SignOwnerOfferReturn](../src/SignOwnerOfferReturn.lean) and
[SignOwnerOffer](../src/SignOwnerOffer.lean) check the following exits.
Steps and cycles coincide. Counts for the last five cases start at
the callback continuation.

| Situation | Theorem | Steps | Destination |
| --- | --- | ---: | --- |
| Count zero at offer entry | `exhausted` | 5 | Tree return, x10 = 0 |
| x10 = 4 | `stop` | 16 | Tree return, x10 = 4 |
| Other nonzero status, first pass with twins | `veto` | 20 | Tree return, x10 = 0 |
| Other nonzero status, eligible pair | `accepted` | 25 first pass, 24 second | Tree return, x10 = 1 |
| x10 = 0, count zero | `last_declined` | 20 | Tree return, x10 = 0 |
| x10 = 0, count positive | `resume` | 25 first pass, 24 second | Seek or second-pass continuation |

A tree return requires the corresponding link at `0x100000`.
Selection also needs valid saved child pointers. It reads both
children again from the return state. The continuation reloads the
eleven registers from the save area, including x17 and x18. All
paths preserve x2. Only the resumed search writes memory after
the callback, copying the position to the packet at `0x2008`.

The rest of the HT0 callback from `0x2134` to its return is open.
The continuation reads its actual saved state. It remains to show that
the intervening callback preserves the save area, budget, children
and x2. The traversal to an offer and the path from a selected pair
to opening also remain separate.
