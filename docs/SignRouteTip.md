# First tip of each lower signer tree

`SignRouteTipBegin` supplies the initial search invariant for
`SignRouteTree`. Names below are in
`Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip`.

After the leaf builder returns, the signer installs the frames and
descends from heap index two to the first tip. That tip hashes the
first three leaf records with nonce zero. The first reply is used
directly for HT0. For HT1 and HT2, the second packet clears the high
24 bits of the first header and adds 2048. It keeps the tree index,
copies all four first-reply limbs into words two through five, and
sets the final two words to zero.

| Requested tree | First HASH | Second HASH | First list load | Retained middle bits |
| --- | --- | --- | --- | ---: |
| HT2 | `0x50a8` | `0x50e8` | `0x515c` | 55 |
| HT1 | `0x45a4` | `0x45e4` | `0x4658` | 55 |
| HT0 | `0x3ad0` | — | `0x3b44` | 56 |

`second` checks the 15 instructions before the second ECALL and
identifies its input. `parse` checks the 13 instructions and 16 cycles
from the last reply to the load of the list end. Register x13 gets
the low word. Register x14 gets the indicated low bits of the middle
word. Register x15 combines x14 with the next word modulo 131,
shifted above those bits.

`descend` proves the execution from the initialized seek to the first
list load with the same answer function for both calls. It preserves
memory outside `[0x2000,0x2060)`, the tree index within that range,
the offer counter, frame links and all words required by the caller.
`include_first` prepends this execution to the rest of a search.
`piece` consequently has no separate `Begin` premise.

## First insertion and return to the search

[SignRouteTipSlot](../src/SignRouteTipSlot.lean) recovers the list
pointers and the parent modulus from the installed frames. The first
node is 512 at HT0 and HT2 or 1024 at HT1. At each level START and
END coincide, and the parent modulus is one. The 18 store instructions
take 33 cycles. The first two doublewords receive the reduced reply.
The next two doublewords are zero, since the nonce, right child,
label and twin flag are all zero. This holds for arbitrary previous
contents of the destination. The two zero stores leave complementary
masks whose bitwise AND is zero.

[SignRouteTipSaved](../src/SignRouteTipSaved.lean) checks the empty
twin scan and the END update. `Landed.save` takes at most 23 instructions
and 38 cycles including the stores. It preserves START, advances END
by 32 bytes and resumes at seek instruction 18 in mode zero. Only the
fresh record and the doubleword containing END can change in memory.

`first_saved` starts at the initialized seek and uses the same HASH
function throughout. It costs one block at HT0 or two at HT1 and HT2.
`piece_after_save` carries the same offer allowance and caller data to
the new search entry. The leaf builder, search after this insertion and
continuations after a declined offer remain explicit obligations.
