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

The leaf builder, search after this reduction and search continuations
after a declined offer remain explicit execution obligations. The
budget adds one block for the first HT0 tip or two for the first HT1
or HT2 tip to the leaf, remaining search and offer costs.
