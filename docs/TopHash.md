# Shared HT3 tip and pair requests

[TopHashCode](../src/TopHashCode.lean) takes 77 instructions directly
from the keygen tree and checks their presence in both concrete programs
of `images2752`. Use `Alias29.U2752.TopHash.keygen` or
`Alias29.U2752.TopHash.signer` for the `CodeAt` argument below.
The instruction source is [the shared generator](../generators/ht3_image_2752.py).

| Label | Keygen PC | Signer PC |
|---|---|---|
| tip | `0x1480` | `0x5b40` |
| tip HASH | `0x14f8` | `0x5bb8` |
| matched | `0x1508` | `0x5bc8` |
| pair HASH | `0x153c` | `0x5bfc` |
| reduce | `0x1544` | `0x5c04` |
| entry stores | `0x156c` | `0x5c2c` |
| twins | `0x15b4` | `0x5c74` |

[TopHashPacket](../src/TopHashPacket.lean) proves the exact eight words
read at the HASH instruction. The second word is the tree index already
in memory at `0x2008`. At a tip the header combines the frame header,
the number of previous 32-byte entries and three high fields from the
leaf triple. The payload consists of each element's two low words.
At a nonroot match, x17 and x18 point to the two children. The payload
contains their four value words followed by two zero words.

Both paths require the entry PC, x5 = 0, x10 = `0x2000`, x11 = 64,
x12 = `0x2040`, x27 = 131, a 64-byte frame in x4 and either the
72-byte triple referenced by that frame or two readable 16-byte values.
These regions must be 8-byte aligned and fit above the packet and
reply in guest memory. `PairReady` additionally requires x4 ≠ x6
because a root match branches to the offer routine.

[TopHashReply](../src/TopHashReply.lean) follows the oracle answer
through the common reduction, up to the entry stores. Both simulations
include one HASH call of one block, charged 130 cycles.

| Theorem | Instructions | Total cycles | x17 and x18 |
|---|---:|---:|---|
| `TipReady.sim` | 44 | 176 | nonce and zero |
| `PairReady.sim` | 25 | 157 | original left and right pointers |

The postcondition `Parsed` exposes the four answer words at
`0x2040` through `0x2058`. Registers x13 and x14 hold the low 64 and
next 56 bits. Register x15 combines the 56 bits with the third answer
word modulo 131 shifted left by 56. The tree word at `0x2008`, all
memory outside `[0x2000, 0x2060)` and all registers other than x8,
x9 and x13 through x19 are preserved.

## From the reply to the twin scan

[TopHashStore](../src/TopHashStore.lean) proves another 18 instructions
and 33 cycles. [TopHashEntry](../src/TopHashEntry.lean) composes them
with the two requests. Stopping just before the first twin test,
`TipReady.saved` gives 62 instructions and 209 cycles and
`PairReady.saved` gives 43 instructions and 190 cycles. Each still
charges exactly one block.

These store results additionally assume `Space` and the parent's
modulus at entry. The destination must have room for 32 bytes at END,
with both 64-byte frames below it. The parent modulus must equal the
given `m` and satisfy [`JoinLabel.Fits`](../src/JoinLabelWords.lean).
The proof derives the weight of the upper limb from the two REMU
instructions on either side of the increment.

The `Entry.value` theorem reconstructs the first 128 bits of the record
as the low 120 bits of the answer plus its base-131 digit times 2¹²⁰.
The new record also contains the low 32 bits of x17
and x18, the low 120 bits of the answer modulo `m`, and a zero twin
flag. Only that record changes during the stores. At twin scan entry
x8 points to it and x16 holds START. Establishing the dynamic
addresses and frame contents from the preceding tree code and running
the twin scan are separate steps.

Check the whole path with `python3 -B tools/build.py TopHashEntry`
in the project Lean environment.
