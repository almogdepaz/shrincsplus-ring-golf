# Owner menu, cached paths

`SignMenuCachedLinks` models the 2,752-byte signer's menu arguments.
The input registers are x8 (root destination), x14 (owner) and x13
(menu offset). The call uses x2 = 0x18d0 and HASH ports x5 = 0,
x10 = 0x2000, x11 = 64, x12 = 0x2040.

`Valid` requires an 8-aligned destination with room for 32 bytes in
[0x104000,0x800000), an owner below 64 and an offset below 32 × 616.
The half address bound permits any byte at the selected table address.
Each resulting 64-byte span is inside [0x80000,0x104000). These bounds
alone do not establish table semantics or a populated cache.

`SignMenuCachedRoot` handles the HASH and the return. The proofs in
`Alias29.U2752.Signer.Scan.Stores.Cached` apply to the
checked instruction image. The two query inputs are read from the linked
halves after the menu prologue saves x1, x3, x4, x6, x7, x8, x9 and
x28–x31.

| Theorem | PC range | Instructions | Cycles | Effect |
| --- | --- | ---: | ---: | --- |
| `prepare` | 0x6da8 → 0x6e00 | 22 | 22 | Save the caller, set up the first side |
| `side` | 0x6e00 → 0x6e30 or 0x6f50 | 12 | 15 | Read the table, write one 32-bit link and test the half flag |
| `next` | 0x6f50 → 0x6e00 or 0x6f60 | 4 | 4 | Advance past either side |
| `both` | 0x6da8 → 0x6f60 | 54 | 60 | Visit both cached sides, keeping both links |
| `root_packet` | 0x6f60 → 0x6fbc | 23 | 23 | Prepare the exact eight words for a valid HASH |
| `answer` | 0x6fc0 → return | 26 | 29 | Reduce the reply, install the two words and restore the caller |

`through_cached` assumes both half flags are nonzero on entry. For every
fixed HASH function, the call consumes 104 instructions, 242 cycles and
one query block, including the HASH at 0x6fbc. It exposes the returned
x15/x16, both words and links at the destination, the eleven restored
registers, unchanged x26, HASH ports, restored position in the packet and return PC.
All memory outside the 88-byte save area, packet and reply area, and
the first 24 bytes of the destination is preserved. `Returned.keeps`
specializes that frame to the retry tokens and read-only data. A miss
stops the `side` theorem at the half-fill path at 0x6e30.
