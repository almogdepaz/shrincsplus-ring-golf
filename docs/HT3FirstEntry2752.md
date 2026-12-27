# First HT3 list entry

[HT3FirstEntry2752](../src/HT3FirstEntry2752.lean) joins the port setup
after the [leaf call](TopCall2752.md), the
[initial descent](HT3Frames2752.md) and the [tip handler](TopHash.md).
Both theorems take just the leaf return PC. No memory or register
assumptions are needed to establish room for the stores.

| Theorem in `Alias29.U2752.HT3.FirstEntry` | Return PC | Twin scan |
|---|---|---|
| `keygen` | `0x1158` | `0x15b4` |
| `signer` | `0x5818` | `0x5c74` |

The nine port instructions copy the saved tree index from `0xb2008`
to the packet. Frame 512 points at the triple at `0x80000`. Its
initial nonce is zero and its header is `0x3100`. The function `words`
expresses all eight packet words using just the leaf return state.
Frame 256 supplies the parent modulus 1.

The run uses at most 61,149 instructions, 61,296 cycles and exactly
one one-block query. For any reply, `Stored` reads back the 120 low bits
and base-131 digit as the entry value, a zero nonce, a zero label and
a clear twin flag. Both the new record and the twin cursor point to
`0x4bbb50`. The tip store writes the nonce to the low half at offset 16.
The stack register and saved return link survive. Establishing the
contents of the input triple still requires the preceding leaf run.

## Back to the parent

[HT3FirstReturn2752](../src/HT3FirstReturn2752.lean) continues this
run through the [twin scan](TopTwins.md) and
[partner scan](TopSeek2752.md). Equal cursor and destination pointers
give a zero-length twin range. The END store changes the end of the
first list to `0x4bbb70` and leaves START at `0x4bbb50`. Both halves of
the word are available for the next partner scan. The machine restores the parent at heap
index 256. On this first draw both ends of the partner range are
`0x4bbcb8`, the start of sibling 513. No partner slot is read.

`keygen_back` and `signer_back` reach seek at `0x137c` and `0x5a3c`,
respectively, with STEP equal to one and CUR zero at frame 256. The
extra work after insertion takes at most 29 ordinary cycles. From the
original leaf return the limits are 61,178 instructions and 61,325
cycles, with the same one query. The `Parent` postcondition preserves
all memory from the twin entry except for END's word at 512 and the
STEP/CUR word at 256. `Snapshot.last` and `Parent.last` track the
address of the last installed frame, `0x9edc0` (frame 823), in x28 at
insertion and after the empty scans. This is the first return to a
parent. Costs of the remaining visits still need to be established.
