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
and base-131 digit as the entry value, a zero label and a clear twin
flag. Both the new record and the twin cursor point to `0x4bbb50`.
The stack register and saved return link survive. Establishing the
contents of the input triple still requires the preceding leaf run.
