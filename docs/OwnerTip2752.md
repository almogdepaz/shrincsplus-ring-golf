# Owner tip execution

The [signer wrapper](../generators/owner_image_2752.py) calls the menu
to fill a 32-byte tip record, then checks the older records before
advancing END. The three copies have identical instructions.

| Owner height | Entry | Return from menu | Resume | Seek |
| --- | --- | --- | --- | --- |
| 4 | 0x789c | 0x78b8 | 0x77e0 | 0x7798 |
| 5 | 0x8080 | 0x809c | 0x7fc4 | 0x7f7c |
| 6 | 0x88e4 | 0x8900 | 0x8828 | 0x87e0 |

[OwnerTipCode2752](../src/OwnerTipCode2752.lean) checks the 25 words
at all three entry addresses with `height4`, `height5` and `height6`.
`OwnerTip.prepare` reads START, END and owner from an aligned frame,
computes the byte offset and jumps to 0x6da8 in seven instructions and
seven cycles. Its `Ready` premise includes room for the new entry,
separation of the frame from the list and exactly `n` older entries
between START and END. It leaves memory unchanged.

[OwnerTip2752](../src/OwnerTip2752.lean) starts at the menu return.
`Calling.returned` connects the two segments given the masked link PC
and preservation of x4, x8 and x9. The concrete return addresses are even.
The menu body, its input bounds and the construction of the root and links
belong to the caller's separate menu proof.

`OwnerTip.finish` uses x15 and x16 as the two root words. It stores
the low byte as the new label, clears the new twin flag, and scans the
older records. On a hit it sets x26 and the twin flags of the new record
and the first matching older record. On a miss it preserves x26.
It increments x8 and END by 32 and resumes if x7 is zero, otherwise it
returns to seek.

[OwnerTipScan2752](../src/OwnerTipScan2752.lean) gives the exact scan
cost. Each low-word mismatch takes five instructions, each high-word
mismatch takes seven. A hit costs nine including its stores and jump.
An exhausted list costs one final instruction. The scan stops at the
first hit even when several older records agree, as proved by
`search_least`. The return segment adds three instructions for the label
and clear, then three to resume or four to seek. Each instruction costs
one cycle, so this segment costs at most `7*n + 9` cycles.

[OwnerTipFrame2752](../src/OwnerTipFrame2752.lean) derives the 32-bit
readbacks for END, the label and twin flags. `Done.words` preserves every
other aligned 32-bit field. `Done.frame` gives the corresponding 64-bit
frame, including the root and both child links written by the menu.
