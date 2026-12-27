# Owner frame setup and failure exits

[SignStoreOwnerClear](../src/SignStoreOwnerClear.lean) extends the
[menu clear](../src/SignStoreMenu.lean) through the first owner search
instruction. In namespace `Alias29.U2752.Signer.Scan.Stores.Owner`,
`clear_to_seek` starts at `0x6d8c` with x2 = `0x18d0`, height h in the
word at 4376 and x26 = 2ʰ. It preserves the retry words (including both
tokens and the table), history and saved state from `0x18d0` through
`0x1920` except the padding word at `0x18f8`. All 128 flags per active
owner remain clear at search entry.

| Height | Owners | Heap frames | First seek | Saved link | Steps from 0x7164 | Steps from 0x6d8c |
| --- | ---: | ---: | --- | --- | ---: | ---: |
| 4 | 16 | 31 | 0x7798 | 0x7190 | 808 | 6,956 |
| 5 | 32 | 63 | 0x7f7c | 0x7248 | 1,584 | 13,876 |
| 6 | 64 | 127 | 0x87e0 | 0x7300 | 3,129 | 27,709 |

Steps and cycles coincide here. [SignStoreOwner](../src/SignStoreOwner.lean)
checks the height branches and calls in `to_seek`. Starting at `0x7164`
requires only x2 and the height word. Other heights reach `0x136c` in
10 steps by `invalid_height`.

[SignStoreOwnerTree](../src/SignStoreOwnerTree.lean) checks all three
tree prefixes against the image. [SignStoreOwnerRow](../src/SignStoreOwnerRow.lean)
checks each 64-byte frame write using the relation between x4 and
the heap number in x8. It discharges alignment and span checks, then
follows the increment and unsigned row limit. Internal nodes use 25
instructions each and leaves use 23. The frame writes stay in
`[0x101000, 0x103000)`. The saved link at `0x100000` and the position
saved at `0x100008` and `0x2008` survive.

[SignStoreOwnerExit](../src/SignStoreOwnerExit.lean) checks two later
paths for every height. Given x3 = `0x100000` and the matching saved
link, `miss_retry` takes seven steps from the tree's miss instruction
to `0x1450`. With x10 = 4, `stop_reject` takes five steps from the
following return sequence to `0x136c`. Both preserve x2 and all memory.

## Retaining setup writes

The stronger `Owner.setup_tree_installed`, `Owner.to_seek_installed`
and `Menu.to_seek_installed` retain the checked intermediate states
at each row setup, frame write and loop guard. The relation
`Owner.Installed` also records the initial list address, heap base,
owner counter and hash registers. Later readback proofs can use these
witnesses without an assumption about the incoming frame memory.

## First owner descent

[SignOwnerFirstMenu](../src/SignOwnerFirstMenu.lean) proves
`Owner.to_tip` from `0x7164` with the same state base and height word
as `Owner.to_seek`. The initial contents of the frame area are arbitrary.
The stronger setup lemmas retain the actual states during frame writes.
[SignOwnerFrameLoads](../src/SignOwnerFrameLoads.lean) and
[SignOwnerFrameRows](../src/SignOwnerFrameRows.lean) read back the
first frame of each row and show that later stores preserve it. Each
frame reserves 72 bytes per capacity slot across its four arrays.

[SignOwnerDescent](../src/SignOwnerDescent.lean) applies the shared
[seek and join proofs](TopSeek2752.md). The root takes 13 instructions,
each other internal node takes six for seek and twelve for join,
and the tip takes six. The descent takes exactly `18*h+1` instructions
and cycles and leaves memory unchanged.

| Height | First tip PC | Frame | First list | Steps from `0x7164` | Resume PC |
| --- | --- | --- | --- | ---: | --- |
| 4 | `0x789c` | `0x101400` | `0x3a1450` | 881 | `0x77e0` |
| 5 | `0x8080` | `0x101800` | `0x3ced50` | 1,675 | `0x7fc4` |
| 6 | `0x88e4` | `0x102000` | `0x3fa250` | 3,238 | `0x8828` |

## First menu

`Owner.from_ring` starts at `0x69cc` with x2, the height word and
`Menu.Parameters` (table, degree bounds and ring capacities). It carries
the ring records, cleared flags and saved words to the tip. Owner zero
has an empty list. Both requested halves are cold. The 49-block menu
allowance consists of 24 for each half and one for the root.

`Owner.first_menu` composes this prefix with the
[owner menu](OwnerMenu2752.md) using the same hash function. It gives
a paid segment with the ring allowance plus 49. At resume the list
contains its first entry, with zero twin marker. The result retains
the root, both opening links and the menu frame guarantees.
The subsequent search, further menu requests, offers, failure exits
and selected-pair path still need composition with this segment.

## Resume and second tip

[SignOwnerSibling](../src/SignOwnerSibling.lean) recovers the first two
parent links, the right list address and its owner number from the final
row of stores. [SignOwnerNeighbors](../src/SignOwnerNeighbors.lean)
checks the common parent and the available space in both frames. These
facts survive the first menu because its write to the left frame updates
the list end in a separate doubleword.

| Height | Parent | Second frame | Second list |
| --- | --- | --- | --- |
| 4 | `0x101200` | `0x101440` | `0x3ac190` |
| 5 | `0x101400` | `0x101840` | `0x3d3a60` |
| 6 | `0x101800` | `0x102040` | `0x3fdda8` |

[SignOwnerParent](../src/SignOwnerParent.lean) follows the resume link
and reads the newly installed left label. The right range is empty at
step zero. These 21 instructions change only the doubleword at the
parent frame plus 24, setting the step to one and the cursor to zero.
[SignOwnerSecond](../src/SignOwnerSecond.lean) executes the next 24
instructions, which visit the parent and descend to the right tip
at the same menu PC. Owner one has an empty list.

`Owner.Resumed.second` gives all 45 steps and cycles plus the second
menu entry from the return and the preserved fields. The complete
`Owner.from_ring_second` derives those fields during setup and starts
with the same assumptions and compression allowance as `Owner.first_menu`.
It stops before the second call.
