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

These are separate execution results. They leave open the traversal
between the initial seek and those return sites, including the menu
and offer callbacks, the search cost, and the selected-pair path.
