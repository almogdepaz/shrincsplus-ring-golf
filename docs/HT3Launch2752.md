# From the HT3 leaf call to the first parent

[HT3Launch2752](../src/HT3Launch2752.lean) joins the complete leaf
computation and the [first record](HT3FirstEntry2752.md). The same
fixed HASH function drives the PRF, all chains and the first tip.
`Runs` gives the interpreter equality for any remaining fuel.

| Theorem | Start | Ending seek PC | Instruction bound | Cycle bound | Blocks |
| --- | --- | --- | ---: | ---: | ---: |
| `Launch.keygen` | Initial keygen state | `0x137c` | 29,276,477 | 87,096,653 | 380,724 |
| `Launch.signer` | `0x5808` | `0x5a3c` | 31,226,465 | 89,047,877 | 380,724 |

The signer assumes the tree index in x11 is zero and the key buffer
contains the stated secret key. Keygen starts at the loader. The
block count consists of 380,723 for the 412 leaves and one for the
first tip. The bounds stop with frame 256 current and STEP one.
Further tree draws and termination are separate.

`FirstEntry.exact_run` exposes the ordinary prefix length and cost
before choosing a HASH reply. `FirstEntry.resume` handles the two empty
scans after that reply. Their earlier bounded theorems still hold.

`Launch.payload_eq` reads the first triple from the leaf computation.
The live x13, x14 and x15 of chains 19, 20 and 21 give the six data
words and the header bits. The tree index word is zero.
`Loaded.readback` checks the resulting base-131 value, label and twin
flag at the parent seek, after the END and STEP stores.
`Loaded.nonce` reads back zero in the low half of `0x4bbb60`, the
nonce field of frame 512's first record. `Loaded.last` shows that x28
still points to frame 823 at `0x9edc0`. The saved return link and stack
pointer still match the caller.
