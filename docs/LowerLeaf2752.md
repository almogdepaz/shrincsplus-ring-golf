# Lower signer leaf execution on the 2752 image

`LowerLeaf.run` starts at a signer leaf entry with an arbitrary machine
state and a fixed hash function. Its only machine premise is the entry
PC. It executes the seven startup instructions and the first group's
PRF loop through coefficient initialization. `LowerLeaf.run_group`
starts at any valid group head with the `Ready` register and tree
invariant and the two seed words. Both runs compose with any remaining
interpreter fuel.

| Layer | Entry PC | Groups | Leaves | PRF call site | Coefficient entry |
| --- | --- | ---: | ---: | --- | --- |
| HT0 | 0x3e08 | 43 | 512 | 0x3e84 | 0x3ebc |
| HT1 | 0x491c | 83 | 992 | 0x499c | 0x49d4 |
| HT2 | 0x5420 | 43 | 512 | 0x54a0 | 0x54d8 |

The PRF site starts with the header store. Each call takes six
instructions and 135 cycles including the one-block HASH. The final
group in each layer makes nine calls for eight leaves. Every earlier
group makes thirteen calls for twelve leaves. HT0 uses one fewer
instruction to load its layer tag. The complete first prefix therefore
takes 117 instructions and 1800 cycles on HT0, and 118 instructions
and 1801 cycles on HT1 and HT2.

`LowerLeaf.Coefficients.data` identifies every response with the
corresponding `wirePrfHt` request using the initial tree in x11, the
seed at addresses 16 and 24, the layer, the group and the call index.
The tree is saved at 0x2008. The register and memory frame preserves
x1, x2 and all memory outside the 64-byte request and the actual answer
array at 0x4000. This includes the saved caller words at 0xb2000 and
0xb2008.

## Conversion and evaluation

`LeafPoly.Site` indexes the HT3 keygen and signer placements and
the HT0, HT1 and HT2 signer placements. The coefficient and Horner
slices have different relative JAL offsets at these locations.
`Site.coef_at`, `Site.chain_at` and `Site.madd_at` check the
actual words, including the full multiply-add routine. The shared
`Site.convert_run` and `Site.poly_run` proofs give the interpreter
costs and the exact memory and register results. The original HT3
theorem signatures specialize these proofs at `Site.top`.

`LowerLeaf.through_group` extends any valid group PRF run to its
first leaf. `LowerLeaf.first_leaf` begins at the actual subroutine
entry, so it takes just the entry PC as a machine premise. In both
theorems `AtLeaf.values` identifies every coefficient triple with the
corresponding base-`P_F` digit of the PRF replies joined in call
order. The quotient buffer occupies at most 0x4000 through 0x419f,
and the coefficients occupy at most 0x5000 through 0x5257. The tree
word survives at 0x2008.

| Leaves in group | 32-bit limbs | Coefficients | Conversion instructions | Conversion cycles |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 104 | 25 | 117251 | 171851 |
| 8 | 72 | 17 | 55251 | 80955 |

The counts include the final ADDI that sets x12 to 0x2040. They
exclude the preceding PRF calls.

## First chain mark

`LowerLeaf.first_mark` runs from leaf routine entry to the first
conditional mark store. The additional premise x2 = 0x18d0 fixes the
stack address used to load the selected leaf. The exit state retains
the caller's x1, x2, the tree word and the two saved caller words. The
accumulator equals the polynomial on the group's coefficients evaluated
at 1. The marker in x6 is the selected leaf index minus the current
leaf. The mark address in x24 advances only for a zero marker.

| Layer | Selected leaf | Mark base | Chains | Width | First mark PC |
| --- | --- | --- | ---: | ---: | --- |
| HT0 | 0x10e8 | 0x800000 | 21 | 54 | 0x3f78 |
| HT1 | 0x10f0 | 0x810000 | 22 | 43 | 0x4a90 |
| HT2 | 0x10f8 | 0x820000 | 21 | 54 | 0x5594 |

`AtChain.run` makes the same transition for every valid chain
number from its chain entry. It includes the eleven packet setup
instructions and clears all four padding words.

## Exporting each triple and returning

[LowerLeafExport](../src/LowerLeafExport.lean) copies the last three
24-byte endpoints to `0x80000 + 72*f` for leaf `f = 12*g+j`. HT0
and HT2 start the copy at endpoint 18 (`0x61b0`). HT1 starts at
endpoint 19 (`0x61c8`). `Exported.words` gives the source of each of
the nine output words. `Exported.frame` preserves every other word.
The proof takes the contents of the endpoint buffer as its input.

[LowerLeafDispatch](../src/LowerLeafDispatch.lean) checks the copy
and both branches against the signer image, starting at the following PCs.

| Layer | Copy | Next leaf | Next group | Groups | Total dispatch cycles |
|---|---|---|---|---:|---:|
| HT0 | `0x40d0` | `0x3efc` | `0x3e24` | 43 | 11,351 |
| HT1 | `0x4bfc` | `0x4a14` | `0x4938` | 83 | 21,991 |
| HT2 | `0x56ec` | `0x5518` | `0x543c` | 43 | 11,351 |

`LowerLeaf.dispatch` assumes x28 points at `0x6000`, x3 at the
destination triple, x4 holds the leaf number, x7 the group size and
x27 the position within the group. It advances x3 by 72 and x4 and x27
by one. Only these three registers and x20 can change. The 22-step
path starts the next leaf, the 24-step path starts a new group, and
the final 25-step path returns through x1 with bit zero cleared.
Each instruction costs one ordinary cycle. All layers end with an
eight-leaf group. `dispatch_total` checks the sum over the whole
layer, excluding the work to produce the endpoints.
