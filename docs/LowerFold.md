# Paired endpoints in the lower signer leaves

[LowerFold.run](../src/LowerFold.lean) checks the selector and endpoint
loads for an absorbing round in the [lower leaves](LowerLeaf2752.md).
Its namespace is `Alias29.U2752.LowerFold`. Entry is immediately after
the plain-chain test. The routine ends at the first header instruction.

| Layer | Entry | Exit | Plain chains | Rounds per absorbing chain |
|---|---|---|---:|---:|
| HT0 | `0x3f98` | `0x4060` | 12 | 53 |
| HT1 | `0x4ab0` | `0x4b8c` | 13 | 42 |
| HT2 | `0x55b4` | `0x567c` | 12 | 53 |

The inputs are x9 equal to the plain count plus an ordinal `i < 9`,
x29 equal to the step `k` in the indicated range, x10 equal to
`0x2000`, and x28 equal to `0x6000`. The [image slices](../src/LowerFoldCode.lean)
use the same middle tests and loads as HT3. HT0 and HT2 have distinct
rotation offsets from HT1 and need no padding test.

[The branch proof](../src/LowerFoldRoute.lean) returns the first index
in x21 and the exact instruction and cycle counts up to the first load
block. [Schedule agreement](../src/LowerFoldSchedule.lean) checks all
1,332 layer, chain and step combinations. The index equals the left
endpoint of the verifier's pair at depth `rounds l - 1 - k`. All
nonpadding endpoints precede the current chain.

[The loads](../src/LowerFoldLoad.lean) use 24-byte records at
`0x6000 + 24*j`. The four words at `0x2020` through `0x2038` receive
the low and middle limbs. x15 receives its incoming value OR the
left high limb shifted by one and the right high limb shifted by two.
For HT1 index 12 the right words are zero and the high limb contributes
nothing. The only scratch registers are x15 and x20 through x22.
Memory outside `[0x2020, 0x2040)` is unchanged.

## Exact costs

`steps l i k` and `cycles l i k` count only this selector and its
loads. Each execution takes at most 45 instructions and 51 cycles.
[LowerFoldCost](../src/LowerFoldCost.lean) sums these using
`LeafMark.Fold.total` across each chain and then all nine chains.

| Layer | Instructions per leaf | Ordinary cycles per leaf |
|---|---:|---:|
| HT0 or HT2 | 17,927 | 20,750 |
| HT1 | 15,009 | 17,238 |

The totals exclude the plain-chain test, mark handling, HASH and its
header construction. This proof relates the loaded words to machine
memory. The caller must establish what the preceding endpoint writes
stored there.
