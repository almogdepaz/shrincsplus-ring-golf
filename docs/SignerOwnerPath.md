# Owner paths in the 2,752-byte signer

[SignOwnerPath](../src/SignOwnerPath.lean) proves
`Alias29.U2752.Signer.Scan.OwnerPath.to_opening` from the first
instruction after a successful owner-tree call to the entry of
opening at `0x73b4`. The call returns one in x10. The theorem
`after_dispatch` starts three executed instructions later.

| Height | Return PC | Path PC | Table address | Halfwords in traversal order | Instructions at most | Cycles at most |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | `0x7190` | `0x71a4` | `0xffb380` | 128, 512, 512, 256 | 2,686 | 2,710 |
| 5 | `0x7248` | `0x725c` | `0xffb3a0` | 128, 512, 512, 16, 256 | 3,356 | 3,386 |
| 6 | `0x7300` | `0x7314` | `0xffb3c0` | 128, 512, 512, 16, 16, 256 | 4,026 | 4,062 |

The bounds include the dispatch, all divider calls and the final
jump. They equal `670*h + 6` instructions and `676*h + 6` cycles.
This segment executes no hash instruction.

## Inputs

[SignOwnerPathCode](../src/SignOwnerPathCode.lean) checks all three
placements in the signer image. Register x2 is `0x18d0`. The word
at 4368 supplies the row. Its low h bits are tested from most to least
significant. The word at `0x1908` holds `dst k = 0x710e0 - 24*k`,
where k is the number of preceding fields and k ≤ 32.

The caller supplies a `Trail` with the initial pointers in x17 and x18.
The two records at each level are doubleword aligned, start at or above
`0x80000` and have 24 accessible bytes. A zero bit selects the first
record, a one bit the second. Above the final level, the selected
record's word at offset 16 holds the next two pointers, low half first.

[SignOwnerPathDivide](../src/SignOwnerPathDivide.lean) requires the
`Table` halfwords listed above in the incoming memory. All are powers
of two, so execution skips both high-byte conversions around the
shared divider at `0x151c`. The caller must establish the input
memory, the trail and the selected return from the tree.

## Results

[SignOwnerPathWalk](../src/SignOwnerPathWalk.lean) and
[SignOwnerPathLoop](../src/SignOwnerPathLoop.lean) cover every write,
including the last sibling. For step q starting at zero, take the
sibling's low and high words as a little-endian 128-bit integer. The
two limbs of its quotient by table entry q occupy offsets zero and
eight at `dst (k+q+1)`. The theorem gives the final memory contents
of every such pair. All other words, including the unused third word
of each field, stay unchanged except for `0x1908`.

At opening, x17 holds the selected last record and x18 the sibling.
Register x2 remains `0x18d0`, and x22 and the word at `0x1908` equal
`dst (k+h)`. The theorem covers up to 38 total fields. In particular
a path with more than 36 can write below field 144 before the opening
test. `Output.matches` proves that x22 equals field 144 (`0x70d80`)
exactly when `k+h = 36`. Executing that test and the later opening
instructions lies outside this theorem.
