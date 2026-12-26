# Matched pairs in the signer

[OwnerMatchedCode2752](../src/OwnerMatchedCode2752.lean) checks the
60-instruction window from `matched` through the jump to `use` in
each signer owner tree and each lower tree. The addresses below are
instruction indices from `seek`. The entry site is supplied by
`OwnerSeek.Site` or `LowerSeek.Site`.

| Tree | matched | twins | saved | use | offer |
| --- | ---: | ---: | ---: | ---: | ---: |
| Owner heights 4, 5 and 6 | 90 | 133 | 144 | 208 | 234 |
| HT0 | 99 | 142 | 153 | 217 | 243 |
| HT1 and HT2 | 115 | 158 | 169 | 233 | 259 |

`OwnerMatched.root` executes the root bypass to `offer` in one cycle.
The nonroot case takes `TopHash.PairReady` and `HT3.Matched.Table`.
These include the HASH ports, x27 equal to 131, distinct current and
root frames, aligned child values, room for another record, the older
record count and the parent modulus with its arithmetic bounds. Selecting
the two children and establishing these premises belong to the caller.

## Sharing the HT3 proof

`TopHash.PairBlock` identifies just the instructions needed for a pair.
The HASH setup, reply reduction and stores are shared across the
implementations. `TopTwins.ScanAt` identifies the eleven comparison and
marking instructions. The original HT3 theorems instantiate these
shorter instruction ranges. `HT3.Matched.Fresh.fields` gives record
and twin readback independently of the continuation PC.

[OwnerMatchedExit2752](../src/OwnerMatchedExit2752.lean) checks the
actual END store and the two backwards branches, whose encoded
displacements differ across these trees. Mode zero resumes at index
18. Mode one returns to `seek`, and other modes jump to `use`.

[OwnerMatchedScan2752](../src/OwnerMatchedScan2752.lean) supplies
`Inserted` with the new entry, both pointers, the first matching full
value or the no-match condition, the START and END fields, and the
register and memory frame. `Inserted.links` reads the child addresses
as 32-bit words. `receipt` retains all eight request words and four
reply words, the position at 0x2008, and the HASH ports including x27.
The register frame preserves x1 and x2. Outside the HASH area, the
possible changes are the END doubleword, the new record and an older
twin flag.

## Cost and continuations

[OwnerMatched2752](../src/OwnerMatched2752.lean) gives both a lockstep
`run` and a fixed-function `fixed` and `piece`. Let `n` be the number
of older entries, `k` the actual comparison-loop steps, and `d` the
mode-dependent dispatch charge (3, 5 or 6). The proof bounds `k` by
`7*n + 2`. The nonroot run executes `43+k+d` instructions and charges
`190+k+d` cycles. A single HASH compresses one block and accounts for
130 cycles. Ordinary instructions account for `60+k+d` cycles.
The query takes the current header, the position word, the two child
values and two zero words from the executed packet setup.

[OwnerMatchedPartner2752](../src/OwnerMatchedPartner2752.lean) extends
both runs back to the partner search at index 39. Given `j` earlier
unequal labels and a present match, `partner` and `partner_fixed`
execute the next `4*j+9` ordinary steps, including the cursor store
and left/right selection, before the matched-pair run. The query is
specified using the original state at index 39.
