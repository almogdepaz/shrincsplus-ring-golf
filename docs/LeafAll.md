# HT3 leaves in the 2752 images

The theorems here are in `Alias29.U2752.LeafAll`. They apply to both
deployed images for an arbitrary fixed hash function. `Runs` gives
an interpreter equality for every amount of subsequent fuel, with
separate instruction, cycle and HASH block counts. Cycle totals below
include the charge of 130 cycles for each one-block query.

## One leaf

[LeafAllChain](../src/LeafAllChain.lean) connects the Horner evaluation
to the first mark and the endpoint to the next chain. Each `Chain`
retains the input state, the Horner result, the ready registers at
mark zero, the interpreter equality, the endpoint words and the next
register invariant. [LeafAllLoop](../src/LeafAllLoop.lean) proves
`all_chains` for the 22 consecutive chains. `Via.endpoint` shows
that subsequent chains preserve each completed endpoint.

[LeafAllRun](../src/LeafAllRun.lean) proves `run` from the leaf head
at PC 6204 in keygen or 24316 in the signer. Its premises are
`j < min 12 (412 - 12*g)` and `Entry`, which fixes the PC, HASH ports,
radix, coefficient limit, destination, leaf index, group size and
position. The trace includes setup, the 22 Horner runs, 923 HASH calls,
the final three-endpoint export and dispatch. `Outcome.exported`
identifies each output triple with the actual live registers at the
end of chain 19, 20 or 21. `Outcome.next_leaf` supplies the next
entry when the group continues.

| Group | Image | Instructions per continuing leaf | Cycles per continuing leaf |
|---|---|---:|---:|
| 0–33 | Keygen | 61,343 | 197,090 |
| 0–33 | Signer | 66,076 | 201,826 |
| 34 | Keygen | 45,151 | 173,506 |
| 34 | Signer | 49,884 | 178,242 |

The last leaf of a full group takes two extra instructions and cycles.
The last leaf of group 34 takes three extra instructions and cycles.

## One group after its PRF

[LeafAllStart](../src/LeafAllStart.lean) starts at the coefficient
loop, PC 6140 in keygen or 24252 in the signer. `CoeffEntry` gives the
registers expected after the PRF loop. No assumption about answer bytes
or previous coefficient contents is needed. The conversion runs on
104 limbs and produces 25 coefficients for a full group. The short
group uses 40 limbs and nine coefficients. `Converted.words` gives
the exact resulting memory in terms of `LeafPoly.convert`.

[LeafAllLeaves](../src/LeafAllLeaves.lean) iterates to the actual
group boundary. [LeafAllGroup](../src/LeafAllGroup.lean) proves
`group` for every `g < 35`, including the conversion once and all
the leaves. `Group.exports` records all nine doublewords per leaf
surviving to the group exit. The frame covers the stack, seed,
caller registers x1 and x2, earlier output triples and the remainder
of the output array beyond this group.

| Group | Image | Instructions | Cycles | HASH blocks |
|---|---|---:|---:|---:|
| 0–33 | Keygen | 853,369 | 2,536,933 | 11,076 |
| 0–33 | Signer | 910,165 | 2,593,765 | 11,076 |
| 34 | Keygen | 196,898 | 717,878 | 3,692 |
| 34 | Signer | 215,830 | 736,822 | 3,692 |

The PRF is outside these counts. These machine traces leave the
connection to the mathematical leaf values and the final contents of
every signer mark slot to separate proofs.
