# HT3 signer coefficients and group outputs

[HT3Coeff.group](../src/HT3CoeffGroup.lean) verifies one group of
the 2,752-byte signer from the PRF loop head at PC 24096 through its
last leaf dispatch. The theorem takes `TreeLeaf.Ready`, a group index
below 35, the seed words and an arbitrary fixed hash.

| Group | Leaves | PRF answers | Coefficients | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–33, each | 12 | 13 | 25 | 910,276 | 2,595,559 | 11,089 |
| 34 | 4 | 5 | 9 | 215,892 | 737,535 | 3,697 |

[HT3Coeff.setup](../src/HT3CoeffTable.lean) obtains the PRF answers
from the executed queries. If `X` is their little-endian concatenation
and `n` the coefficient count, the three-word slots at `0x5000` hold
the first `n` digits of `X` in base `P_F`. The dividend buffer at
`0x4000` holds `X / P_F^n`. The `ideal` lemma identifies those digits
with `coefsM seed 3 0 g` evaluated under the same hash.

The [leaf proof](HT3Marks2752.md) then runs for every position in
the group. The coefficient table and tree word survive each leaf.
[HT3Coeff.Output.keep](../src/HT3CoeffFrame.lean) carries both the
945 retained marks and the exported triple for each earlier leaf
through later writes. `from_part` gives these outputs at the end of
any existing `LeafAll.Part .sign` witness.
