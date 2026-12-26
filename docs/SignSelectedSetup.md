# Selected top tree to the first scan

[SignSelectedSetup](../src/SignSelectedSetup.lean) proves the path
from the selected branch destination at `0x1018` to the first live
scan at `0x1238` in the [signer image](SignerImage2752Run.md).

`Scan.Chosen` is the postcondition needed on a nonzero HT3 return.
It asks for the state base in x2, aligned and readable source records
in tree scratch, and agreement of the chosen mark with the two words
read from each of x17 and x18. The tree must preserve the startup
words and the count workspace from the loaded state. The workspace
starts zero by the sign loader proof. No hypothesis about its contents
is needed from the counting code.

| Interval | End PC | Instruction bound | Cycle bound |
|---|---|---:|---:|
| [Copy both retained subtrees](SignSaveTop.md) | `0x107c` | 14,382 | 14,382 |
| [Extract tokens and quotients](SignTopTokens.md) | `0x10ec` | 1,324 | 1,342 |
| [Construct both count tables](SignCounts2752.md) | `0x1114` | 36,154 | 36,154 |
| [Narrow the row, hash the seed and resume](SignerImage2752Run.md#first-scan) | `0x1238` | 3,647 | 3,776 |
| **Total** | | **55,507** | **55,654** |

`Chosen.run` gives the ordinary instructions through the second count
return and establishes `Counted`. `Chosen.execute` adds the startup tail
and supplies the interpreter result with any amount of remaining fuel.
The only compression in these four intervals is the seed query.

`Chosen.cost` removes the selected continuation hypothesis from
`Counted.cost`. The top tree still has to reach the indicated return
with the saved data on success, within its block allowance. Each
admitted visit still has to meet its charge and restore the invariant
or exit. These are pointwise statements at a fixed hash.

Check with `lake build +SignSelectedSetup`.
