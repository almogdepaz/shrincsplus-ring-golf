# Complete owner menu call

[SignMenuRun2752](../src/SignMenuRun2752.lean) follows the signer from
`0x6da8` to the masked return address in x1. Its namespace is
`Alias29.U2752.Signer.Scan.Stores.Menu`. The proof combines the
[side loop](../src/SignMenuCachedLinks.lean), the
[miss arm](SignMenuMiss2752.md), the
[chain routine](../src/MenuChainRun2752.lean) and the
[root computation](../src/SignMenuCachedRoot.lean) using one fixed HASH
answer function throughout. Every chain call uses `MenuChain.piece`.

## Compression bounds

`priced` uses the two half flags at offset 56 in the **entry** state.
A left miss can touch only the first 45 records of this owner's menu.
The stronger frame in `MenuMiss.Filled.precise` therefore protects every
right half flag. The prologue and link stores also preserve both flags
and the table used to select them.

| Entry flags | Compression allowance |
|---|---:|
| Both set | 1 |
| One set | 25 |
| Neither set | 49 |

Each missing half needs at most two quarter chains and one half chain.
Each chain has eight one-block calls. Already populated quarters can
lower the actual cost. The root always adds one block. `piece` supplies
a uniform allowance of 49.

## Inputs and results

The caller supplies the entry PC and `Cached.Ports` for x2, x5 and
x10 through x12. `Cached.Valid` requires x14 below 64, x13 below
`32 * 616`, and an eight-byte-aligned x8 with room for 32 bytes in
[`0x104000`, `0x800000`). Both degree bytes at 5120 and 5121 must be
at most 7.

`from_initial` derives the table bounds from the embedded signer data
and a `Stores.Keeps` proof from the initial state. `initial` checks all
1233 possible half-selector bytes starting at `0xffb400` are below 25
and the first 50 quarter-selector bytes are below 5. The extra byte
after 616 pairs covers the second lookup at the largest permitted x13
without any offset-alignment assumption.

`call` exposes the state at `0x6f60` after both lookups. The final root
uses the actual query over those half records. The two result words
appear at x8 and x8 + 8 in memory and in registers x15 and x16. The
32-bit links at x8 + 16 and x8 + 20 identify the two halves selected
on entry. `Returned` restores x1, x3, x4, x6 through x9 and x28 through
x31, preserves x26 and the port settings, and bounds memory changes
to the save area, HASH workspace, the first 70 owner records and the
three destination words. `Returned.keeps` preserves the saved tokens
and embedded data for subsequent calls.
