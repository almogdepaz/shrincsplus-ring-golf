# Owner menu cache misses

The menu routine in [the signer generator](../generators/sign_image_2752.py)
enters the half-record miss arm at `0x6e30`. There are two quarter
checks, each with a cold path to the chain subroutine at `0x7028`.
A third call combines the resulting two records. The half is then
ready at `0x6f50`, where the outer loop advances the side.

[SignMenuMiss2752](../src/SignMenuMiss2752.lean) checks the 72
instructions in that arm against the packed signer. In
`Alias29.U2752.Signer.MenuMiss`, `fill` assumes the register
equations in `Input`, owner below 64, side below 2, a half index
below 25 in x8, both quarter nonces below 5 and degree bytes at
5120 and 5121 at most 7. It also takes `Chains`, the fixed-HASH
subroutine contract using [MenuChainSpec2752](../src/MenuChainSpec2752.lean).
The subroutine is responsible for the eight one-block calls from each
valid entry. The caller establishes each such entry and uses its
checked register, memory and return conditions.

The two table bytes at `0xffb400 + 2*k` select quarter slots
`5*(2*side+j)+nonce`. Each check stores a 32-bit link at half-record
offset 48 or 52. The proof reads both back through the half-chain
loads, including the case where the other link is updated. The half
flag at offset 56 is 131 on return. Writes are confined to the common
HASH area [`0x2000`, `0x2060`) and the first 70 records of this
owner's 8192-byte menu. The state saves, root links outside the menu,
and table remain available to the side loop.

The path has an allowance of 8, 16 or 24 compressions according to
which quarter checks need a chain call. The theorem `piece` exposes
the common bound of 24. [SignMenuRun2752](SignMenuRun2752.md) establishes
the caller's input conditions and supplies the common chain proof.
