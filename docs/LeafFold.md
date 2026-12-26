# HT3 absorbing chains on both deployed images

The last nine chains of each HT3 leaf use two earlier endpoints as
additional inputs. The public generator names the loading routine
[`_fold`](../generators/ht3_image_2752.py). The proofs below are in
`Alias29.U2752.LeafMark.Fold` and build on the
[mark, header and endpoint proofs](LeafMark.md).

## Selecting a pair

[LeafFoldCode](../src/LeafFoldCode.lean) checks all 55 instruction
words between the absorbing branch and the HASH header on both images.
[LeafFoldRoute](../src/LeafFoldRoute.lean) proves each possible selector
path, including the wraparound subtraction used to detect special rounds.
[LeafFoldSchedule](../src/LeafFoldSchedule.lean) checks the result for
all 378 choices of chain and step against
[the verifier's pair order](../src/VerificationFoldPairs.lean).
For chain `13+i` at step `k` the slot is
`(layer 3).schedule i (41-k)`. Its first endpoint is always earlier
than the current chain. The same holds for the second endpoint whenever
it is loaded.

[LeafFoldLoad](../src/LeafFoldLoad.lean) proves both operand paths.
The left endpoint's two low doublewords go to offsets 32 and 40 of
the HASH packet. When the left index is 12, the code stores zeros at
offsets 48 and 56 and keeps the right operand out of the high-bit mask.
Every other case loads the following endpoint into those slots.
The original x15 is combined with the left and right high words shifted
by one and two bits. The selector and loads together take at most
45 instructions and 51 cycles, with memory writes confined to
`[0x2020, 0x2040)`. See [select_pair](../src/LeafFoldSelect.lean).

## Complete chain runs

[LeafFoldRun](../src/LeafFoldRun.lean) proves `run` for every absorbing
chain in both images. From the first mark with the `Ready` registers
and a leaf index below 412, any fixed hash function gives 42 one-block
calls, the final mark and a three-word endpoint. The equality holds
for every amount of following interpreter fuel. The frame preserves
prior endpoints and all memory outside the packet, answer scratch,
current endpoint and signer mark regions. The code reads the supplied
array contents. A caller identifying the result with a particular
tree still needs the prior endpoints, the initial node and the address
word from the polynomial routine.

[LeafFoldCost](../src/LeafFoldCost.lean) gives the exact prices from
mark zero through the endpoint branch. Each signer row adds 215
single-cycle instructions to keygen for 43 retained marks.

| Chain | Keygen instructions | Keygen ordinary cycles |
|---|---:|---:|
| 13–16 | 2,452 | 2,791 |
| 17 | 2,656 | 2,989 |
| 18 | 2,650 | 2,983 |
| 19 | 2,771 | 3,101 |
| 20–21 | 2,765 | 3,095 |

[LeafFoldChains](../src/LeafFoldChains.lean) combines the plain and
absorbing cases in `LeafMark.chain_run`. The sum of these 22 local
prices per leaf is 35,535 instructions and 39,676 ordinary cycles for
keygen, or 40,260 instructions and 44,401 ordinary cycles for signing.
Both counts include 923 HASH instructions. Their 923 one-block
charges are additional to the ordinary cycles. These sums omit the
intervening polynomial setup and the three-endpoint export.
