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
