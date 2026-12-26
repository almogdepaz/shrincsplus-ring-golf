# Saving the two selected HT3 subtrees

[SignSaveTop.lean](../src/SignSaveTop.lean) proves the copy in step 1 of
[signer startup](SignerImage2752Run.md#execution). The theorem
`Alias29.U2752.Signer.SaveTop.run_from_tree` starts at PC `0x1018`, after
the successful return branch, and reaches PC `0x107c`, the first load for
token arithmetic. Its `Steps` trace takes exactly 14,382 instructions and
14,382 cycles on `Signer.image`.

The source addresses come from registers x17 and x18 at heap indices 2
and 3. For an internal index `i`, the low and high 32-bit halves of the
doubleword at offset 16 give the addresses at `2*i` and `2*i+1`. The data
premise is that each address reached this way at indices 2 through 823 is
8-byte aligned, at least `0x80000`, with room for 24 bytes in guest memory.
The tree routine must supply these bounds. The alternative theorem `run`
takes an explicit address map with these bounds and the pointer equations.

The destination record at `0x50000 + 32*i` receives the original first
two doublewords. At indices 2 through 411 its third doubleword holds the
two child addresses in the copied heap. At indices 412 through 823 this
doubleword keeps the original leaf metadata, including the nonce.
`Done.pair` gives the four saved doublewords for the token calls. The
copy preserves memory outside `[0x50040, 0x56700)` and registers outside
x3–x7, x10 and x11. It exits with x3 equal to `0x50000` and x4 equal to
824.

[SignSaveTopCode.lean](../src/SignSaveTopCode.lean) checks the 25
instruction words against the image.
[SignSaveTopStep.lean](../src/SignSaveTopStep.lean) proves one visit,
including the access checks and both branches. After the four setup
instructions the loop executes 410 internal visits of 21 cycles each and
412 leaf visits of 14 cycles each. At cursor `i`, completed records have
indices below `i`, and slots from `i` through `min (2*i) 824 - 1` still
hold their source pointers. This invariant requires no initial contents
in the destination area. The tree construction and token arithmetic fall
outside this trace.
