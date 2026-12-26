# Ordinary signer rows

`SignRingRows2752` proves the execution of the ordinary loop in
`generators/sign_image_2752.py` for the packed 2,752-byte signer.
The namespace is `Alias29.U2752.Signer.Scan.RingRows`.
`code_at` checks the 153 copied instructions and two final loop
instructions against `Signer.image`.

`run` takes an arbitrary fixed HASH answer function, entry PC
`0x6a8c`, and `Start d 45`. The height at 4376 must be 4, 5 or 6.
The required registers are x2 = `0x18d0`, x5 = 0, x8 = 5544,
x9 = 45, x10 = 4096, x11 = 64, x12 = 4160, x19 = `0xb8020`,
x20 = `0xa8000`, x23 = 2049 and x30 = 9664. All metadata words
and child values may be arbitrary.

The loop completes rows 45 through 2 and reaches `0x6cf8` with
`Start d 1`. In particular x19 points to the completed row in
`0xb8020` and `Start.short` gives the alignment and range for
copying its first `8 * 2^d` slots. `Frame` preserves every word
outside the HASH area [4096, 4192), path [8192, 9696), and row
buffers [`0xa8000`, `0xc8040`). The header at 4096 and zero-pad
slot at 4112 also retain their initial contents.

`Run.execute` gives the interpreter equation for every remaining
fuel amount, with an exact compression count and existential
instruction and cycle counts. `piece` exports a paid segment.
The call count `blocks s d 44` sums the following quantity over
rows j = 45 through 2.

```
min(2049, 2^(d+j+1)) * (1 + degree(s,j))
```

At row 45 a nonzero guard selects a seed call and 35 unary calls.
At each other row two child indices are reduced modulo 2049 and
a binary call precedes as many unary calls as specified by byte 5
of the packed word at 5184 + 8*j. These words are preserved.
Each call consumes one block. `commit` checks the three output
limbs stored per column. No semantic identification of the labels,
metadata construction or complete signer cost bound is claimed.
