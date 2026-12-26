# Initializing the 823 HT3 frames

The [shared tree routine](HypertreeImage2752.md) initializes its heap
between the port setup and the first `seek`. The two callers use the
same 128 instruction words from
[`_frames`](../generators/ht3_image_2752.py).

| Image | First instruction | Entry to seek | Theorem in `Alias29.U2752.HT3.Frames` |
|---|---|---|---|
| Keygen | `0x117c` | `0x137c` | `keygen` |
| Signer | `0x583c` | `0x5a3c` | `signer` |

[Both theorems](../src/HT3Frames2752.lean) take just the entry PC
equality. `Steps` gives ordinary execution with no HASH calls and at most
60,915 cycles. This bound counts seven setup instructions, at most
74 cycles per index, and six final instructions. It allows for the
four-cycle multiply on the leaf path. At the exit x4 and x6 point at
the root at `0x92040`, x7 and x26 are zero, x27 is 131 and x28 points at
the last frame at `0x9edc0`. x2, x3 and the HASH port registers survive.

[The row selector](../src/HT3FrameRows2752.lean) checks the code against
both images and proves the twelve SLTIU and BEQ cases. The modulus
comes from `Uniform2752.Top.row` for joins and is zero at a tip. The
list capacity comes from `Uniform2752.Top.cap`, except that the root
selects its children directly and gets zero list space.

[The stores](../src/HT3FrameInstall2752.lean) and
[their readback](../src/HT3FrameRead2752.lean) give the following
layout at index `j`, starting at `0x92000 + 64*j`. Let `p` be the list
cursor and `c` the capacity. The cursor starts at `0xc0000` and advances
by `72*c` bytes per frame.

| Byte offset | Value |
|---|---|
| 0, 4 | START and END both equal to `p` |
| 8, 12 | LIMIT equal to `p + 32*c`, then the modulus |
| 16, 20 | Left child pointer or zero for a tip, then the parent pointer |
| 24, 28 | STEP and CUR both zero |
| 32 | 64-bit header with kind 2 for joins and kind 1 for tips |
| 40 | Tip pointer into the 72-byte triples array in path order |
| 48, 52 | OUT and USED both equal to `p + 64*c` |
| 56 | STOP equal to `p + 68*c` |

`Heap.fieldAt` specifies the whole doubleword at every offset, including
the old halves preserved by partial writes. `Heap.outside` preserves
all memory outside `[0x92040, 0x9ee00)`. `Heap.readback` gives the
individual fields through 32-bit loads and the header through a
64-bit load. The run ends before the first instruction of `seek`.

## From frame installation to the first tip

[HT3Descent2752](../src/HT3Descent2752.lean) connects the initializer to
[seek](TopSeek2752.md) in both images. The only hypothesis of each
corollary is the starting PC.

| Theorem | Start | First tip | Cycle bound |
|---|---|---|---:|
| `keygen_firstTip` | `0x117c` | `0x1480` | 61,078 |
| `signer_firstTip` | `0x583c` | `0x5b40` | 61,078 |

After the root descends in 13 cycles, seek visits heap indices 2, 4, 8,
16, 32, 64, 128 and 256 in 18 cycles each. Frame readback shows that
END is below LIMIT, STEP and CUR are zero, and LEFT names the next
child in each case. At index 512 there is still room but LEFT is zero,
so six more cycles reach the tip handler. The 163 cycles after setup
leave memory unchanged. The final `First` predicate retains the heap
readback, x4, root, mode, saved count, radix, last frame and register
preservation outside the two routines' clobber lists.

These steps end before building the first tip packet. The result does
not require a precondition about the rest of memory or the HASH ports.
