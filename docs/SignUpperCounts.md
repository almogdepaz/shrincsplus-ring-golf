# Signer count tables at the paid offer

`SignUpperCounts` and `SignUpperStartup` connect the selected signer's
startup loops to the upper offer gates. All theorem names below are
relative to `Alias29.U2752.Signer`.

## Tables produced by startup

Each ordinary word is at `base + 512 + 8192*n + 8*j` for a length
`0 ≤ n ≤ 11` and sum `j`. The bounds include the last initialized word.

| Base | Width | Sums | Layers and target sums |
| --- | ---: | ---: | --- |
| `0x10000` | 43 | 0–397 | HT1 (396), HT3 (397) |
| `0x28000` | 54 | 0–435 | HT0 (435), HT2 (434) |

HT3 uses an extra 11-digit left row at `0x27200 + 8*j`, for sums
0–397. Only its first digit has width 42. The narrowing loop removes
the contribution with first digit 42 from the ordinary width-43 row.
The 42 zero words before the length-10 row handle sums below 42.
`UpperDecode.from_rows` uses the startup and narrowing results to
identify every adjusted word with the split decoder's left count,
by expanding the count according to its first digit.

## Admission, gate and retries

`Scan.allCounts.from_rows` packages the initialized words in the
scan memory invariant. `Scan.CountCell` names exactly the words
required for this projection. All lie in `[0x10000,0x40000)`.
`Scan.Live.lower` recovers the HT0 invariant. `Scan.Live.upper`
and `Scan.Paying.upper` supply the requested upper table at a
scan or admitted visit, respectively.

`Scan.Chosen.execute_allCounts` starts at the selected return
resumed at `0x1018`, keeps the saved tree records 2–823, and reaches
the first live scan with all counts. The bounds are 55,507 instructions,
55,654 cycles and one seed HASH. `Scan.Live.failed_allCounts` transports
the invariant across a retry given the failure site, budget and index
facts, and the frame on retry words, history bitmaps and count words.

`Scan.Paying.gate` requires the post-HASH PC, `x12 = 0x4040`, and a
frame for `x2` and count words from admission to that PC. It proves the
actual gate steps and supplies the split pointers, rank bound and
corresponding table on a match. A miss returns with `x10 = 0`. The
gate takes at most 76 cycles, or 73 on a miss.

`Scan.Chosen.cost_allCounts` instantiates the existing paid-only
compression bound with this invariant. The top tree execution,
its budget, the unit skip fee and the paid visit proof remain premises.
