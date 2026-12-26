# HT3 twin scan and insertion exit

[TopTwinsCode](../src/TopTwinsCode.lean) checks the same 17 instruction
words at keygen PC `0x15b4` and signing PC `0x5c74`. These start at
`twins` in [the HT3 generator](../generators/ht3_image_2752.py) and
end immediately before `full`.

[TopTwins](../src/TopTwins.lean) proves
`Alias29.U2752.TopTwins.Layout.run`. Apply it with `keygen` or
`signer` and the corresponding starting PC. The caller supplies the
aligned frame pointer x4 and aligned first entry x16, with the
frame's first doubleword below the list. Exactly `n` old entries of
32 bytes each separate x16 from x8, and the fresh 32-byte entry at
x8 must fit in memory.

[The loop](../src/TopTwinsScan.lean) compares both 64-bit words of
each old entry with x13 and x15. The caller establishes that these
registers hold the value just stored at x8. A match sets x26 and
writes 1 to the upper half of the doubleword at offset 24 in the
first matching entry and the fresh entry. [The store proof](../src/TopTwinsProbe.lean)
preserves the low half holding the label. On a miss, x26 and all
entries remain unchanged.

[The exit code](../src/TopTwinsSave.lean) preserves START and sets
END to x8 + 32. Only x16, x19 and x26 may change. The whole segment
takes at most `7*n + 8` ordinary instructions and the same number of
cycles. The table counts only the suffix starting at `saved`.

| x7 | Destination | Keygen PC | Signing PC | Suffix cycles |
|---|---|---|---|---|
| 0 | resume | `0x13c4` | `0x5a84` | 3 |
| 1 | seek | `0x137c` | `0x5a3c` | 5 |
| other | use | `0x16a0` | `0x5d60` | 6 |

The result stops at these labels. It leaves the preceding entry
construction and the continuation of the tree traversal to the caller.
