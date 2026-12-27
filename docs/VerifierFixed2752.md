# Fixed-field loop in the 2,752-byte verifier

[FixedLoop.fromInput](../src/VerifierFixed2752.lean) executes the
[verification image](VerifierImage2752.md) from the loader through all
143 fixed fields. It stops at PC 6192, before the path dispatch.
Its only precondition on the verification input and the hash function is
`good (Locate.answer h input)`. [Locate.rejected](VerifierPosition2752.md)
handles failure of that test. The result applies even to malformed
signature bytes and permits any remaining execution fuel.

## Output records

For signature integer `z`, let `L = z % 256^2549` and `H = z / 256^2549`.
Let `r`, `p` and `w` be the radix, low bit position and width of
[fixed descriptor](VerifierDescriptors2752.md) number `i`, counting
from zero. Write `S(i)` for the product of the preceding `i` radices.
Slot `i` corresponds to wire field `i + 1` because the salt is separate.

`Done.records` gives all 143 records in the final memory. The first
three little-endian words at `0x2000 + 32*i` represent the value of
[Wire.descRead](../src/Wire2752Read.lean)

```
(L / 2^p) % 2^w + 2^w * ((H / S(i)) % r)
```

The fourth word is zero. Division rounds down.

[Cursor.step](../src/VerifierFixedStep.lean) uses the actual
[division](VerifierDivide2752.md), [read and stores](VerifierExtract2752.md)
and loop branch at each index. The dividend advances from `H / S(i)` to
`H / S(i+1)`, and both descriptor and output pointers advance by 32.
The last branch falls through to PC 6192. [walk](../src/VerifierFixedLoop.lean)
iterates this step for any prefix, keeping every earlier slot. From the
start of the high-strip copy at PC 5856, only the records in
`[0x2000, 0x31e0)` and scratch in `[0x6000, 0x60cc)` can change.

## Handoff to path dispatch

`Done.path` takes the [ring-digit state](VerifierRing2752.md) and
`Done` supplied by `fromInput`. It gives PC 6192, x12 at `0xfe9d20`,
the selected profile `k` at address 4392, the descriptor tables,
the signature buffer and the active dividend
`H / Wire.highStart (Wire.layout k) 144`. At most 19 limbs are active.
Register x26 is zero exactly when this dividend is zero. The typed inputs,
decoder tables and image data are preserved. Dispatch, the 36 path
records and the final residual check are separate steps.

## Upper bounds to PC 6192

| Entry | Theorem | Instructions | Cycles | HASH |
| --- | --- | ---: | ---: | ---: |
| First division at 5936 | `run` | 51,880 | 82,480 | 0 |
| Copy at 5856 | `fromUnpack` | 52,910 | 83,510 | 0 |
| Verification loader | `fromInput` | 53,312 | 84,200 | 1 |

`segment` also gives the bound from PC 5856 as a verification segment.
Each loop step has exact costs. With `m+1` active limbs, the division
uses four instructions plus nine per limb and the trim, and four
cycles plus fifteen per limb and the trim. Extraction, combine and
branch add `Extract.tailCost p w` to both counters.

[Within.advance](../src/VerifierFixedCost.lean) compares each prefix
against the largest possible high strip, `2^1624 - 1`. A smaller
dividend can trim one iteration earlier and spend two extra cycles
and instructions on that branch. The proof allows this difference
only while the actual span is shorter and the reference division
did not trim. The next division saves at least one limb's work.
The reference division trims on the last iteration, so no extra
allowance remains at exit. `total` evaluates that reference run in
the kernel.
