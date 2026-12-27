# Verifier ring records and the first guard call

The results in `Alias29.U2752.Verifier.Forward` start at PC 6496 in
the [2,752-byte verifier](VerifierImage2752.md). They require no
assumptions on registers, table contents or decoded fields at that PC.
[Forward.from_last](../src/VerifierForward2752.lean) also starts from
the [last path division](VerifierPathDivide2752.md) given its entry
conditions and a dividend below 33,536.

## Forward pass

[VerifierForwardCode](../src/VerifierForwardCode.lean) checks the
instruction slices in the verifier. The first 23 instructions load
the quarter nonce from `0x3120` into the high 32 bits of x30, prepare
the HASH ports and header, and read the route at 4360 and 4368.

[VerifierForwardStore](../src/VerifierForwardStore.lean) follows both
unsigned comparisons. The next route bit selects one of two children.
The code doubles the current position, adds the bit and toggles the
low bit for the sibling. Each index at least 2,049 is reduced by one
subtraction. Each iteration costs 19 instructions plus one for each
subtraction.

[walk](../src/VerifierForwardRows.lean) covers every prefix up to all
46 rows. Row `i` occupies the word at `5184 + 8*i`. It stores the two
indices as halfwords, then the direction bit, cap byte at
`0xfe8116 + i` and digit byte at `5120 + i`. The eighth byte retains
its old value. Outside these rows only the words at 4096 and 4112
change before guard entry.

## Guard

[to_guard](../src/VerifierForward2752.lean) backs up to row 45, loads
the unpacked guard from 8192, 8200 and 8208, sets the sibling pointer
to 9664 and jumps over the pair code. All unpacked records remain intact.

| From PC | To PC | Instructions | Cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| 6496 | 6588 | 23 | 23 | 0 |
| 6588 | 6672 | 874–966 | 874–966 | 0 |
| 6672 | 6928 | 21 | 21 | 0 |
| 6928 | 6992 | 15–16 | 15–16 | 0 |
| 6992 | 6996 | 1 | 130 | 1 |

[Guard.call](../src/VerifierGuardCall.lean) checks the decrement and
radix choice. The initial serial uses the digit at 5166 plus 13.
The first call uses that digit plus 12, so x3 becomes 135 precisely
when the digit is 22. Otherwise x3 remains 131. `firstWords` gives
all eight request words in terms of the state at PC 6496.

`first_call` executes this one-block HASH for an arbitrary fixed
answer function and any remaining fuel. `Call.answer` gives PC 6996,
the four little-endian reply words at 4160, 4168, 4176 and 4184, and
preservation outside the packet and reply buffers. The total from PC
6496 through the call is 934–1,027 instructions and 1,063–1,156 cycles.
The caller must still connect the unpacked records and route to the
intended inputs. Processing the reply and the rest of the ring lie
beyond this segment.
