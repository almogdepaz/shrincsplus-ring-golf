# Calling the top tree from the 2,752-byte signer

[SignEntry2752.lean](../src/SignEntry2752.lean) checks the first six
instructions of [the signer](SignerImage2752Run.md) against
`Alias29.U2752.Signer.image`. The theorems below are in
`Alias29.U2752.Signer.Entry`.

For every secret key and message, `initial` specializes the contest loader
to `images2752`. The PC starts at `0x1000` and x2 points at the embedded
data at `0xff6000`. The four instructions in `start` take four ordinary
cycles and enter HT3 at `0x5808`. The `Invocation` result records

- x1 equal to the return PC `0x1010` and x2 equal to the persistent state base `0x18d0`,
- tree index zero in x11 and zero in every register except x1 and x2,
- the entire memory unchanged, including the four key words at 0, 8, 16, 24
  and the four message words at 48, 56, 64, 72,
- every embedded byte and the zero words outside the input buffers below
  the data base.

The dispatch lemmas start with any state at the return PC. Their costs
exclude the HT3 execution itself.

| Return value in x10 | Theorem | Destination | Additional ordinary cycles | Additional compressions |
|---|---|---|---:|---:|
| nonzero | `selected` | `save_top` at `0x1018` | 1 | 0 |
| zero | `miss` | shared reject at `0x136c` | 2 | 0 |
| zero | `failure` | failure including the HALT at `0x1374` | 5 | 0 |

The first two paths change only the PC. The five cycles in the last row
include the two in the preceding row. The exact interpreter result holds
with at least five instructions of fuel. The `reject` segment also bounds
shorter prefixes.

`startup` composes these steps into a [paid path](../src/PaidSignPaths.lean).
The caller supplies a bounded HT3 path from `Invocation` to the return PC,
a continuation from `0x1018` on a nonzero return, and a bound on their
combined compression allowances. The selected-pair facts required by the
continuation are needed only on that return. Instantiating the final
predicate with `Scan.Live` and the budget with the setup tariff gives the
startup part of [Scan.LocalPaths](../src/SignGateCost.lean). The tree body,
the saved-pair invariant and the continuation to the scan remain separate
obligations.
