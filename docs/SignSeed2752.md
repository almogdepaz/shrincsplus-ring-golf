# The 2,752-byte signer's seed call

[SignSeed2752.lean](../src/SignSeed2752.lean) covers the path in
[signer startup](SignerImage2752Run.md#execution) from the exit of the
narrow row loop to the first entry at `resume`. It checks the
[seed and setup instructions](../src/SaltBlockExample.lean) and the
two following stores against [Signer.image](../src/SignImage2752.lean).

`Alias29.U2752.Signer.Scan.Seed.piece` takes a state at PC `0x1154`
with x2 equal to `0x18d0`. The words at 0, 8, 48, 56, 64 and 72 must
agree with the signing entry state. For any fixed hash function, the
result gives a one-compression `PaidSign.Piece` with postcondition
`Seed.Ready`. The corresponding `Seed.execute` equation charges 159 cycles
for 30 instructions, with arbitrary fuel remaining at `0x11cc`.

| PC | Action | Cycles |
|---|---|---:|
| `0x1154` | Assemble the tag-2 request with two key words, four message words and padding | 19 |
| `0x11a0` | HASH the one-block query `SaltWire.seed entry` | 130 |
| `0x11a4` | Load the low 92 bits, set tag 3, clear x18 and store the seed limbs | 10 |

At `0x11cc`, x8 and the word at `0x18e0` hold the low 64 bits of
the answer. x9 and the word at `0x18e8` hold the next 28 bits with
zero high bits. All four answer words remain readable at 4160, 4168,
4176 and 4184. Outside the request and reply buffers at bytes
4096 through 4191, only the two saved seed words can change.

`Ready.counters`, `Ready.tokens`, `Ready.table`, `Ready.bitmap` and
`Ready.limits` carry the corresponding startup facts forward when
supplied at `0x1154`. Given the coordinate limits there, `Ready.saved`
also supplies the message, seed and limits for
[the retry invariant](../src/SignHistoryRetry.lean). Establishing the
inputs to this segment and executing the
[resume path](../src/SignRejectRetry.lean) are separate steps.
