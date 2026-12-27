# Indexed decoding of 2,752-byte signatures

[Wire.unpackDirect](../src/Wire2752Direct.lean) reads the typed fields of
a signature from its two strips. `Wire.unpackDirect_eq` proves equality to
[Wire.unpack](../src/Wire2752Sig.lean) for all four profiles and every
2,752-byte input. This includes rejection when the high strip is at or
above the profile's product of radices.

The indexed decoder is useful when evaluating Lean code that reads late
marks or path entries. For example, `(Wire.unpackDirect k b).map fun w =>
(w.marks 130).val` uses descriptor 132 directly. Reading that mark does
not require applying a chain of dependent function constructors to its
index. The layout prefix still determines the two offsets.

## Why the fields agree

The [field reader](../src/Wire2752Read.lean) recovers the entry at a
given index of `Wire.fields s` from `Wire.pack s`. The proof applies that
result to the scalar entries and to each of four contiguous ranges.

| Field indices | Contents |
| --- | --- |
| 0, 1 | Salt and guard |
| 2–132 | 131 marks |
| 133 | Last tip |
| 134–137 | Four leaf nonces |
| 138, 139 | Ring nonce and top |
| 140–143 | Four leaf records |
| 144–179 | 36 path entries |

At each index the packed value is already within its declared bound,
so the reduction used to construct its `Fin` value has no effect. The
codec's two characterizations of `some` and `none` then extend the proof
from packed records to arbitrary input bytes. The wire layout and the
RV64 image are unchanged.
