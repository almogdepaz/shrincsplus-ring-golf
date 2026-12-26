# From 180 signer fields to the exact wire bytes

[SignPackCodec](../src/SignPackCodec.lean) connects the signer's actual
packer call and successful HALT to the existing
[signature codec](../src/Wire2752Sig.lean). The theorem
`Alias29.U2752.Signer.PackCodec.execute` starts on the official signer
image at `0x74a4` with x2 equal to `0x18d0`.

For any profile `k : Fin 4` and signature `sig : Wire.Sig2752 k`, the
entry memory has two requirements.

1. The word at `0x1900` contains `k.val`.
2. Reading the 180 unsigned 192-bit triples in order from `0x70000`
   gives `Wire.fields sig`. Each triple is little-endian and occupies
   24 bytes.

For every hash function and every instruction budget of at least
80,441, the execution succeeds, takes at most 80,441 cycles, and
uses zero HASH calls. The buffer at address 80 has the following
properties in the final state `t`.

```lean
readBuffer t 80 2752 = Wire.pack sig
Wire.unpack k (readBuffer t 80 2752) = some sig
```

The typed fields supply the arithmetic bounds used by
[the valid-input execution proof](SignPackValid.md). The
[wire correspondence](SignPackWire.md) identifies the computed
buffer with `Wire.pack sig`. The parser equality uses the Lean
codec's round-trip theorem. Running the guest verifier and
establishing the signer's upstream construction of the 180 fields
are separate tasks.
