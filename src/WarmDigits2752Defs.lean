/-! Statement and proofs; built by the lead before landing.

New module (`WarmDigits2752` of `docs/reduction/WarmRouting2752.md`), definitions only, no Mathlib:
digits, cuts and digit masks of a natural number at stride `b`. The specification is in
`WarmDigits2752`. -/
set_option autoImplicit false

namespace WarmDigits2752

/-- Digit `i` of `w` at stride `b`. -/
def digit (w b i : Nat) : Nat := (w >>> (b * i)) % (1 <<< b)

/-- The low `k` digits of `w` at stride `b`. -/
def cut (w b k : Nat) : Nat := w % (1 <<< (b * k))

/-- All ones on the digits `t < k` with `sel t`, zero elsewhere. -/
def mask (sel : Nat → Bool) (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => mask sel b k + (if sel k then 2 ^ b - 1 else 0) * 2 ^ (b * k)

end WarmDigits2752
