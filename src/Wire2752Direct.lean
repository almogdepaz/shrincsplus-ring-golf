import Wire2752Read

/-! Read each component of a typed signature directly from its two
strips. The value of a late mark does not depend on evaluating any of
the earlier marks. The parser still rejects the entire unused range. -/
namespace Alias29.U2752.Wire
open ShrincsGolf Verifier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 25000

namespace Direct

private def get (k : Fin 4) (b : Bytes 2752) (i : Nat) {r : Nat} (pos : 0 < r) : Fin r :=
  let v := readField (layout k) (b.toNat % 256^2549) (b.toNat / 256^2549) i
  ⟨v % r, Nat.mod_lt _ pos⟩

private theorem nonces : ∀ j : Fin 4, 0 < leafNonceR j := by decide
private theorem leaves : ∀ j : Fin 4, 0 < 2^(leafW j) * leafH j := by decide
private theorem paths : ∀ k : Fin 4, ∀ j : Fin 36, 0 < 2^104 * pathRadix (pathMod k j) := by
  decide +kernel

private def read (k : Fin 4) (b : Bytes 2752) : Sig2752 k where
  salt := get k b 0 (by decide)
  guard := get k b 1 (by decide)
  marks j := get k b (2 + j.val) (by decide)
  lastTip := get k b 133 (by decide)
  leafNonce j := get k b (134 + j.val) (nonces j)
  ringNonce := get k b 138 (by decide)
  top := get k b 139 (by decide)
  leaf j := get k b (140 + j.val) (leaves j)
  path j := get k b (144 + j.val) (paths k j)

variable {k : Fin 4} (s : Sig2752 k)

private theorem one {i r : Nat} {p : 0 < r} (hi : i < 180) (v : Fin r)
    (e : (fields s).getD i 0 = v.val) : get k (pack s) i p = v := by
  apply Fin.ext
  change readField _ _ _ _ % r = _
  rw [read_pack k s hi, e, Nat.mod_eq_of_lt v.isLt]

private theorem block {i n : Nat} {r : Fin n → Nat} {p : ∀ j, 0 < r j}
    (hn : i + n ≤ 180) (v : ∀ j, Fin (r j))
    (e : ((fields s).drop i).take n = List.ofFn (fun j => (v j).val)) :
    (fun j => get k (pack s) (i + j.val) (p j)) = v := by
  funext j
  apply one s (by omega)
  have eq := congrArg (fun xs => xs[j.val]?) e
  change (((fields s).drop i).take n)[j.val]? = (List.ofFn (fun l => (v l).val))[j.val]? at eq
  rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop, List.getElem?_ofFn, dif_pos j.isLt] at eq
  rw [List.getD_eq_getElem?_getD, eq]
  rfl

private theorem read_pack_eq : read k (pack s) = s := by
  unfold read
  change _ = Sig2752.mk s.salt s.guard s.marks s.lastTip s.leafNonce s.ringNonce s.top s.leaf s.path
  congr 1
  · exact one s (by decide) s.salt rfl
  · exact one s (by decide) s.guard rfl
  · exact block s (i := 2) (by decide) s.marks rfl
  · exact one s (by decide) s.lastTip rfl
  · exact block s (i := 134) (by decide) s.leafNonce rfl
  · exact one s (by decide) s.ringNonce rfl
  · exact one s (by decide) s.top rfl
  · exact block s (i := 140) (by decide) s.leaf rfl
  · exact block s (i := 144) (by decide) s.path rfl

end Direct

/-- A field-indexed implementation of the wire decoder. -/
def unpackDirect (k : Fin 4) (b : Bytes 2752) : Option (Sig2752 k) :=
  if 256^2549 * highProduct k ≤ b.toNat then none else some (Direct.read k b)

theorem unpackDirect_eq (k : Fin 4) (b : Bytes 2752) :
    unpackDirect k b = unpack k b := by
  unfold unpackDirect
  split
  · exact ((unpack_eq_none_iff k b).mpr ‹_›).symm
  · cases e : unpack k b with
    | none => exact False.elim (‹¬_› ((unpack_eq_none_iff k b).mp e))
    | some s =>
      rw [← (unpack_eq_some_iff k b s).mp e, Direct.read_pack_eq]

end Alias29.U2752.Wire
