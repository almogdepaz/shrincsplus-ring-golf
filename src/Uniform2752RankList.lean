import Uniform2752Draw

/-! Evaluate a rank as a list of digits. Each scan reuses its packed
counts for every possible sum. The original fallback handles widths
whose whole box does not fit, and no rank bound is needed. -/
namespace Uniform2752.Rank
open Uniform2753.CountScreen
set_option autoImplicit false

variable {m n : ℕ}

private def counts (w : Digits n) : Option ℕ :=
  if (∏ i, w i) < radix then some (packed 0 w w) else none

private def atSum (w : Digits n) (c : Option ℕ) (s : ℕ) :=
  match c with
  | some p => coeff p s
  | none => (words w s).card

private theorem atSum_counts (w : Digits n) (s : ℕ) :
    atSum w (counts w) s = ways w s := by
  unfold counts ways
  split <;> rfl

def halfList : {n : ℕ} → Digits n → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | _+1, w, s, r =>
    let t := Fin.tail w
    let c := counts t
    let p := seek (fun d => if d ≤ s then atSum t c (s-d) else 0) (w 0) r
    p.1 :: halfList t (s-p.1) p.2

theorem halfList_eq (w : Digits n) (s r : ℕ) : halfList w s r = List.ofFn (half w s r) := by
  induction n generalizing s r with
  | zero => simp [halfList]
  | succ n ih =>
    rw [halfList, half, List.ofFn_succ]
    simp only [atSum_counts, Fin.cons_zero, Fin.cons_succ, ih]
    rfl

def splitList (w : Digits (m+n)) (s r : ℕ) : List ℕ :=
  let u := left w
  let v := right w
  let a := counts u
  let b := counts v
  let p := seek (fun t => atSum u a t * atSum v b (s-t)) (s+1) r
  let c := atSum v b (s-p.1)
  halfList u p.1 (p.2/c) ++ halfList v (s-p.1) (p.2%c)

theorem splitList_eq (w : Digits (m+n)) (s r : ℕ) :
    splitList w s r = List.ofFn (split w s r) := by
  simp only [splitList, split, atSum_counts, halfList_eq, List.ofFn_fin_append]
  rfl

private def listAt {k : ℕ} (h : m+n = k) (w : Digits k) (s r : ℕ) : List ℕ := by
  subst k
  exact splitList w s r

private theorem listAt_eq {k : ℕ} (h : m+n = k) (w : Digits k) (s r : ℕ) :
    listAt h w s r = List.ofFn (decoderAt h w s r) := by
  subst k
  exact splitList_eq w s r

/-- Evaluate both halves once, with the extra digit on the left. -/
def decodeList (w : Digits n) (s r : ℕ) :=
  listAt (m := (n+1)/2) (n := n/2) (by omega) w s r

theorem decodeList_eq (w : Digits n) (s r : ℕ) :
    decodeList w s r = List.ofFn (decode w s r) :=
  listAt_eq (m := (n+1)/2) (n := n/2) (by omega) w s r

end Uniform2752.Rank

namespace Uniform2752.CountScreen.Draw
set_option autoImplicit false

/-- The same carry, index and word, with the whole word in a list. -/
def decodeList (l : ℕ) (x : BitVec 144) : Option (Entry l) :=
  let qr := divide l x
  if qr.1 < BitVec.ofNat 64 (Uniform2753.CountScreen.Rates.hits * newCT l) then
    let c := ((qr.1 % BitVec.ofNat 64 (newCT l)).setWidth 16).toNat
    let i := (qr.2.setWidth 112).toNat
    let xs := Rank.decodeList (layer l).widths (layer l).target i
    some ⟨c, i, fun j => xs.getD j.val 0⟩
  else none

private theorem word_eq (l i : ℕ) :
    (fun j : Fin ((layer l).plain + 9) =>
      (Rank.decodeList (layer l).widths (layer l).target i).getD j.val 0) = unrank (layer l) i := by
  funext j
  rw [Rank.decodeList_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

theorem decodeList_eq (l : ℕ) (x : BitVec 144) : decodeList l x = decode l x := by
  simp only [decodeList, decode, word_eq]

end Uniform2752.CountScreen.Draw
