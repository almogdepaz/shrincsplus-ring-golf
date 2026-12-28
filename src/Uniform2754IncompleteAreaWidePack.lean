import Uniform2754IncompleteSideWideHits
/-!
Packed area layer counts over all distances (the computable part).

At level `j` the area fee of `Uniform2754IncompleteAreaFee` reads, for each layer `i`, the follow
mass `layerMass (11+i-j) (intervalStart y (j,x) i) (L·2^i)` and the end count `endCount`.  For the
endpoint `e = (2x+1)·2^(10-j)` and the stop `y = e+d` the interval start is
`-2^(11-j+i) - 2^i·d - 1024`, which does not depend on `x`, so one packed vector holds these counts
for every distance `d < n` at once.  `areaMass` and `areaEnds` are those vectors, built from the
residues of `SideWideResidue` with the span `2^(11-j+i) mod 2049` and the quotient
`2^(11-j+i) / 2049`; `areaBank` sums them against the coefficients `I j i` and `E j i`.
`bankEq` in `Uniform2754IncompleteAreaWideCounts` proves that the digit `d` of `areaBank` is
`areaUnits L h (e+d) (j,x) I E`.
-/
namespace Uniform2754.SideEval.Wide

def areaSpan (j i : ℕ) := 2^(11-j+i) % 2049
def areaQuot (j i : ℕ) := 2^(11-j+i) / 2049

def areaStart (w n j i : ℕ) :=
  reduceW (ones w n) (residue w n i + ones w n*(2049-areaSpan j i))

def areaHits (w n L j i : ℕ) :=
  let o := ones w n
  let s := areaSpan j i
  let t := L*2^i+1
  let a := areaStart w n j i
  let v := sub0 o (t*o) a
  let u := sub0 o (a+s*o) (2049*o)
  (v-sub0 o v (s*o)) + (u-sub0 o u (t*o))

def areaMass (w n L j i : ℕ) :=
  (L*2^i+1)*areaQuot j i*ones w n + areaHits w n L j i

/-- Digitwise `[z < s]`. -/
def below (o z s : ℕ) :=
  let c := sub0 o (s*o) z
  c - sub0 o c o

def areaEnds (w n L j i : ℕ) :=
  let o := ones w n
  let s := areaSpan j i
  let a := areaStart w n j i
  2*areaQuot j i*o + below o (reduceW o (2049*o-a)) s +
    below o (reduceW o ((L*2^i+2049)*o-a)) s

def areaBank (w n L : ℕ) (I E : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => areaBank w n L I E j i +
      (areaMass w n L j i - areaEnds w n L j i)*I j i + areaEnds w n L j i*E j i

variable {w n : ℕ} {f : ℕ → ℕ}

theorem spanLt (j i : ℕ) : areaSpan j i < 2049 := Nat.mod_lt _ (by decide)

theorem startEq (hw : 17 ≤ w) (hn : n ≤ 2048) (j i : ℕ) :
    areaStart w n j i = vec w n (fun d => (phase d i + (2049-areaSpan j i)) % 2049) := by
  have hs := spanLt j i
  rw [areaStart,residueEq hw hn,mul_comm (ones w n),constEq hw,plus,reduceMod hw]
  intro d _
  unfold phase
  omega

theorem startLt (d i s : ℕ) : (phase d i + (2049-s)) % 2049 < 2049 := Nat.mod_lt _ (by decide)

theorem partsGen (hw : 17 ≤ w) (hf : ∀ i < n, f i < 2049)
    (s t : ℕ) (hs : s ≤ 2048) (ht : t ≤ 2049) :
    let o := ones w n
    let a := vec w n f
    let v := sub0 o (t*o) a
    let u := sub0 o (a+s*o) (2049*o)
    (v-sub0 o v (s*o)) + (u-sub0 o u (t*o)) =
      vec w n (fun d => min (t-f d) s + min t (f d+s-2049)) := by
  have small (d) (hd : d < n) := (hf d hd).trans (by decide : 2049 < 65536)
  have st (d) (hd : d < n) : f d + s < 65536 := by have := hf d hd; omega
  dsimp only
  simp only [constEq hw,plus]
  rw [sub0Eq hw (fun _ _ => by omega) small,sub0Eq hw st (fun _ _ => by decide),
    clipEq hw (fun _ _ => by omega) (fun _ _ => by omega),
    clipEq hw (fun d hd => by have := hf d hd; omega) (fun _ _ => by omega),plus]
  exact same fun _ _ => by omega

theorem hitsGen (hw : 17 ≤ w) (hn : n ≤ 2048) {L : ℕ} (j i : ℕ) (hl : L*2^i ≤ 2048) :
    areaHits w n L j i = vec w n (fun d =>
      let a := (phase d i + (2049-areaSpan j i)) % 2049
      min (L*2^i+1-a) (areaSpan j i) + min (L*2^i+1) (a+areaSpan j i-2049)) := by
  have hs := spanLt j i
  unfold areaHits
  rw [startEq hw hn]
  exact partsGen hw (fun d _ => startLt d i _) _ _ (by omega) (by omega)

theorem belowEq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 2049) {s : ℕ} (hs : s < 2049) :
    below (ones w n) (vec w n f) s = vec w n (fun d => if f d < s then 1 else 0) := by
  unfold below
  dsimp only
  rw [constEq hw,sub0Eq hw (fun _ _ => by omega) (fun d hd => (hf d hd).trans (by decide))]
  have o1 : ones w n = vec w n (fun _ => 1) := by
    rw [←constEq hw 1,one_mul]
  conv_lhs => arg 2; arg 3; rw [o1]
  rw [clipEq hw (fun _ _ => by omega) (fun _ _ => by decide)]
  exact same fun d _ => by split <;> omega

theorem endsVec (hw : 17 ≤ w) (hn : n ≤ 2048) {L : ℕ} (j i : ℕ) (hl : L*2^i ≤ 2048) :
    areaEnds w n L j i = vec w n (fun d =>
      let a := (phase d i + (2049-areaSpan j i)) % 2049
      2*areaQuot j i + (if (2049-a) % 2049 < areaSpan j i then 1 else 0) +
        (if (L*2^i+2049-a) % 2049 < areaSpan j i then 1 else 0)) := by
  have hs := spanLt j i
  have lt (d : ℕ) := startLt d i (areaSpan j i)
  unfold areaEnds
  dsimp only
  rw [startEq hw hn,constEq hw 2049,minus (fun d _ => by have := lt d; omega),
    reduceMod hw (fun d _ => by omega),constEq hw (L*2^i+2049),
    minus (fun d _ => by have := lt d; omega),reduceMod hw (fun d _ => by omega),
    belowEq hw (fun _ _ => Nat.mod_lt _ (by decide)) hs,
    belowEq hw (fun _ _ => Nat.mod_lt _ (by decide)) hs,constEq hw,plus,plus]

#print axioms hitsGen
#print axioms endsVec
end Uniform2754.SideEval.Wide

