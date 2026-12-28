import Init

namespace WarmMenuFields2752
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000

structure Fields where
  a : Nat
  b : Nat
  c : Nat
  e : Nat

def top (s : Nat) := if s < 10 then 8 else 7

def levels (s : Nat) : List Nat :=
  if s < 4 then [254,126,62,30,14,6,2]
  else if s < 10 then [510,254,126,62,30,14,6,2]
  else [508,252,124,60,28,12,4]

def widths (s : Nat) (far : Bool) (j : Nat) : List Nat :=
  let lo := if far then 512 else 0
  let hi := if far then 768 else 512
  let half := 512 >>> j
  let loss := 1 <<< (9-top s)
  let size := if s < 4 then (if j = 0 then 0 else 2^j) else 2^j/2+1
  (List.range size).map fun x =>
    min hi ((2*x+1)*half) - max lo ((2*x-1)*half) - loss

def atDepth (s : Nat) (far : Bool) (v j : Nat) : Fields :=
  let count := ((widths s far j).filter (fun x => x == v)).length
  if count = 0 then ⟨0,0,0,0⟩ else
  let t := s+25
  let edge := (512 >>> j) - (1 <<< (9-top s))
  let a := count <<< 10
  let b := if s < 4 then
      (1 <<< j)*(if far then 1 else if v = edge then 2 else 1)
    else 1 <<< (10+j-min (44-t) (if v = edge then 9 else 10))
  let age := t+j-29
  let w := if 32 < t ∧ 9 ≤ age then 1 <<< (11-max 9 (age-3)) else 0
  ⟨a,b,a*w,b*w⟩

def fields (s : Nat) (far : Bool) (v : Nat) : Fields :=
  (List.range (top s+1)).foldl (fun (p : Fields) j =>
    let t := atDepth s far v j
    ⟨p.a+t.a,p.b+t.b,p.c+t.c,p.e+t.e⟩) ⟨0,0,0,0⟩

def mass (f : Fields) := max f.a (194*f.b) + f.b + max f.c (194*f.e) + f.e

def radix (s : Nat) := if s < 8 then 2^19 else 2^21

def masses (s : Nat) (far : Bool) :=
  (levels s).reverse.map fun v => mass (fields s far v)

def complete (s : Nat) (far : Bool) :=
  (List.range (top s+1)).all fun j =>
    (widths s far j).all fun x => x == 0 || (levels s).contains x

def valid (s : Nat) (far : Bool) :=
  complete s far &&
    ((levels s).all fun v =>
      let f := fields s far v
      decide (0 < v ∧ v ≤ 512 ∧ v%2 = 0 ∧ 0 < f.a ∧ mass f < radix s)) &&
    decide ((masses s far).sum ≤ radix s)

def slots : List (Nat × Bool) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true),
   (5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false)]

theorem checked : (slots.all fun x => valid x.1 x.2) = true := by decide +kernel

theorem valid_of_mem {s : Nat} {far : Bool} (h : (s,far) ∈ slots) :
    valid s far = true := by
  exact List.all_eq_true.mp checked (s,far) h

def advance (B : Nat) (state : Nat × Bool) (m : Nat) : Nat × Bool :=
  let k := state.1
  let u := (k*B+(B-m)-1)/(B-m)
  (u,state.2 && decide (k ≤ u ∧ k*B+u*m ≤ u*B))

def charge (s : Nat) (far : Bool) (state : Nat × Bool) :=
  (masses s far).foldl (advance (radix s)) state

def front (owner : Nat) : Nat × Bool :=
  let core := [7,6,5].foldl (fun z s =>
    if owner+4 < s then charge s false z else z) (1024,true)
  let x := charge owner false core
  let y := charge owner true core
  let B := radix owner
  let u := x.1 + (1026*y.1+B-1)/B
  (u,x.2 && y.2 && decide (x.1 ≤ u ∧ x.1*B+y.1*1026 ≤ u*B))

def rear := [11,10,9,8].foldl (fun z s => charge s false z) (1024,true)

theorem budget : ([0,1,2,3].map front, rear) =
    ([(9816,true),(5582,true),(3173,true),(1803,true)], (7956,true)) :=
  by decide +kernel

end WarmMenuFields2752
