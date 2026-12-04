import R3_MTFData
open Std.Internal SpectralReplay R3MTF
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace R3Barrier
abbrev Q := Rat
abbrev I := Q × Q
local instance : Min Q := ⟨fun a b => if a≤b then a else b⟩
local instance : Max Q := ⟨fun a b => if a≤b then b else a⟩
def natQ (n : Nat) : Q := mkRat (Int.ofNat n) 1
def ids := List.range 18
def degree (i : Nat) := (ids.filter (gr.adj i)).length
def mat (i j : Nat) : Int := (if i==j then Int.ofNat (degree i) else 0)+(if gr.adj i j then 1 else 0)
def degreeData : Bool := gr.valid && ids.all (fun i => 4≤degree i && degree i≤6 &&
  (List.range 4).all (fun k => quotient[cls[i]!]![k]! ==
  ((ids.filter (fun j => gr.adj i j && cls[j]! == k)).length + (if cls[i]! == k then degree i else 0)))) &&
  (ids.map degree).sum==96
def inertia (a : Q) : Option Nat := Id.run do
  let mut m := (ids.map (fun i => (ids.map fun j => (mkRat (mat i j) 1) - (if i==j then a else 0)).toArray)).toArray
  let mut neg := 0
  for i in ids do
    let pivot := m[i]![i]!
    if pivot==0 then return none
    if pivot<0 then neg := neg+1
    for j in List.range' (i+1) (17-i) do
      let x := m[j]![i]!/pivot
      for k in List.range' (i+1) (17-i) do
        m := m.modify j (fun row => row.set! k (row[k]!-x*m[i]![k]!))
  return some neg
def plus (a b : I) : I := (a.1+b.1,a.2+b.2)
def prod (a b : I) : I :=
  let p:=a.1*b.1; let q:=a.1*b.2; let r:=a.2*b.1; let s:=a.2*b.2
  (min (min p q) (min r s),max (max p q) (max r s))
def horner (x : I) (cs : List Q) : I := cs.foldl (fun u c => plus (prod u x) (c,c)) (0,0)
def enclosure : I := (171183757/100000000,171183758/100000000)
def cofactor : List (List Q) := [[-2,12],[-4,28],[-2,32,-124],[-1,22,-152,332]]
def boxes : Array I := #[(-655/10000,-652/10000),(-1613/10000,-1610/10000),(5719/10000,5722/10000),(-10002/10000,-9998/10000)]
def quartic (x : I) := horner x [1,-26,232,-812,832]
def profile : Bool := Id.run do
  let c := horner enclosure cofactor[3]!
  if c.1≤0 then return false
  for i in List.range 4 do
    let z := horner enclosure cofactor[i]!
    let v := prod (-z.2,-z.1) (1/c.2,1/c.1)
    if !(boxes[i]!.1≤v.1 && v.2≤boxes[i]!.2) then return false
  return (quartic (enclosure.1,enclosure.1)).1*(quartic (enclosure.2,enclosure.2)).1<0
def clip (x : Q) := max (-1) (min 1 x)
def iabs (a : I) : I := (max 0 (max a.1 (-a.2)),max (-a.1) a.2)
def bound (a b : Nat) : Bool := Id.run do
  let t : I := (natQ a/8,natQ b/8)
  let g := boxes.map fun z => let v:=prod z t; (clip v.1,clip v.2)
  let m := iabs (prod (1/18,1/18) (ids.foldl (fun s i => plus s g[cls[i]!]!) (0,0)))
  let mut e : I := (0,0)
  for i in ids do
    for j in List.range' (i+1) (17-i) do
      if gr.adj i j then e := plus e (prod g[cls[i]!]! g[cls[j]!]!)
  return 8*27/1000*(1+m.2)*(1+m.2) < 2*(48/324)+2*e.1/324+4*(48/324)*m.1
def intervals : Bool := partition8.head? == some 0 && partition8.getLast? == some 256 &&
  (partition8.zip partition8.tail!).all fun (a,b) => a<b && bound a b
def shores : List Q := (List.range 4).flatMap fun k => [false,true].filterMap fun pos => Id.run do
  let sites := ids.filter fun i => cls[i]!≥k
  let bs := sites.filter fun i => (cls[i]! == 2)==pos
  let s:=sites.length; let b:=bs.length
  if 2*b<s || b==0 then return none
  let e := (bs.map fun i => (bs.filter fun j => i<j && gr.adj i j).length).sum
  let c := (bs.map fun i => (ids.filter fun j => cls[j]!<k && gr.adj i j).length).sum
  let h:Q := natQ s/(2*natQ b)
  let r:Q := natQ (18-s)/18
  return some (49/2000*r*r+h*h*natQ e/324+h*natQ c/324)
theorem admissibleGraph : degreeData=true := by decide
theorem leastIsolated : inertia enclosure.1=some 0 ∧ inertia enclosure.2=some 1 := by native_decide
theorem modeBounds : profile=true := by decide
theorem everyScaleCell : intervals=true ∧ boxes.all (fun z => 32*(min (max z.1 (-z.1)) (max z.2 (-z.2))) ≥ 1)=true := by native_decide
theorem allShores : shores=[3/98,12389/364500,647/13500,107/3375] ∧ shores.all (fun v => (27/1000:Q)<v)=true := by decide
#print axioms leastIsolated
#print axioms everyScaleCell
end R3Barrier
