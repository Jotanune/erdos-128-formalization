import R3_RepairData
open SpectralReplay R3MTF R3RepairData R3Barrier
namespace R3Repair
def applyM (v : Array Int) := (ids.map fun i => (ids.map fun j => mat i j*v[j]!).sum).toArray
def kill (j : Nat) : Bool := Id.run do
  let mut v := Array.replicate 18 (0:Int)
  for c in squareFree do
    v := (applyM v).modify j (·+c)
  return v.all (· == 0)
def rootRange (lo : Int) := (Box.ratio lo 10000000000,Box.ratio (lo+1) 10000000000)
def polyRange (p : List Int) (x : Box) := p.foldl (fun u c => (u.mul x).add (Box.whole c)) z
def crossing (lo : Int) : Bool :=
  let (l,h) := rootRange lo
  ((polyRange squareFree l).mul (polyRange squareFree h)).hi<0
def spectralColumn (lo : Int) (j pivot : Nat) : Option Vec := do
  let (l,h) := rootRange lo
  let x : Box := ⟨l.lo,h.hi⟩
  let co := squareFree.tail!.dropLast.foldl (fun (u : List Box) c =>
          ((u.head!.mul x).add (Box.whole c)) :: u) [one]
  let mut p := (Array.replicate 18 (0:Int)).set! j 1
  let mut v := Array.replicate 18 z
  for c in co do
    v := makeV 18 (fun i => (v[i]!).add (c.mul (Box.whole p[i]!)))
    p := applyM p
  let a := v[pivot]!
  guard a.avoidZero
  return v.map (fun b => b.div a)
def signs : Option (List Bool) := do
  let a ← spectralColumn lower0 17 16
  let b ← spectralColumn lower1 1 9
  let g := makeV 18 fun i => a[i]!.sub b[i]!
  guard (g.all fun v => (v.lo*100000>3180*unitScale || v.hi*100000 < -3180*unitScale))
  return g.toList.map (fun v => 0<v.lo)
def inside (mask : Nat) :=
  (ids.map fun i => (ids.filter fun j => i<j && mask.testBit i && mask.testBit j && gr.adj i j).length).sum
def checkSign : Bool := Id.run do
  let some ss := signs | return false
  let m := ids.foldl (fun m i => if ss[i]! then m ||| (1 <<< i) else m) 0
  return (ss.filter id).length==9 && inside m+inside (262143-m)==12
def cheap : Nat → Nat → Nat → Nat → Bool
  | 0,left,_,e => left != 0 || 5≤e
  | i+1,left,b,e => if 5≤e || i+1<left then true else
    if left==0 then false else
      cheap i left b e && cheap i (left-1) (b ||| (1 <<< i))
        (e+(ids.filter (fun j => b.testBit j && gr.adj i j)).length)
theorem minimalPolyData : ids.all kill=true ∧ crossing lower0=true ∧ crossing lower1=true := by native_decide
theorem secondIsolated : inertia ((Std.Internal.mkRat lower1 10000000000))=some 1 ∧
  inertia (Std.Internal.mkRat (lower1+1) 10000000000)=some 3 := by native_decide
theorem twoModeBudget : checkSign=true := by native_decide
theorem flexibleWitness : halfMask.testBit 16=true ∧ halfMask.testBit 17=true ∧
  (ids.filter halfMask.testBit).length=9 ∧ inside halfMask=5 ∧ cheap 18 9 0 0=true := by native_decide
#print axioms twoModeBudget
#print axioms flexibleWitness
end R3Repair
