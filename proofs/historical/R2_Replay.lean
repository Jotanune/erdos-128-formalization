import IntervalReplay
namespace R2Replay
open SpectralReplay
structure Data where
  graph : Graph
  med : Nat
def degrees (g : Graph) := (List.range g.units.size).toArray.map fun i =>
  (List.range g.units.size).foldl (fun s j => if g.adj i j then s+g.units[j]! else s) 0
def spread (d : Data) (deg : Array Nat) := (List.range deg.size).foldl (fun s i =>
  s+d.graph.units[i]!*(max deg[i]! d.med-min deg[i]! d.med)) 0
def admissible (d : Data) (deg : Array Nat) :=
  let w := d.graph.units
  let side := fun (p : Nat → Bool) => (List.range deg.size).foldl (fun s i => if p deg[i]! then s+w[i]! else s) 0
  d.graph.valid && 2*side (· < d.med) ≤ w.toList.sum && 2*side (· > d.med) ≤ w.toList.sum

/-- h is in mass coordinates. Subtracting the last degree leaves the form on the tangent unchanged. -/
def dir (d : Data) (deg : Array Nat) (L : Nat) (U : Array Nat) (p : Proposal) : Option Vec := do
  let n := U.size
  guard (n≥2)
  let diff := fun (i : Nat) => (Int.ofNat deg[U[i]!]! - Int.ofNat deg[U[n-1]!]!)
  let A := makeM n fun i j =>
    let a := if d.graph.adj U[i]! U[j]! then one else z
    if L==0 then a else a.sub (Box.ratio (2*diff i*diff j) L)
  if A.all (fun r => r.all (· == z)) || n==2 then
    return makeV n fun i => if i==0 then one else if i==1 then one.neg else z
  let dim := n-1
  guard (p.trial.size==dim && p.alpha>p.lam)
  let W := d.graph.W
  let w := U.map fun i => get W i
  guard (w.all (fun a => a.lo>0 && a.hi≤unitScale))
  let invD := w.map Box.inv
  let K := makeM dim fun i j => ((atM A i j).sub (atM A (n-1) j)).sub (atM A i (n-1))
  let B := makeM dim fun i j => (if i==j then get invD i else z).add (get invD (n-1))
  guard (oneNegative (makeM dim fun i j => (atM K i j).sub ((Box.raw p.alpha).mul (atM B i j))))
  let v := p.trial.map Box.raw
  let v := v.push (sumV v).neg
  let Av := A.map (fun r => dots r v)
  let center := (dots w Av).div (sumV w)
  let F := makeV n fun i => ((get w i).mul ((get Av i).sub center)).sub ((Box.raw p.lam).mul (get v i))
  let N := (List.range n).foldl (fun (t : Int) i =>
    let a := (get F i).mag
    t+Box.ceilRatio (a*a*unitScale) (get w i).lo) 0
  let root : Int := rootBound N 0 1024 11
  guard (N≥0 && root*root≥N)
  let err := Box.ceilRatio (root*unitScale) (p.alpha-p.lam)
  guard (v.any fun a => a.mag>err)
  return v.map fun a => ⟨a.lo-err,a.hi+err⟩

def val (d : Data) (deg : Array Nat) (L : Nat) (f : Vec) : Box := Id.run do
  let w := d.graph.W
  let N := d.graph.units.toList.sum
  let half := Box.ratio 1 2
  let v := makeV f.size (fun i => (get f i).sub ((get w i).mul half))
  let y := dots v (deg.map fun a => Box.ratio (Int.ofNat a - Int.ofNat d.med) N)
  let base := (d.graph.E f).sub (y.mul half)
  if L==0 then return base
  return base.sub ((y.mul y).div (Box.ratio L (N*N)))
def energyNumer (g : Graph) (x : Array Nat) :=
  (List.range x.size).foldl (fun s i => (List.range i).foldl
    (fun t j => if g.adj i j then t+x[i]!*x[j]! else t) s) 0

def minLeaf (g : Graph) (st : State) : Option Nat := do
  guard (st.active.size==1)
  let N := g.units.toList.sum
  let x := (List.range g.units.size).toArray.map fun i => if st.high[i]! then 2*g.units[i]! else 0
  let rem := N-x.toList.sum
  guard (x.toList.sum≤N && rem≤2*g.units[st.active[0]!]!)
  let x := x.set! st.active[0]! rem
  let xc := (List.range x.size).toArray.map fun i => 2*g.units[i]!-x[i]!
  return min (energyNumer g x) (energyNumer g xc)

def greedy (d : Data) (ps : List Proposal) (num den : Nat) : Bool := Id.run do
  let g := d.graph; let deg := degrees g; let L := spread d deg
  if !admissible d deg then return false
  let mut st := initial g
  for p in ps do
    let some h := dir d deg L st.active p | return false
    let some a := endpoint g st h p.plus | return false
    let some b := endpoint g st (h.map Box.neg) p.minus | return false
    let va := val d deg L a.f; let vb := val d deg L b.f
    -- At the centre the endpoints are complementary, hence P values agree.
    if st.active.size != g.units.size then
      if !(if p.choosePlus then va.hi<vb.lo else vb.hi<va.lo) then return false
    st := if p.choosePlus then a else b
  let some e := minLeaf g st | return false
  return den>0 && 50*num>den && e*den==4*g.units.toList.sum^2*num

def mask (U : Array Nat) := U.foldl (fun m i => m ||| (1 <<< i)) 0
def bank (d : Data) (ps : List (Nat × Proposal)) : Option (Array Vec) := do
  let g := d.graph; let deg := degrees g; let L := spread d deg
  guard (admissible d deg)
  let mut dirs := Array.replicate (1 <<< g.units.size) #[]
  for (m,p) in ps do
    let U := ((List.range g.units.size).filter (fun i => m.testBit i)).toArray
    let h ← dir d deg L U p
    dirs := dirs.set! m h
  return dirs

def clockAt (g : Graph) (st : State) (h : Vec) (hit : Nat) := Id.run do
  let j := st.active.toList.idxOf hit
  let v := get h j; let x := get st.f hit
  return (if v.lo>0 then (get g.W hit).sub x else x.neg).div v

def scale : Int := 1000000000000
/-- Each child lower bound is rounded down. The sign of their difference determines the worse probability endpoint. -/
def tree (g : Graph) (dirs : Array Vec) (bits : Array Nat) (st : State) (idx : Nat) : Nat → Option Int
  | 0 => do
    let e ← minLeaf g st
    return (Int.ofNat e*scale)/(4*(Int.ofNat g.units.toList.sum)^2)
  | fuel+1 => do
    let h := dirs[mask st.active]!
    guard (h.size==st.active.size)
    let k := (bits[idx/64]! >>> ((idx%64)*8))%256
    let i := k%16; let j := k/16
    let neg := h.map Box.neg
    let a ← endpoint g st h i
    let b ← endpoint g st neg j
    let ta := clockAt g st h i
    let tb := clockAt g st neg j
    let p := tb.div (ta.add tb)
    guard (ta.lo>0 && tb.lo>0 && p.lo≥0 && p.hi≤unitScale)
    let l ← tree g dirs bits a (2*idx+1) fuel
    let r ← tree g dirs bits b (2*idx+2) fuel
    let prob := if l≥r then (p.lo*scale)/unitScale else Box.ceilRatio (p.hi*scale) unitScale
    return (l*prob+r*(scale-prob))/scale
end R2Replay