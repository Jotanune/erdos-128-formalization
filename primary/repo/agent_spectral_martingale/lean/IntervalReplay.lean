import Init
namespace SpectralReplay

/-- All endpoints denote integers divided by 2^320. -/
def unitScale : Int := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000
structure Box where
  lo : Int
  hi : Int
  deriving Inhabited, Repr, BEq, DecidableEq

namespace Box
def raw (i : Int) : Box := ⟨i,i⟩
def whole (i : Int) := raw (i*unitScale)
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) := add a (neg b)
def mul (a b : Box) : Box :=
  let p := a.lo*b.lo; let q := a.lo*b.hi
  let r := a.hi*b.lo; let s := a.hi*b.hi
  ⟨(min (min p q) (min r s))/unitScale,-((-(max (max p q) (max r s)))/unitScale)⟩
def floorRatio (a b : Int) := if b<0 then (-a)/(-b) else a/b
def ceilRatio (a b : Int) := -(floorRatio (-a) b)
def ratio (a b : Int) : Box := ⟨floorRatio (a*unitScale) b,ceilRatio (a*unitScale) b⟩
/-- Each caller establishes that zero is outside the divisor. -/
def inv (a : Box) : Box :=
  ⟨floorRatio (unitScale*unitScale) a.hi,ceilRatio (unitScale*unitScale) a.lo⟩
def div (a b : Box) := mul a (inv b)
def mag (a : Box) := max (-a.lo) a.hi
def avoidZero (a : Box) := a.hi<0 || 0<a.lo
end Box

abbrev Vec := Array Box
abbrev Mat := Array Vec
def z := Box.whole 0
def one := Box.whole 1
def makeV (n : Nat) (f : Nat → Box) : Vec := ((List.range n).map f).toArray
def makeM (n : Nat) (f : Nat → Nat → Box) : Mat :=
  ((List.range n).map (fun i => makeV n (f i))).toArray
def get (a : Vec) (i : Nat) := a[i]?.getD z
def atM (a : Mat) (i j : Nat) := get (a[i]?.getD #[]) j
def sumV (a : Vec) := a.foldl Box.add z
def dots (a b : Vec) := sumV (makeV a.size fun i => (get a i).mul (get b i))

structure Graph where
  units : Array Nat
  rows : Array Nat   -- ordinary adjacency bitmasks, one per site

def Graph.adj (g : Graph) (i j : Nat) := (g.rows[i]?.getD 0).testBit j
def Graph.W (g : Graph) : Vec :=
  let n := g.units.toList.sum
  g.units.map fun (v : Nat) => Box.ratio (Int.ofNat v) n
def Graph.E (g : Graph) (f : Vec) : Box := Id.run do
  let mut val := z
  for i in (List.range g.units.size) do
    for j in (List.range' (i+1) (g.units.size-i-1)) do
      if g.adj i j then val := val.add ((get f i).mul (get f j))
  return val

structure State where
  f : Vec
  active : Array Nat
  high : Array Bool
  deriving Repr, BEq, DecidableEq

def initial (g : Graph) : State :=
  let n := g.units.toList.sum
  ⟨g.units.map (fun (v : Nat) => Box.ratio (Int.ofNat v) (2*n)), (List.range g.units.size).toArray,
   Array.replicate g.units.size false⟩

structure Proposal where
  alpha : Int    -- separator, scaled
  lam : Int      -- approximate eigenvalue, scaled
  trial : Array Int
  plus : Nat     -- original labels of the claimed limiting coordinates
  minus : Nat
  choosePlus : Bool

/-- Schur elimination without pivoting. If successful, the sign of every
pivot is strict throughout its interval. -/
def oneNegative (H : Mat) : Bool := Id.run do
  let mut H := H
  let mut negs := 0
  for j in (List.range H.size) do
    let pivot := atM H j j
    if !pivot.avoidZero then return false
    if pivot.hi < 0 then negs := negs+1
    let row := H[j]!
    for k in (List.range' (j+1) (H.size-j-1)) do
      let mut current := H[k]!
      let mult := (get current j).div pivot
      for l in (List.range' (j+1) (H.size-j-1)) do
        current := current.set! l ((get current l).sub (mult.mul (get row l)))
      H := H.set! k current
  return negs == 1

/-- Binary search for a power of two bounding the square root.
The final integer inequality is also checked by the caller. -/
def rootBound (N : Int) (lo hi : Nat) : Nat → Int
  | 0 => Int.ofNat (1 <<< hi)
  | fuel+1 =>
    let k := (lo+hi)/2
    let a := Int.ofNat (1 <<< k)
    if a*a ≥ N then rootBound N lo k fuel else rootBound N (k+1) hi fuel

/-- The arithmetic of the eigenspace enclosure is replayed from the untrusted
trial. Use the original weights restricted to the active sites. -/
def direction (g : Graph) (st : State) (m : Nat) (p : Proposal) : Option (Vec × Bool) := do
  let U := st.active
  let n := U.size
  guard (n≥2 && 1≤m && m≤4)
  let A := makeM n fun i j => if g.adj U[i]! U[j]! then one else z
  if A.all (fun r => r.all (fun v => v == z)) then
    return (makeV n (fun i => if i==0 then one else if i==1 then one.neg else z),true)
  if n==2 && m != 4 then return (#[one,one.neg],false)
  let full := m==4
  let dim := if full then n else n-1
  guard (p.trial.size==dim && p.alpha>p.lam)
  let W := g.W
  let w := U.map fun i => get W i
  let D := A.map (fun r => dots r w)
  let eps := Box.ratio 1 (10^10)
  let d := makeV n fun j =>
    let x := get st.f U[j]!; let v := get w j; let a := get D j
    if m==2 then x.mul (v.sub x)
    else if m==3 then v.mul ⟨max eps.lo a.lo,max eps.hi a.hi⟩ else v
  guard (d.all (fun a => a.lo>0 && a.hi≤unitScale))
  let invD := d.map Box.inv
  let K := makeM dim fun i j =>
    let a := atM A i j
    if full then if i==j then a.add ((get D i).div (get w i)) else a
    else (a.sub (atM A (n-1) j)).sub (atM A i (n-1))
  let B := makeM dim fun i j =>
    (if i==j then get invD i else z).add (if full then z else get invD (n-1))
  guard (oneNegative (makeM dim fun i j => (atM K i j).sub ((Box.raw p.alpha).mul (atM B i j))))
  let v := p.trial.map Box.raw
  let v := if full then v else v.push (sumV v).neg
  let Av := A.map fun row => dots row v
  let center := if full then z else (dots d Av).div (sumV d)
  let F := makeV n fun i =>
    ((((get d i).mul ((get Av i).sub center)).add
      (if full then (get D i).mul (get v i) else z)).sub ((Box.raw p.lam).mul (get v i)))
  -- N bounds S² times the squared dual residual, retaining 640-bit products.
  let N := (List.range n).foldl (fun (t : Int) i =>
    let a := (get F i).mag
    t+Box.ceilRatio (a*a*unitScale) (get d i).lo) 0
  let root : Int := rootBound N 0 1024 11
  guard (N≥0 && root*root≥N)
  let err := Box.ceilRatio (root*unitScale) (p.alpha-p.lam)
  guard (v.any fun a => a.mag>err)
  let hv := v.map fun a => (⟨a.lo-err,a.hi+err⟩ : Box)
  if full then
    let mu := (sumV hv).div (sumV w)
    return (makeV n (fun i => (get hv i).sub ((get w i).mul mu)),false)
  return (hv,false)

def endpoint (g : Graph) (st : State) (dir : Vec) (hit : Nat) : Option State := do
  let W := g.W
  let U := st.active
  let j := U.toList.idxOf hit
  guard (j<U.size)
  let v := get dir j
  guard v.avoidZero
  let high := v.lo>0
  let x := get st.f hit
  let t := (if high then (get W hit).sub x else x.neg).div v
  guard (t.lo>0)
  let mut f := st.f
  for k in (List.range U.size) do
    let i := U[k]!
    if i==hit then f := f.set! i (if high then get W i else z)
    else
      let y := (get f i).add (t.mul (get dir k))
      guard (0<y.lo && y.hi<(get W i).lo)
      f := f.set! i y
  return ⟨f,U.filter (· != hit),st.high.set! hit high⟩

def samePrice (g : Graph) (st : State) : Bool :=
  let value := fun i => (List.range g.units.size).foldl
    (fun s j => if st.high[j]! && g.adj i j then s+g.units[j]! else s) 0
  value st.active[0]! == value st.active[1]!

def advance (g : Graph) (st : State) (m : Nat) (p : Proposal) : Option State := do
  let (h,flat) ← direction g st m p
  let left ← endpoint g st h p.plus
  let right ← endpoint g st (h.map Box.neg) p.minus
  let a := g.E left.f
  let b := g.E right.f
  if p.choosePlus then
    guard (a.hi < b.lo || (flat && samePrice g st))
    return left
  else
    guard (b.hi < a.lo)
    return right

def terminal (g : Graph) (st : State) (num den : Nat) : Bool := Id.run do
  if st.active.size != 1 then return false
  let n := g.units.toList.sum
  let x := (List.range g.units.size).map (fun i => if st.high[i]! then 2*g.units[i]! else 0)
  let a := st.active[0]!
  if x.sum>n || n-x.sum>2*g.units[a]! then return false
  let x := x.toArray.set! a (n-x.sum)
  let mut E := 0
  for i in (List.range g.units.size) do
    for j in (List.range' (i+1) (g.units.size-i-1)) do
      if g.adj i j then E := E+x[i]!*x[j]!
  return den>0 && 50*num>den && E*den==4*n*n*num

def Graph.valid (g : Graph) : Bool :=
  let n := g.units.size
  let sites := List.range n
  g.rows.size == n && n>0 && g.units.all (· > 0) &&
    sites.all (fun i => !g.adj i i && g.rows[i]! < (1 <<< n) &&
      sites.all (fun j => g.adj i j == g.adj j i &&
        (!g.adj i j || g.rows[i]! &&& g.rows[j]! == 0)))

def walk (g : Graph) (m : Nat) (ps : List Proposal) (st : State) : Option State :=
  ps.foldlM (fun x p => advance g x m p) st

theorem walk_append (g : Graph) (m : Nat) (xs ys : List Proposal) (st : State) :
    walk g m (xs++ys) st = (walk g m xs st).bind (walk g m ys) := by
  unfold walk
  rw [List.foldlM_append]
  rfl

def checked (g : Graph) (m : Nat) (ps : List Proposal) (num den : Nat) : Bool :=
  g.valid && match walk g m ps (initial g) with
  | none => false
  | some st => terminal g st num den
theorem assemble (g : Graph) (m : Nat) (a b c d : List Proposal)
    (s1 s2 s3 s4 : State) (num den : Nat) (adm : g.valid=true)
    (h1 : walk g m a (initial g)=some s1) (h2 : walk g m b s1=some s2)
    (h3 : walk g m c s2=some s3) (h4 : walk g m d s3=some s4)
    (endOK : terminal g s4 num den=true) :
    checked g m (a++(b++(c++d))) num den=true := by
  simp only [checked, adm, walk_append, h1, h2, h3, h4, Option.bind_some, endOK]
  rfl
end SpectralReplay
