import Main_WitnessSiteParameters

namespace SparseHalfSuite.OneSite
local instance (n : ℕ) : OfNat I n := ⟨pt n⟩
local instance : Add I := ⟨ForestArithmetic.QInterval.add⟩
local instance : Neg I := ⟨ForestArithmetic.QInterval.neg⟩
local instance : Sub I := ⟨ForestArithmetic.QInterval.sub⟩
local instance : Mul I := ⟨ForestArithmetic.QInterval.mul⟩
local instance : Div I := ⟨fun a b => a.mul b.invPositive⟩

abbrev Poly := List I
def poly (c d w dd dw ww dww : I := 0) : Poly := [c,d,w,dd,dw,ww,dww]
def addp (a b : Poly) : Poly := List.zipWith (·+·) a b
def sc (k : I) (a : Poly) : Poly := a.map (k*·)
def plus3 (a b c : Poly) : Poly := addp (addp a b) c
def monomials (v : Site) : List ℚ := [1,v.d,v.W,v.d*v.d,v.d*v.W,v.W*v.W,v.d*v.W*v.W]
def upperValue (row : Poly) (v : Site) : ℚ := (List.zipWith (fun h z => h.hi*z) row (monomials v)).sum

def oddClip (w t e : ℚ) : ℚ := min e (max 0 (w-t))-min e (max 0 (1-t-w))

def rampRow (a : I) (r : ℚ × ℚ) : Poly := Id.run do
  let l := a.lo
  let h := a.hi
  let t := r.1
  let e := r.2
  let sl := (oddClip h t e-oddClip l t e)/(h-l)
  let d (w : ℚ) := oddClip w t e-sl*w
  let points := [t,t+e,1-t,1-t-e].filter fun w => decide (l<w ∧ w<h)
  let off := (h::points).foldl (fun u w => min u (d w)) (d l)
  return poly (d := pt (-off)) (dw := pt (-sl))

def buyPair (a : Params) (rest : Bool) (l h : I) : List Poly := Id.run do
  let e : I := if rest then 1 else 0
  let ju := poly a.mu (-(1-e))
  let edge := addp (poly (l*h*a.mu)) (sc (l*(l-h)) ju)
  let f := if rest then l else h
  return [addp (poly ((a.j-pt target)/sqi a.y) (-f)) edge,
    addp (poly ((a.i-a.j-pt target)/sqi a.y) (w := a.h*f)) edge]

def purchases (b : Domain) (a : Params) (s : Site) : List Poly :=
  ([0,1/2,1] : List ℚ).flatMap fun t =>
    let l := pt t*a.q
    let r := pt (1-t)*a.q
    (if a.q.hi≤b.band.lo ∧ 0<b.band.lo then buyPair a s.outside (l+r/b.band) l else []) ++
    (if a.q.hi≤1-b.band.hi ∧ b.band.hi<1 then buyPair a s.outside l (l+r/(1-b.band)) else [])

def rows (b : Domain) (a : Params) (v : Site) : List Poly := Id.run do
  let T := pt target
  let k := pt (1/2)-a.x
  let B := T/sqi a.y
  let delta := a.t-a.h*a.L
  let rest : I := if v.outside then 1 else 0
  let zq := if v.low then poly a.q (-1) else poly
  let zq₂ := if v.low then poly (sqi a.q) (-2*a.q) (dd := 1) else poly
  let tail := addp (sc a.C zq) (sc (-4*T) zq₂)
  let dev := poly (-(sqi a.r)) (2*a.r) (dd := -1)
  let g := addp (plus3 (poly (a.r*a.sig)) dev (sc (a.s-8*T*a.p) zq)) (sc (-4*T) zq₂)
  let ju := poly a.mu (-(1-rest))
  let J := poly a.mu (dw := -1)
  let first := [poly (-a.r) 1,poly a.r (-1),poly (-a.L) (w := 1),poly a.L (w := -1),g,ju,
    addp (poly (d := -a.t) (dw := a.h)) tail]
  let extra := if a.useU then
    [addp (poly (a.s*rest-a.mu)) (sc (pt (-a.flo)) ju),
     addp (poly (-a.t*rest) (w := a.h*rest)) (sc (pt a.kap) ju)] else []
  let arg := poly (((1-a.L)*delta-a.h*sqi a.L)/a.q) (ww := a.h/a.q)
  let k₀ := max 0 (min (a.mu-a.dmax*a.q).lo (delta/a.q).lo)
  let slopes := ([0,1/10,1/5,3/10,2/5] : List ℚ).map fun f =>
    let th := a.s.hi*f
    (a.q.lo+B.lo*a.s.hi/(a.s.hi-th)^2, -B.lo*th^2/(a.s.hi-th)^2)
  let tangents := slopes.map (fun (l,t) => plus3 J (sc (pt (-l)) arg) (poly (pt (-t))))
  let flat := slopes.map (fun (l,t) => addp J (poly (pt (-l*k₀-t))))
  let qrow := addp (poly (pt (163/500)*a.q)) (sc (-1) arg)
  let xr := if 2/5 ≤ a.x.lo then [addp (poly (2*a.r*a.sig)) dev] else []
  let cc := a.xy*a.L
  let floors := [poly (-4*T) a.y a.x,poly (pt (-2*target*cap)/sqi a.x) (w := pt (cap+2*target)/a.x) (ww := -1),
    poly (cc-2*T*a.x),poly (cc+2*(a.i-a.j)-4*T*a.x),poly (cc+2*a.j-4*T*a.y)]
  let hinges := (List.range 9).zipWith (fun (n : Nat) (bit : Bool) =>
    let t : I := pt (n/8)
    let zz := poly ((1-t)*(T-a.j)+t*(T-a.i+a.j)) ((1-t)*k*a.y) (-t*k*a.x)
    addp (poly (pt (163/500)*k*k*k/a.y)) (sc (if bit then -1 else -a.q) zz)) v.hinge
  return first ++ extra ++ tangents ++ flat ++ [qrow] ++ xr ++ floors ++
    [poly (rest-pt b.band.lo),poly (pt b.band.hi-rest)] ++ purchases b a v ++ hinges ++
    ramps.map (rampRow v.rampCell) ++ [poly (pt ((if v.rightPiece then 0 else 1)-121/856))]

end SparseHalfSuite.OneSite

#print axioms SparseHalfSuite.OneSite.rows
#print axioms SparseHalfSuite.OneSite.upperValue
