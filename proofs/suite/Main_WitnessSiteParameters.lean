import Main_ForestArithmeticIntervals

namespace SparseHalfSuite.OneSite
abbrev I := ForestArithmetic.QInterval
def pt := ForestArithmetic.QInterval.point
local instance (n : ℕ) : OfNat I n := ⟨pt n⟩
local instance : Add I := ⟨ForestArithmetic.QInterval.add⟩
local instance : Neg I := ⟨ForestArithmetic.QInterval.neg⟩
local instance : Sub I := ⟨ForestArithmetic.QInterval.sub⟩
local instance : Mul I := ⟨ForestArithmetic.QInterval.mul⟩
local instance : Div I := ⟨fun a b => a.mul b.invPositive⟩
def sqi (a : I) : I := ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo*a.lo) (a.hi*a.hi),
  max (a.lo*a.lo) (a.hi*a.hi)⟩

def target : ℚ := 489/20000
def cap : ℚ := 919/2500
def psi (x : ℚ) : ℚ := x*(1/2-x)/2

structure Domain where
  x : I
  z : I
  cost : I
  L : I
  band : I
deriving Repr

structure Params where
  x : I
  y : I
  xy : I
  p : I
  q : I
  h : I
  j : I
  i : I
  L : I
  mu : I
  r : I
  s : I
  sig : I
  t : I
  C : I
  dmax : I
  rest : ℚ
  useU : Bool
  flo : ℚ
  kap : ℚ
deriving Repr

/-- Box envelopes specialized to the three leaves, all in the upper root. -/
def params (b : Domain) : Params := Id.run do
  let T := pt target
  let x := b.x
  let y := 1-x
  let xy : I := ⟨x.lo*(1-x.lo),x.hi*(1-x.hi)⟩
  let p := pt (1/2)/y
  let q := 1-p
  let h := x/y
  let jlo := 4*T*sqi y
  let top (v : ℚ) := min (2/47) (2/47+psi v-target)
  let interp (z a c : ℚ) := (1-z)*a+z*c
  let j₀ : I := ⟨min (interp b.z.lo jlo.lo (top x.hi)) (interp b.z.hi jlo.lo (top x.hi)),
    max (interp b.z.lo jlo.hi (top x.lo)) (interp b.z.hi jlo.hi (top x.lo))⟩
  let lower (j : I) := max (max b.cost.lo (1/25)) (max j.lo (target+j.lo-psi x.lo))
  let i₀ : I := ⟨lower j₀,min b.cost.hi (3197/20000-xy.lo*b.L.lo)⟩
  let mu₀ := j₀/sqi y
  let k := 4*target
  let m := max mu₀.lo (min mu₀.hi ((1+3*k)/(2*(3+4*k))))
  let j : I := if -(3+4*k)*m*m+(1+3*k)*m-k < 0 then ⟨max j₀.lo (target/h.hi),j₀.hi⟩ else j₀
  let mu := j/sqi y
  let r := 2*mu
  let s := (j-T)/(sqi y*q)
  let sig := (j*(1-2*q)-T)/(sqi y*q)
  let il := max i₀.lo (lower j)
  let Llo := max b.L.lo (r.lo/h.hi)
  let Lhi := min b.L.hi (min ((3197/20000-il)/xy.lo) ((cap/y.lo-r.lo)/h.lo))
  let L : I := ⟨Llo,if 0<s.lo then min Lhi ((1+sig.hi/(if 0≤sig.hi then s.lo else s.hi))/2) else Lhi⟩
  let i : I := ⟨il,min i₀.hi (3197/20000-xy.lo*L.lo)⟩
  let t := (T-i+j)/(sqi y*q)
  let C := (h*L+(j-T)/sqi y-t)/p
  let dmax := pt (cap/2)/y
  let rest : ℚ := if 0<s.lo then max (1-cap/y.lo) (r.lo/(2*s.hi)) else 0
  let useU := decide (0<s.lo ∧ q.hi<rest)
  return ⟨x,y,xy,p,q,h,j,i,L,mu,r,s,sig,t,C,dmax,rest,useU,
    if useU then 1-q.hi/rest else 0, if useU then q.hi/rest else 0⟩

structure Site where
  d : ℚ
  W : ℚ
  mass : ℚ
  dcell : I
  wcell : I
  low : Bool
  outside : Bool
  hinge : List Bool
  dindex : Nat
  rampCell : I
  rightPiece : Bool
deriving Repr

def ramps : List (ℚ × ℚ) := [(1/2,1/100),(51/100,1/100),(52/100,1/100),
  (54/100,1/100),(57/100,2/100),(61/100,1/25),(2/3,1/30)]

def cellFor (a : Params) (v : Site) : I × I := Id.run do
  let dl := a.dmax.hi*v.dindex/6
  let dh := a.dmax.hi*(v.dindex+1)/6
  let da := if v.low then dl else max dl a.q.lo
  let db := if v.low then min dh a.q.hi else dh
  let w : I := if v.low then ⟨max 0 (a.q.lo-db),max 0 (a.q.hi-da)⟩ else pt 0
  let tail := a.C*w-pt (4*target)*sqi w
  let wl := max (max v.rampCell.lo (da/a.h.hi)) (max (2*target/a.x.hi) ((4*target-a.y.hi*db)/a.x.hi))
  let wh := min v.rampCell.hi ((cap-a.y.lo*da)/a.x.lo)
  let wh := if 0<da then min wh ((a.h.hi-a.t.lo+tail.hi/(if 0≤tail.hi then da else db))/a.h.lo) else wh
  return (⟨da,db⟩,if v.rightPiece then ⟨max wl (1-103/200),wh⟩ else ⟨wl,min wh (1-103/200)⟩)

end SparseHalfSuite.OneSite

#print axioms SparseHalfSuite.OneSite.params
#print axioms SparseHalfSuite.OneSite.cellFor
