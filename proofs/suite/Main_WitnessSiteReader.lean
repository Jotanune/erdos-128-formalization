import Main_WitnessSiteRows

namespace SparseHalfSuite.OneSite

def knots : List ℚ :=
  ([0,1,1/6,1/3,1/2,2/3,5/6] : List ℚ) ++ ramps.flatMap (fun (t,e) => [t,t+e,1-t,1-t-e])

/-- Consecutive distinct breakpoints, regardless of the order in which the ramps are listed. -/
def adjacent (lo hi : ℚ) : Bool :=
  knots.contains lo && knots.contains hi && decide (lo<hi) &&
    knots.all (fun z => decide (z≤lo ∨ hi≤z))

def cellValid (a : Params) (v : Site) : Bool :=
  let (d,w) := cellFor a v
  decide (d=v.dcell ∧ w=v.wcell ∧ v.dindex<6 ∧ v.hinge.length=9 ∧
    adjacent v.rampCell.lo v.rampCell.hi=true ∧ v.outside=decide (v.rampCell.hi≤1/2) ∧
    0≤d.lo ∧ d.lo≤v.d ∧ v.d≤d.hi ∧ 0≤w.lo ∧ w.lo≤v.W ∧ v.W≤w.hi ∧ w.hi≤1 ∧ 0<v.mass)

/-- The domain, law and row convention are shared by all three checks. -/
structure Law where
  domain : Domain
  sites : List Site
  nrows : Nat
  minimumSlack : ℚ
  reportedDemand : ℚ
  denominator : Nat
  /-- Entries are numerators in units of denominator squared. -/
  shipment : List (List Int)
deriving Repr

def positions (l : Law) : Nat := ((l.sites.map fun v => (v.d,v.W)).eraseDups).length

def lawOK (l : Law) : Bool :=
  let a := params l.domain
  decide (3/8≤l.domain.x.lo ∧ l.domain.x.hi≤1/2 ∧ l.domain.x.lo≤l.domain.x.hi ∧
    l.domain.z.lo≤l.domain.z.hi ∧ l.domain.cost.lo≤l.domain.cost.hi ∧ l.domain.L.lo≤l.domain.L.hi ∧
    0<l.domain.band.lo ∧ l.domain.band.lo≤l.domain.band.hi ∧ l.domain.band.hi<1 ∧
    (l.sites.map Site.mass).sum=1 ∧ (l.sites.map (fun v => v.mass*v.d)).sum=l.reportedDemand) &&
    l.sites.all (cellValid a)

def siteValues (b : Domain) (a : Params) (v : Site) : List ℚ :=
  (rows b a v).map fun row => v.mass*upperValue row v

/-- All named rows at their archived common ordering, averaged with the law probabilities. -/
def totals (l : Law) : List ℚ :=
  let a := params l.domain
  let values := l.sites.map (siteValues l.domain a)
  if values.all (fun r => r.length==l.nrows) then
    values.foldl (List.zipWith (·+·)) (List.replicate l.nrows 0)
  else []

def rowOK (l : Law) : Bool :=
  let vals := totals l
  vals.length==l.nrows && vals.all (fun x => decide (l.minimumSlack≤x)) &&
    vals.contains l.minimumSlack && decide (0≤l.minimumSlack)

def units (D : Nat) (x : ℚ) : Int := x.num*(D/x.den : Nat)
def integralAt (D : Nat) (x : ℚ) : Bool := D%x.den==0
def demands (l : Law) : List Int := l.sites.map fun v => units l.denominator v.mass * units l.denominator v.d
def capacities (l : Law) : List (List Int) := l.sites.map fun u => l.sites.map fun v =>
  if u.W+v.W≤1 then units l.denominator u.mass * units l.denominator v.mass else 0
def addVector (n : Nat) (table : List (List Int)) : List Int :=
  table.foldl (List.zipWith (·+·)) (List.replicate n 0)

def flowOK (l : Law) : Bool :=
  let n := l.sites.length
  let req := demands l
  let capTable := capacities l
  let f := l.shipment
  decide (0<l.denominator) &&
    l.sites.all (fun v => integralAt l.denominator v.mass && integralAt l.denominator v.d) &&
    f.length==n && f.all (fun r => r.length==n) &&
    (f.map List.sum)==req && addVector n f==req &&
    (List.zipWith (fun row caps => (List.zipWith (fun q c => decide (0≤q ∧ q≤c)) row caps).all id) f capTable).all id

/-- The mask encodes exactly the chosen left vertices; the right vertices are minimized independently. -/
def cutSlack (d : List Int) (caps : List (List Int)) (mask : Nat) : Int :=
  let picked := (List.zip (List.range d.length) (List.zip d caps)).filter fun pair => mask.testBit pair.1
  let available := addVector d.length (picked.map fun p => p.2.2)
  (List.zipWith min d available).sum-(picked.map fun p => p.2.1).sum

def transportCuts (l : Law) : List Int :=
  let d := demands l
  let c := capacities l
  (List.range (2^l.sites.length)).map (cutSlack d c)

def cutsOK (l : Law) : Bool :=
  let v := transportCuts l
  v.contains 0 && v.all (fun k => decide (0≤k))

theorem all_row_slacks {l : Law} (h : rowOK l=true) :
    (totals l).length=l.nrows ∧ ∀ z ∈ totals l, 0≤z := by
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1,fun z hz => le_trans h.2 (h.1.1.2 z hz)⟩

theorem all_transport_cuts {l : Law} (h : cutsOK l=true) (mask : Nat) (hm : mask<2^l.sites.length) :
    0≤cutSlack (demands l) (capacities l) mask := by
  have hmem : cutSlack (demands l) (capacities l) mask ∈ transportCuts l :=
    List.mem_map.mpr ⟨mask,List.mem_range.mpr hm,rfl⟩
  simp only [cutsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 _ hmem

#print axioms SparseHalfSuite.OneSite.all_row_slacks
#print axioms SparseHalfSuite.OneSite.all_transport_cuts
end SparseHalfSuite.OneSite
