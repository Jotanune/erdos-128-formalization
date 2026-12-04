import Main_WitnessSiteReader

namespace SparseHalfSuite.OneSite

def physicalDemands (l : Law) : List ℚ := l.sites.map fun v => v.mass*v.d
def physicalCaps (l : Law) : List (List ℚ) := l.sites.map fun v => l.sites.map fun u =>
  if v.W+u.W≤1 then v.mass*u.mass else 0
def physicalShipment (l : Law) : List (List ℚ) :=
  l.shipment.map fun row => row.map fun z => (z:ℚ)/(l.denominator:ℚ)^2

/-- The numerators encode an actual flow with exactly the requested margins
and the pointwise upper bounds, including the forbidden pairs. -/
def physicalOK (l : Law) : Bool :=
  let f := physicalShipment l
  let d := physicalDemands l
  let c := physicalCaps l
  let n := l.sites.length
  f.length==n && f.all (fun r => r.length==n) &&
    (f.map List.sum)==d && f.foldl (List.zipWith (·+·)) (List.replicate n 0)==d &&
    (List.zipWith (fun row caps => (List.zipWith (fun q b => decide (0≤q ∧ q≤b)) row caps).all id) f c).all id

theorem physical_margins {l : Law} (h : physicalOK l=true) :
    (physicalShipment l).map List.sum=physicalDemands l ∧
    (physicalShipment l).foldl (List.zipWith (·+·)) (List.replicate l.sites.length 0)=physicalDemands l := by
  simp only [physicalOK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2,h.1.2⟩

#print axioms SparseHalfSuite.OneSite.physical_margins
end SparseHalfSuite.OneSite
