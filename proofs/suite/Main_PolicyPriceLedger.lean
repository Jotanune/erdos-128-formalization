import Main_PolicyProgramAccepted
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def upperSites (n i : ℕ) := List.range' (i+1) (n-i-1)
def rowPrice (g : Graph) (f : Vec) (i : ℕ) (js : List ℕ) (start : Box) : Box := Id.run do
  let mut val:=start
  for j in js do
    if g.adj i j then val:=val.add ((SpectralReplay.get f i).mul (SpectralReplay.get f j))
  return val

def priceRows (g : Graph) (f : Vec) (sites : List ℕ) (start : Box) : Box := Id.run do
  let mut val:=start
  for i in sites do
    for j in upperSites g.units.size i do
      if g.adj i j then val:=val.add ((SpectralReplay.get f i).mul (SpectralReplay.get f j))
  return val

def edgePrice (g : Graph) (x : ℕ→ℝ) (i j : ℕ) := if g.adj i j then x i*x j else 0
def upperPrice (g : Graph) (x : ℕ→ℝ) :=
  ((List.range g.units.size).map (fun i=>((upperSites g.units.size i).map (edgePrice g x i)).sum)).sum

theorem row_price_sound (g : Graph) (f : Vec) (x : ℕ→ℝ) (i : ℕ) (js : List ℕ) (a : Box) {t : ℝ}
    (start : Encloses a t) (readI : Encloses (SpectralReplay.get f i) (x i))
    (readJ : ∀ j∈js,Encloses (SpectralReplay.get f j) (x j)) :
    Encloses (rowPrice g f i js a) (t+(js.map (edgePrice g x i)).sum) := by
  induction js generalizing a t with
  | nil=>simpa [rowPrice] using start
  | cons j js ih=>
    have h:=readJ j (by simp)
    have tail : ∀ k∈js,Encloses (SpectralReplay.get f k) (x k) := fun k hk=>readJ k (by simp [hk])
    cases edge : g.adj i j with
    | false=>
      simpa [rowPrice,edge,edgePrice] using ih a start tail
    | true=>
      simpa [rowPrice,edge,edgePrice,add_assoc] using ih _ (sum start (product readI h)) tail

theorem graph_price_sound (g : Graph) (f : Vec) (x : ℕ→ℝ)
    (read : ∀ i<g.units.size,Encloses (SpectralReplay.get f i) (x i)) :
    Encloses (g.E f) (upperPrice g x) := by
  have work (sites : List ℕ) (a : Box) (t : ℝ) (start : Encloses a t) (valid : ∀ i∈sites,i<g.units.size) :
      Encloses (priceRows g f sites a) (t+(sites.map (fun i=>((upperSites g.units.size i).map (edgePrice g x i)).sum)).sum) := by
    induction sites generalizing a t with
    | nil=>simpa [priceRows] using start
    | cons i sites ih=>
      have hi:=valid i (by simp)
      have js (j : ℕ) (h : j∈upperSites g.units.size i) : j<g.units.size := by
        have pair:=List.mem_range'_1.mp h;omega
      have value:=row_price_sound g f x i _ a start (read i hi) (fun j hj=>read j (js j hj))
      have rest:=ih _ _ value (fun k hk=>valid k (by simp [hk]))
      simpa [priceRows,rowPrice,upperSites,add_assoc] using rest
  have zero : Encloses z 0 := by simpa [z] using whole 0
  have result:=work _ z 0 zero (fun i (h : i∈List.range g.units.size)=>List.mem_range.mp h)
  simpa only [priceRows,upperSites,Graph.E,upperPrice,zero_add] using result
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.row_price_sound
#print axioms SparseHalfSuite.ReplayBounds.graph_price_sound

