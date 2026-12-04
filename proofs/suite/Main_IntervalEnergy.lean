import Main_IntervalVectors
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def sweep {J : Type} (s : List J) (step : J→Box→Box) (start : Box) : Box := Id.run do
  let mut acc := start
  for i in s do acc := step i acc
  return acc

theorem sweep_bounds {J : Type} (s : List J) (step : J→Box→Box) (cost : J→ℝ)
    (checks : ∀ i∈s,∀ b y,Encloses b y → Encloses (step i b) (y+cost i))
    (start : Box) (a : ℝ) (init : Encloses start a) :
    Encloses (sweep s step start) (a+(s.map cost).sum) := by
  induction s generalizing start a with
  | nil => simpa [sweep] using init
  | cons i s ih =>
    have next := checks i (by simp) start a init
    have result := ih (fun j hj=>checks j (by simp [hj])) (step i start) (a+cost i) next
    simp only [sweep,List.forIn_cons,Id.run,Bind.bind,pure] at result ⊢
    simpa [add_assoc] using result

def upperRow (n i : ℕ) := List.range' (i+1) (n-i-1)
def edgeValue (g : Graph) (x : ℕ→ℝ) (i j : ℕ) := if g.adj i j then x i*x j else 0
def upperEnergy (g : Graph) (x : ℕ→ℝ) := ((List.range g.units.size).map (fun i=>((upperRow g.units.size i).map (edgeValue g x i)).sum)).sum

/-- The nested loops of the archived evaluator traverse the unordered edges. -/
theorem graph_energy (g : Graph) (f : Vec) (x : ℕ→ℝ)
    (state : ∀ i<g.units.size,Encloses (SpectralReplay.get f i) (x i)) :
    Encloses (g.E f) (upperEnergy g x) := by
  let n := g.units.size
  let step i j (b : Box) := if g.adj i j then b.add ((SpectralReplay.get f i).mul (SpectralReplay.get f j)) else b
  let row i (b : Box) := sweep (upperRow n i) (step i) b
  have item (i : ℕ) (hi : i<n) (j : ℕ) (hj : j∈upperRow n i) (b : Box) (y : ℝ) (good : Encloses b y) :
      Encloses (step i j b) (y+edgeValue g x i j) := by
    have pair := List.mem_range'.mp hj
    have small : j<n := by omega
    by_cases edge : g.adj i j=true
    · simpa only [step,edgeValue,edge,if_true] using sum good (product (state i hi) (state j small))
    · simpa [step,edgeValue,edge] using good
  have result := sweep_bounds (List.range n) row (fun i=>((upperRow n i).map (edgeValue g x i)).sum)
    (fun i hi=>sweep_bounds _ _ _ (item i (List.mem_range.mp hi))) z 0 (by simpa [z] using whole 0)
  rw [zero_add] at result
  have branch (i j : ℕ) (a : Box) : (if g.adj i j=true then ForInStep.yield (a.add ((SpectralReplay.get f i).mul (SpectralReplay.get f j))) else ForInStep.yield a)=ForInStep.yield (step i j a) := by by_cases h : g.adj i j=true <;> simp [h,step]
  change Encloses (forIn (m:=Id) (List.range n) z (fun i a=>ForInStep.yield (forIn (m:=Id) (upperRow n i) a (fun j b=>if g.adj i j=true then ForInStep.yield (b.add ((SpectralReplay.get f i).mul (SpectralReplay.get f j))) else ForInStep.yield b)))) _
  simp_rw [branch];exact result
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.sweep_bounds
#print axioms SparseHalfSuite.ReplayBounds.graph_energy
