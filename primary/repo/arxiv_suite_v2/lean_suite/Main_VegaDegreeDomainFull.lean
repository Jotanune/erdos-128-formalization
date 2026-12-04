import Main_VegaDegreeBarycentric
import Main_VegaDegreeFull

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.Full
open Cuts

private def omega : Fin 13 → ℕ := fun t => (#[1,3,3,1,3,4,4,3,4,4,3,1,1][t.val]?).getD 0
private def rawAt (r i : Fin 13) : ℤ := (capacitiesAt r i:ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem integer_hull : SimplexTable adj omega rawAt 1 15960 := by decide

theorem real_simplex (w : V (Fin 13)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ θ : V (Fin 13), capacities θ ∧ ∀ i, average θ (fun t => (rawAt t i:ℝ)/15960) = w i :=
  simplex_from_integers integer_hull w prob floor

theorem all_degree_weights (w : V (Fin 13)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ f ∈ halves w, energy (fun i j => (adj i j:ℝ)) f ≤ (27:ℝ)/1444 := by
  obtain ⟨θ,law,hit⟩ := real_simplex w prob floor
  have expand : (fun i => average θ (fun t => scaled (capacitiesAt t) 15960 i))=w := by
    funext i
    simpa [scaled,rawAt] using hit i
  have sy : ∀ i j, adj i j = adj j i := by decide
  have reduced := physical_polar_mixture (fun i j => (adj i j:ℝ))
    (fun i j => by dsimp; rw [sy i j]) θ law (fun r => scaled (capacitiesAt r) 15960)
    (fun r => scaled (halfAt r) 15960) physical_halves.2.1 physical_halves.2.2
  rwa [expand] at reduced

end SparseHalfSuite.VegaDegree.Full
#print axioms SparseHalfSuite.VegaDegree.Full.integer_hull
#print axioms SparseHalfSuite.VegaDegree.Full.real_simplex
#print axioms SparseHalfSuite.VegaDegree.Full.all_degree_weights
