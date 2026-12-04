import Main_VegaDegreeBarycentric
import Main_VegaDegreeBoth

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.Both
open Cuts

private def omega : Fin 11 → ℕ := fun t => (#[2,2,3,3,4,3,3,3,2,2,2][t.val]?).getD 0
private def rawAt (r i : Fin 11) : ℤ := (capacitiesAt r i:ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem integer_hull : SimplexTable adj omega rawAt 3 4408 := by decide

theorem real_simplex (w : V (Fin 11)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ θ : V (Fin 11), capacities θ ∧ ∀ i, average θ (fun t => (rawAt t i:ℝ)/4408) = w i :=
  simplex_from_integers integer_hull w prob floor

theorem all_degree_weights (w : V (Fin 11)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ f ∈ halves w, energy (fun i j => (adj i j:ℝ)) f ≤ (3:ℝ)/152 := by
  obtain ⟨θ,law,hit⟩ := real_simplex w prob floor
  have expand : (fun i => average θ (fun t => scaled (capacitiesAt t) 4408 i))=w := by
    funext i
    simpa [scaled,rawAt] using hit i
  have sy : ∀ i j, adj i j = adj j i := by decide
  have reduced := physical_polar_mixture (fun i j => (adj i j:ℝ))
    (fun i j => by dsimp; rw [sy i j]) θ law (fun r => scaled (capacitiesAt r) 4408)
    (fun r => scaled (halfAt r) 4408) physical_halves.2.1 physical_halves.2.2
  rwa [expand] at reduced

end SparseHalfSuite.VegaDegree.Both
#print axioms SparseHalfSuite.VegaDegree.Both.integer_hull
#print axioms SparseHalfSuite.VegaDegree.Both.real_simplex
#print axioms SparseHalfSuite.VegaDegree.Both.all_degree_weights
