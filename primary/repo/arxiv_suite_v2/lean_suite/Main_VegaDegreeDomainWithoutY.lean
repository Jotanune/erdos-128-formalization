import Main_VegaDegreeBarycentric
import Main_VegaDegreeWithoutY

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.WithoutY
open Cuts

private def omega : Fin 12 → ℕ := fun t => (#[1,3,3,3,4,4,3,3,3,2,2,1][t.val]?).getD 0
private def rawRows : Array (Array Int) := #[
  #[720,720,1200,720,1440,960,720,1200,720,480,480,-240],
  #[240,880,720,880,1120,1120,880,880,880,640,480,400],
  #[400,720,880,880,1120,1120,880,880,880,640,480,240],
  #[240,880,880,880,1120,1120,880,880,880,640,480,240],
  #[360,840,840,840,1200,1080,840,840,840,600,600,240],
  #[240,840,840,840,1080,1200,840,840,840,600,600,360],
  #[240,880,880,880,1120,1120,880,880,880,480,640,240],
  #[400,880,880,880,1120,1120,880,880,720,480,640,240],
  #[240,880,880,880,1120,1120,880,720,880,480,640,400],
  #[240,960,960,960,1200,1200,720,720,720,480,720,240],
  #[240,720,720,720,1200,1200,960,960,960,720,480,240],
  #[-240,1200,720,720,960,1440,720,720,1200,480,480,720]
]
def rawAt (r i : Fin 12) : ℤ := ((rawRows[r.val]?).getD #[])[i.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem integer_hull : SimplexTable adj omega rawAt 2 9120 := by decide

theorem real_simplex (w : V (Fin 12)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ θ : V (Fin 12), capacities θ ∧ ∀ i, average θ (fun t => (rawAt t i:ℝ)/9120) = w i :=
  simplex_from_integers integer_hull w prob floor

end SparseHalfSuite.VegaDegree.WithoutY
#print axioms SparseHalfSuite.VegaDegree.WithoutY.integer_hull
#print axioms SparseHalfSuite.VegaDegree.WithoutY.real_simplex
