import Main_VegaDegreeBarycentric
import Main_VegaDegreeWithoutCore

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.WithoutCore
open Cuts

private def omega : Fin 12 → ℕ := fun t => (#[2,2,3,3,4,3,3,4,3,3,1,1][t.val]?).getD 0
private def rawRows : Array (Array Int) := #[
  #[480,720,960,720,1200,960,720,1200,960,720,240,240],
  #[720,480,720,960,1200,720,960,1200,720,960,240,240],
  #[640,480,880,880,1120,880,880,1120,880,880,240,240],
  #[480,640,880,880,1120,880,880,1120,880,880,240,240],
  #[600,600,840,840,1200,840,840,1080,840,840,360,240],
  #[640,480,880,880,1120,880,880,1120,720,880,400,240],
  #[480,640,880,880,1120,880,880,1120,880,720,400,240],
  #[600,600,840,840,1080,840,840,1200,840,840,240,360],
  #[640,480,880,880,1120,720,880,1120,880,880,240,400],
  #[480,640,880,880,1120,880,720,1120,880,880,240,400],
  #[480,480,720,720,1440,1200,1200,960,720,720,720,-240],
  #[480,480,720,720,960,720,720,1440,1200,1200,-240,720]
]
def rawAt (r i : Fin 12) : ℤ := ((rawRows[r.val]?).getD #[])[i.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem integer_hull : SimplexTable adj omega rawAt 2 9120 := by decide

theorem real_simplex (w : V (Fin 12)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ θ : V (Fin 12), capacities θ ∧ ∀ i, average θ (fun t => (rawAt t i:ℝ)/9120) = w i :=
  simplex_from_integers integer_hull w prob floor

end SparseHalfSuite.VegaDegree.WithoutCore
#print axioms SparseHalfSuite.VegaDegree.WithoutCore.integer_hull
#print axioms SparseHalfSuite.VegaDegree.WithoutCore.real_simplex
