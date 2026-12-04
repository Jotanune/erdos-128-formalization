import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit0
noncomputable section

theorem orbit_bound {b : ℝ} (h : OrbitBound 0 b) : ∀ m∈({0} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl
  · exact h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit0
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit0.orbit_bound
