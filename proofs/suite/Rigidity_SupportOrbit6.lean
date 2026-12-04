import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit6
noncomputable section

def f201 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
def g201 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
theorem map201 : ValidMap 54 201 f201 g201 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 54 b) : ∀ m∈({54,201} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact h
  · exact orbit_transfer map201 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit6
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit6.map201
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit6.orbit_bound
