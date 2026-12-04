import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit5
noncomputable section

def f210 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
def g210 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
theorem map210 : ValidMap 45 210 f210 g210 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 45 b) : ∀ m∈({45,210} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact h
  · exact orbit_transfer map210 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit5
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit5.map210
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit5.orbit_bound
