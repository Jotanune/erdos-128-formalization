import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit4
noncomputable section

def f228 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
def g228 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
theorem map228 : ValidMap 27 228 f228 g228 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 27 b) : ∀ m∈({27,228} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact h
  · exact orbit_transfer map228 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit4
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit4.map228
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit4.orbit_bound
