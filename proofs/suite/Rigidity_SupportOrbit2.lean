import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit2
noncomputable section

def f18 : Fin 20→Fin 20 := ![1,0,3,2,4,18,19,8,7,11,10,9,14,15,12,13,17,16,5,6]
def g18 : Fin 20→Fin 20 := ![1,0,3,2,4,18,19,8,7,11,10,9,14,15,12,13,17,16,5,6]
theorem map18 : ValidMap 9 18 f18 g18 := by decide +kernel

def f36 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
def g36 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
theorem map36 : ValidMap 9 36 f36 g36 := by decide +kernel

def f192 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
def g192 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
theorem map192 : ValidMap 9 192 f192 g192 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 9 b) : ∀ m∈({9,18,36,192} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact h
  · exact orbit_transfer map18 h
  · exact orbit_transfer map36 h
  · exact orbit_transfer map192 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit2
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit2.map18
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit2.map36
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit2.map192
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit2.orbit_bound
