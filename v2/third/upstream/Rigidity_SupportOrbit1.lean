import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit1
noncomputable section

def f40 : Fin 20→Fin 20 := ![13,19,12,18,16,9,7,6,15,5,17,14,2,0,11,8,4,10,3,1]
def g40 : Fin 20→Fin 20 := ![13,19,12,18,16,9,7,6,15,5,17,14,2,0,11,8,4,10,3,1]
theorem map40 : ValidMap 5 40 f40 g40 := by decide +kernel

def f80 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
def g80 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
theorem map80 : ValidMap 5 80 f80 g80 := by decide +kernel

def f130 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
def g130 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
theorem map130 : ValidMap 5 130 f130 g130 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 5 b) : ∀ m∈({5,40,80,130} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact h
  · exact orbit_transfer map40 h
  · exact orbit_transfer map80 h
  · exact orbit_transfer map130 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit1
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit1.map40
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit1.map80
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit1.map130
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit1.orbit_bound
