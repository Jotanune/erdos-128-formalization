import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Orbit3
noncomputable section

def f37 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
def g37 : Fin 20→Fin 20 := ![6,15,5,14,17,2,0,13,19,12,16,18,9,7,3,1,10,4,11,8]
theorem map37 : ValidMap 13 37 f37 g37 := by decide +kernel

def f41 : Fin 20→Fin 20 := ![7,8,9,11,10,12,13,0,1,2,4,3,5,6,18,19,17,16,14,15]
def g41 : Fin 20→Fin 20 := ![7,8,9,11,10,12,13,0,1,2,4,3,5,6,18,19,17,16,14,15]
theorem map41 : ValidMap 13 41 f41 g41 := by decide +kernel

def f44 : Fin 20→Fin 20 := ![13,19,12,18,16,9,7,6,15,5,17,14,2,0,11,8,4,10,3,1]
def g44 : Fin 20→Fin 20 := ![13,19,12,18,16,9,7,6,15,5,17,14,2,0,11,8,4,10,3,1]
theorem map44 : ValidMap 13 44 f44 g44 := by decide +kernel

def f82 : Fin 20→Fin 20 := ![8,7,11,9,10,14,15,1,0,3,4,2,18,19,5,6,16,17,12,13]
def g82 : Fin 20→Fin 20 := ![8,7,11,9,10,14,15,1,0,3,4,2,18,19,5,6,16,17,12,13]
theorem map82 : ValidMap 13 82 f82 g82 := by decide +kernel

def f146 : Fin 20→Fin 20 := ![1,0,3,2,4,18,19,8,7,11,10,9,14,15,12,13,17,16,5,6]
def g146 : Fin 20→Fin 20 := ![1,0,3,2,4,18,19,8,7,11,10,9,14,15,12,13,17,16,5,6]
theorem map146 : ValidMap 13 146 f146 g146 := by decide +kernel

def f194 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
def g194 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
theorem map194 : ValidMap 13 194 f194 g194 := by decide +kernel

def f208 : Fin 20→Fin 20 := ![15,6,14,5,17,11,8,19,13,18,16,12,3,1,9,7,4,10,2,0]
def g208 : Fin 20→Fin 20 := ![19,13,18,12,16,3,1,15,6,14,17,5,11,8,2,0,10,4,9,7]
theorem map208 : ValidMap 13 208 f208 g208 := by decide +kernel

theorem orbit_bound {b : ℝ} (h : OrbitBound 13 b) : ∀ m∈({13,37,41,44,82,146,194,208} : Finset ℕ),OrbitBound m b := by
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h
  · exact orbit_transfer map37 h
  · exact orbit_transfer map41 h
  · exact orbit_transfer map44 h
  · exact orbit_transfer map82 h
  · exact orbit_transfer map146 h
  · exact orbit_transfer map194 h
  · exact orbit_transfer map208 h

end
end SparseHalfSuite.ChvatalModel.Supports.Orbit3
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map37
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map41
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map44
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map82
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map146
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map194
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.map208
#print axioms SparseHalfSuite.ChvatalModel.Supports.Orbit3.orbit_bound
