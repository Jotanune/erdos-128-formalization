import Rigidity_SupportAlternative
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports

def pattern : Fin 20→Finset (Fin 12) := ![{0,5,6,7},{0,5,6,8},{0,5,7,9},{0,5,8,10},{0,5,9,10},{0,6,7,11},{0,7,9,11},{1,2,3,4},{1,2,3,11},{1,2,4,10},{1,2,9,10},{1,2,9,11},{1,3,4,8},{1,4,8,10},{2,3,7,11},{2,7,9,11},{3,4,6,8},{3,6,7,11},{4,5,6,8},{4,5,8,10}]
def graph (i j : Fin 20) := decide (Disjoint (pattern i) (pattern j))
def canonical : Finset (Fin 20) := {0,1,4,6,7,8,10,13,15,16,17,19}
def extras : Fin 8→Fin 20 := ![2,3,5,9,11,12,14,18]
def active (mask : ℕ) : Finset (Fin 20) :=
  canonical ∪ ((Finset.univ.filter (fun k : Fin 8=>mask.testBit k.val)).image extras)

theorem graph_symmetry : ∀ i j,graph i j=graph j i := by
  intro i j;by_cases h : Disjoint (pattern i) (pattern j)
  · simp [graph,h,h.symm]
  · have other : ¬Disjoint (pattern j) (pattern i) := fun c=>h c.symm
    simp [graph,h,other]

end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.graph_symmetry
