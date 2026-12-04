import Rigidity_ChvatalBound
import Rigidity_SupportRestriction
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

def baseLabel : Fin 12→Fin 20 := ![7,0,1,4,6,8,10,13,15,16,17,19]
def baseEdge (i j : Fin 12) := decide (j∈near i)

theorem base_labelled : (∀ i j,baseLabel i=baseLabel j → i=j) ∧
    (∀ i,i∈active 0 ↔ ∃ k,baseLabel k=i) ∧ ∀ i j,baseEdge i j=graph (baseLabel i) (baseLabel j) := by decide +kernel

theorem base_orbit : OrbitBound 0 (1/64) := by
  apply labelled_bound baseLabel baseEdge base_labelled.1 base_labelled.2.1 base_labelled.2.2
  have eq : massMatrix baseEdge=A := by
    funext i j;by_cases h : j∈near i <;> simp [massMatrix,baseEdge,A,h]
  rw [eq];exact weighted_chvatal
end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.base_labelled
#print axioms SparseHalfSuite.ChvatalModel.Supports.base_orbit
