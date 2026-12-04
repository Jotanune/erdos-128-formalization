import Rigidity_SecondIndex
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence

def remaining : Finset (Fin 25):={0,5,6,9,14,15,20,21,22}
def colA : Fin 25→Fin 3:=![0,0,0,0,0,2,2,0,0,1,0,0,0,0,2,1,0,0,0,0,0,1,0,0,0]
def colB : Fin 25→Fin 3:=![0,0,0,0,0,2,2,0,0,1,0,0,0,0,1,2,0,0,0,0,0,0,1,0,0]
def missingPair (a b i j : Fin 25) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (a b i j) : Decidable (missingPair a b i j) := by unfold missingPair;infer_instance

theorem absent_labels : ∀ j,(∀ i,j≠left i ∧ j≠right i) → j∈remaining := by decide +kernel
theorem colour_a : ∀ i∈remaining,∀ j∈remaining,colA i=colA j → Disjoint (pattern i) (pattern j) → missingPair 6 14 i j := by decide +kernel
theorem colour_b : ∀ i∈remaining,∀ j∈remaining,colB i=colB j → Disjoint (pattern i) (pattern j) → missingPair 5 15 i j := by decide +kernel
theorem hub_targets : ∀ i,Disjoint (pattern 20) (pattern i) → i∈({5,6,14,15} : Finset (Fin 25)) := by decide +kernel

end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.absent_labels
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.colour_a
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.colour_b
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.hub_targets

