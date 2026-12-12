import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence

def near : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,7},{0,5,8,9},{0,5,10,11},{1,2,3,4},{1,2,8,9},{1,2,10,11},{3,6,10,11},{3,6,10,11},{4,7,8,9},{4,7,8,9}]
def pattern : Fin 25→Pattern12 := ![{0,5,6,7},{0,5,6,10},{0,5,6,11},{0,5,7,8},{0,5,7,9},{0,5,8,9},{0,5,10,11},{0,6,10,11},{0,7,8,9},{1,2,3,4},{1,2,3,10},{1,2,3,11},{1,2,4,8},{1,2,4,9},{1,2,8,9},{1,2,10,11},{1,3,10,11},{1,4,8,9},{2,3,10,11},{2,4,8,9},{3,4,6,7},{3,6,10,11},{4,7,8,9},{5,6,10,11},{5,7,8,9}]
def canonical : Fin 12→Fin 25 := ![9,0,0,5,6,9,14,15,21,21,22,22]
def left : Fin 8→Fin 25 := ![1,2,3,4,7,8,16,17]
def right : Fin 8→Fin 25 := ![11,10,13,12,24,23,19,18]
def leftIndex : Fin 8→Fin 12 := ![10,11,8,9,0,0,1,1]
def rightIndex : Fin 8→Fin 12 := ![11,10,9,8,5,5,2,2]
def star (k : Fin 12) := univ.filter (fun i=>k∈pattern i)
def meeting (S : Finset (Fin 25)) : Prop := ∀ i∈S,∀ j∈S,¬Disjoint (pattern i) (pattern j)
instance (S) : Decidable (meeting S) := by unfold meeting;infer_instance
def swapValid (a b : Fin 25) (k : Fin 12) : Prop := a∈star k ∧ b∉star k ∧ meeting (insert b ((star k).erase a))
instance (a b k) : Decidable (swapValid a b k) := by unfold swapValid;infer_instance
def forced (i j : Fin 25) : Prop := Disjoint (pattern i) (pattern j) ∧ ∀ k,¬(Disjoint (pattern i) (pattern k) ∧ Disjoint (pattern j) (pattern k))
instance (i j) : Decidable (forced i j) := by unfold forced;infer_instance
theorem catalogue : patternCandidates near⊆univ.image pattern := by decide +kernel
theorem labels : Function.Injective pattern ∧ ∀ k,pattern (canonical k)=near k := by decide +kernel
theorem distinct_sites : ∀ i,¬Disjoint (pattern i) (pattern i) := by decide +kernel
theorem hub_unique : ∀ k,Disjoint (pattern 5) (pattern k) → Disjoint (pattern 15) (pattern k) → k=20 := by decide +kernel
theorem special : canonical 3=5 ∧ canonical 7=15 ∧ (7:Fin 12)∉near 3 := by decide +kernel
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.catalogue
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.labels
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.distinct_sites
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.hub_unique
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.special
