import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.FirstOccurrence

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,7},{0,5,8,9},{0,5,8,9},{1,2,3,4},{1,2,10,11},{1,2,10,11},{3,4,10,11},{3,4,10,11},{6,7,8,9},{6,7,8,9}]
def pattern : Fin 33→Pattern12 := ![{0,5,6,7},{0,5,6,8},{0,5,6,9},{0,5,7,8},{0,5,7,9},{0,5,8,9},{0,5,10,11},{0,6,7,8},{0,6,7,9},{0,6,8,9},{0,7,8,9},{1,2,3,4},{1,2,3,10},{1,2,3,11},{1,2,4,10},{1,2,4,11},{1,2,8,9},{1,2,10,11},{1,3,4,10},{1,3,4,11},{1,3,10,11},{1,4,10,11},{2,3,4,10},{2,3,4,11},{2,3,10,11},{2,4,10,11},{3,4,6,7},{3,4,10,11},{5,6,7,8},{5,6,7,9},{5,6,8,9},{5,7,8,9},{6,7,8,9}]
def representative : Fin 6→Fin 12 := ![0,1,6,10,8,3]
def trapIndex : Fin 33→Fin 12 := ![0,7,7,6,6,0,0,5,5,5,5,0,4,4,3,3,0,0,2,2,2,2,1,1,1,1,0,0,0,0,0,0,0]

theorem catalogue : patternCandidates neighbours⊆univ.image pattern := by decide +kernel
theorem cycle_edges : ∀ i j,j∈({(i+1),(i-1)} : Finset (Fin 6)) ↔ representative j∈neighbours (representative i) := by decide +kernel

def certified (i : Fin 33) : Prop :=
  (univ.filter (fun j=>representative j∈pattern i)).card=2 ∨
    (trapIndex i∉pattern i ∧ pattern i≠neighbours (trapIndex i) ∧
     ∀ k,¬Disjoint (pattern k) (pattern i) ∨ ¬Disjoint (pattern k) (neighbours (trapIndex i)))
instance (i : Fin 33) : Decidable (certified i) := by unfold certified;infer_instance
end SparseHalfSuite.Graphon.FirstOccurrence
#print axioms SparseHalfSuite.Graphon.FirstOccurrence.catalogue
#print axioms SparseHalfSuite.Graphon.FirstOccurrence.cycle_edges
