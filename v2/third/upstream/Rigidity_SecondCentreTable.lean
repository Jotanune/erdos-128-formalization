import Rigidity_SecondPalette
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence

def middle : Fin 4→Fin 25:=![5,15,6,14]
def mate : Fin 4→Fin 25:=![15,5,14,6]
def anchor₁ : Fin 4→Fin 25:=![9,0,9,0]
def anchor₂ : Fin 4→Fin 25:=![21,22,22,21]
def nearCore (k : Fin 4) : Finset (Fin 25):={anchor₁ k,anchor₂ k,mate k,20}
theorem fixed_anchors : ∀ k,forced (middle k) (anchor₁ k) ∧ forced (middle k) (anchor₂ k) := by decide +kernel
theorem middle_neighbours : ∀ k,∀ j∈remaining,Disjoint (pattern (middle k)) (pattern j) → j∈nearCore k := by decide +kernel
theorem different_core : ∀ k,anchor₁ k∉({anchor₂ k,mate k,20} : Finset (Fin 25)) ∧ anchor₂ k∉({mate k,20} : Finset (Fin 25)) ∧ mate k≠20 := by decide +kernel
theorem anchor_targets : ∀ k,(anchor₁ k=0 ∨ anchor₁ k=9) ∧ (anchor₂ k=21 ∨ anchor₂ k=22) := by decide +kernel
theorem two_middle_blocks : ∀ i∈({5,15}:Finset (Fin 25)),∀ j∈({6,14}:Finset (Fin 25)),¬Disjoint (pattern i) (pattern j) := by decide +kernel
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.fixed_anchors
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.middle_neighbours
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.different_core
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.anchor_targets
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.two_middle_blocks

