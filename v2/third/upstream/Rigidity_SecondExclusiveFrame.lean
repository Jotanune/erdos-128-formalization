import Rigidity_SecondMap
import Rigidity_ChvatalInduced
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence

abbrev ExtraSite := Fin 12 ⊕ Fin 3
def extraLabel (k : Fin 8) : Fin 3→Fin 25:=![left k,right k,20]
def linked (k : Fin 8) : ExtraSite→ExtraSite→Bool
  | .inl r,.inl s=>decide (s∈near r)
  | .inl r,.inr j=>decide (r∈pattern (extraLabel k j))
  | .inr j,.inl r=>decide (r∈pattern (extraLabel k j))
  | .inr i,.inr j=>((i==0)&&(j==1))||((i==1)&&(j==0))
theorem overlaps : ∀ k,∀ v : Fin 3,¬Disjoint (pattern (extraLabel k v)) (pattern 20) := by decide +kernel

end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.overlaps

