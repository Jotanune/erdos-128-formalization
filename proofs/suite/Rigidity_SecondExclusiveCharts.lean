import Rigidity_SecondExclusiveFrame
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence
def exclusiveChart : Fin 8→Fin 12→ExtraSite:=![![.inl 1,.inr 1,.inl 0,.inl 6,.inl 7,.inr 0,.inl 3,.inl 11,.inl 4,.inr 2,.inl 8,.inl 10],
![.inl 1,.inr 1,.inl 0,.inl 6,.inl 7,.inr 0,.inl 3,.inl 10,.inl 4,.inr 2,.inl 8,.inl 11],
![.inl 1,.inr 1,.inl 0,.inl 7,.inl 6,.inr 0,.inl 4,.inl 9,.inl 3,.inr 2,.inl 10,.inl 8],
![.inl 1,.inr 1,.inl 0,.inl 7,.inl 6,.inr 0,.inl 4,.inl 8,.inl 3,.inr 2,.inl 10,.inl 9],
![.inl 0,.inl 4,.inl 3,.inl 1,.inr 0,.inl 5,.inr 2,.inl 10,.inl 8,.inl 6,.inl 7,.inr 1],
![.inl 5,.inl 4,.inl 3,.inl 1,.inr 1,.inl 0,.inr 2,.inl 10,.inl 8,.inl 6,.inl 7,.inr 0],
![.inr 0,.inl 10,.inr 1,.inl 3,.inl 1,.inl 8,.inl 4,.inl 7,.inl 2,.inl 0,.inr 2,.inl 6],
![.inr 1,.inl 10,.inr 0,.inl 3,.inl 2,.inl 8,.inl 4,.inl 7,.inl 1,.inl 0,.inr 2,.inl 6]]
def validChart (k : Fin 8) : Prop:=∀ i j,j∈ChvatalModel.near i ↔ linked k (exclusiveChart k i) (exclusiveChart k j)=true
instance (k) : Decidable (validChart k) := by unfold validChart;infer_instance
theorem verify0 : validChart 0 := by decide +kernel
theorem verify1 : validChart 1 := by decide +kernel
theorem verify2 : validChart 2 := by decide +kernel
theorem verify3 : validChart 3 := by decide +kernel
theorem verify4 : validChart 4 := by decide +kernel
theorem verify5 : validChart 5 := by decide +kernel
theorem verify6 : validChart 6 := by decide +kernel
theorem verify7 : validChart 7 := by decide +kernel
theorem exclusive_charts (k : Fin 8) : validChart k := by
  fin_cases k
  · exact verify0
  · exact verify1
  · exact verify2
  · exact verify3
  · exact verify4
  · exact verify5
  · exact verify6
  · exact verify7
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify0
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify1
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify2
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify3
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify4
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify5
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify6
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.verify7
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.exclusive_charts
