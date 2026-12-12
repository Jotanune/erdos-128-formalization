import Rigidity_SecondIndex
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence
theorem pair0 : swapValid (left 0) (right 0) (leftIndex 0) ∧ swapValid (right 0) (left 0) (rightIndex 0) := by decide +kernel
theorem pair1 : swapValid (left 1) (right 1) (leftIndex 1) ∧ swapValid (right 1) (left 1) (rightIndex 1) := by decide +kernel
theorem pair2 : swapValid (left 2) (right 2) (leftIndex 2) ∧ swapValid (right 2) (left 2) (rightIndex 2) := by decide +kernel
theorem pair3 : swapValid (left 3) (right 3) (leftIndex 3) ∧ swapValid (right 3) (left 3) (rightIndex 3) := by decide +kernel
theorem pair4 : swapValid (left 4) (right 4) (leftIndex 4) ∧ swapValid (right 4) (left 4) (rightIndex 4) := by decide +kernel
theorem pair5 : swapValid (left 5) (right 5) (leftIndex 5) ∧ swapValid (right 5) (left 5) (rightIndex 5) := by decide +kernel
theorem pair6 : swapValid (left 6) (right 6) (leftIndex 6) ∧ swapValid (right 6) (left 6) (rightIndex 6) := by decide +kernel
theorem pair7 : swapValid (left 7) (right 7) (leftIndex 7) ∧ swapValid (right 7) (left 7) (rightIndex 7) := by decide +kernel
theorem exchanges (i : Fin 8) : swapValid (left i) (right i) (leftIndex i) ∧ swapValid (right i) (left i) (rightIndex i) := by
  fin_cases i
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair0
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair1
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair2
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair3
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair4
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair5
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair6
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.pair7
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.exchanges
