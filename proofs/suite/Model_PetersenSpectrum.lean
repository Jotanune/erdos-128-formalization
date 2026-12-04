import Model_Petersen
import Model_Gram
open Finset R3Spectral
namespace SparseHalfSuite.FiniteCheck.Petersen
def kernel (i j : Fin 10) : ℤ := 2*intRow adjacent i j + (if i=j then 4 else 0)-1
def mode (i : Fin 10) : ℤ := (if (label i).testBit 0 then 1 else 0) -
                             (if (label i).testBit 1 then 1 else 0)
set_option maxRecDepth 8192 in
theorem gram_entries : ∀ i j,12*(intRow adjacent i j+if i=j then 2 else 0)=
    (∑ l,kernel l i*kernel l j)+6 := by decide
theorem least_mode : (∀ i,(∑ j,intRow adjacent i j*mode j)=(-2)*mode i) ∧ mode 1=1 ∧
    ∀ i,(∑ j,intRow adjacent i j*(1:ℤ))=3*1 := by decide

theorem strict_spectral_gap :
    PSD (diagShift (realMatrix adjacent) (fun _=>-2)) ∧
    (∃ z : V (Fin 10),z 1≠0 ∧ ∀ i,row (realMatrix adjacent) z i=(-2)*z i) ∧
    (1:ℝ)/80 < beta (realMatrix adjacent) (Regular.uniform (Fin 10)) := by
  refine ⟨?_,⟨fun i=>(mode i:ℝ),?_,?_⟩,?_⟩
  · simpa using gram_shift adjacent kernel 2 12 6 (by decide) (by decide) gram_entries
  · change ((mode 1:ℤ):ℝ)≠0
    rw [least_mode.2.1];norm_num
  · intro i
    simpa using real_row_of_int adjacent mode (-2) least_mode.1 i
  · rw [exact_half];norm_num
end SparseHalfSuite.FiniteCheck.Petersen
#print axioms SparseHalfSuite.FiniteCheck.Petersen.gram_entries
#print axioms SparseHalfSuite.FiniteCheck.Petersen.least_mode
#print axioms SparseHalfSuite.FiniteCheck.Petersen.strict_spectral_gap
