import Model_Gram
open Finset R3Spectral
namespace SparseHalfSuite.FiniteCheck.Clebsch
/-- Binary coordinates on the folded five-cube, with four basis directions
and their sum. Addition in these coordinates is exclusive or. -/
def adjacent (i j : Fin 16) := ([1,2,4,8,15] : List Nat).contains (i.val ^^^ j.val)
def kernel (i j : Fin 16) : ℤ := 2*intRow adjacent i j + (if i=j then 6 else 0)-1
def sign (i : Fin 16) : ℤ := [1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1][i.val]!
theorem symmetry : ∀ i j,adjacent i j=adjacent j i := by decide
theorem degree : ∀ i,(∑ j,intRow adjacent i j*(1:ℤ))=5*1 := by decide
theorem fourier_sign : (∀ i, sign i=1 ∨ sign i= -1) ∧
    ∀ i,(∑ j,intRow adjacent i j*sign j)=(-3)*sign i := by decide
set_option maxRecDepth 8192 in
theorem gram_entries : ∀ i j,16*(intRow adjacent i j+(if i=j then 3 else 0))=
    (∑ l,kernel l i*kernel l j)+8 := by decide

theorem exact_half : beta (realMatrix adjacent) (Regular.uniform (Fin 16))=1/64 := by
  let A := realMatrix adjacent
  have hs : symm A := fun i j=>by simp [A,realMatrix,symmetry i j]
  have reg (i : Fin 16) : row A (fun _=>1) i=5 := by
    simpa [A] using real_row_of_int adjacent (fun _=>1) 5 degree i
  have ps := gram_shift adjacent kernel 3 16 8 (by decide) (by decide) gram_entries
  have sig i : ((sign i:ℤ):ℝ)=1 ∨ ((sign i:ℤ):ℝ)= -1 := by
    rcases fourier_sign.1 i with h|h
    · exact Or.inl (by rw [h];norm_num)
    · exact Or.inr (by rw [h];norm_num)
  have eigen i : row A (fun j=>(sign j:ℝ)) i=(-3)*(sign i:ℝ) := by
    simpa [A] using real_row_of_int adjacent sign (-3) fourier_sign.2 i
  have eq := (Regular.bisection hs (show (0:ℝ)≤5 by norm_num) (show (-3:ℝ)<0 by norm_num) reg
    (by simpa [A] using ps)).2.mpr ⟨_,sig,eigen⟩
  norm_num [Regular.orderR,A] at eq
  exact eq
end SparseHalfSuite.FiniteCheck.Clebsch
#print axioms SparseHalfSuite.FiniteCheck.Clebsch.symmetry
#print axioms SparseHalfSuite.FiniteCheck.Clebsch.degree
#print axioms SparseHalfSuite.FiniteCheck.Clebsch.fourier_sign
#print axioms SparseHalfSuite.FiniteCheck.Clebsch.gram_entries
#print axioms SparseHalfSuite.FiniteCheck.Clebsch.exact_half
