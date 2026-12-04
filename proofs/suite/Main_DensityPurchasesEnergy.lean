import Main_DensityMatching
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
noncomputable section
variable {I L : Type} [Fintype I] [Fintype L]

def blend (b : L→ℝ) (g : L→V I) (i : I) := ∑ j,b j*g j i

theorem form_blend (A : M I) (f : V I) (b : L→ℝ) (g : L→V I) :
    form A f (blend b g)=∑ j,b j*form A f (g j) := by
  classical
  have rwrow (i : I) : row A (blend b g) i=∑ j,b j*row A (g j) i := by
    unfold row blend
    simp_rw [mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro v _;ring
  unfold form
  simp_rw [rwrow,mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro v _;ring

theorem energy_blend (A : M I) (sy : symm A) (b : L→ℝ) (g : L→V I) :
    SparseHalfSuite.energy A (blend b g)=∑ j,∑ k,(b j*b k)*(form A (g j) (g k)/2) := by
  classical
  change form A (blend b g) (blend b g)/2=_
  rw [form_blend]
  simp_rw [form_symm sy (blend b g),form_blend,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro k _;ring

theorem energy_of_sum (A : M I) (sy : symm A) (g : L→V I) :
    SparseHalfSuite.energy A (fun i=>∑ j,g j i)=∑ j,∑ k,form A (g j) (g k)/2 := by
  have eq : blend (fun _=>1) g=(fun i=>∑ j,g j i) := by funext i; simp [blend]
  simpa only [eq,one_mul] using energy_blend A sy (fun _=>1) g

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.form_blend
#print axioms SparseHalfSuite.DensityWindow.energy_blend
#print axioms SparseHalfSuite.DensityWindow.energy_of_sum
