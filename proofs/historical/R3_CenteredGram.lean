import R3_Extremum
namespace R3Spectral
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def lap (m : M ι) (i j : ι) : ℝ := (if i=j then ∑ k,m i k else 0)-m i j
theorem lap_center (m : M ι) (i : ι) : (∑ j,lap m i j)=0 := by
  simp [lap,Finset.sum_sub_distrib]
theorem lap_diag (m : M ι) (i : ι) (noLoop : m i i=0) : lap m i i=∑ j,m i j := by simp [lap,noLoop]
theorem lapPSD (m : M ι) (positive : ∀ i j, 0≤m i j) (sym : symm m) : PSD (lap m) := by
  intro y
  have swap : (∑ i,∑ j,m i j*(y j)^2)=∑ i,∑ j,m i j*(y i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [sym j i]
  have sums : (∑ i,∑ j,m i j*(y i-y j)^2) =
      (∑ i,∑ j,m i j*(y i)^2)+(∑ i,∑ j,m i j*(y j)^2)-
        2*(∑ i,∑ j,y i*m i j*y j) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  have direct : form (lap m) y y=(∑ i,∑ j,m i j*(y i)^2)-(∑ i,∑ j,y i*m i j*y j) := by
    have row_lap (i : ι) : row (lap m) y i=(∑ j,m i j)*y i-row m y i := by
      classical
      simp [row,lap,sub_mul,Finset.sum_sub_distrib,ite_mul]
    unfold form
    simp_rw [row_lap]
    simp only [row,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    apply congrArg₂ (·-·)
    all_goals apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have nonneg : 0≤∑ i,∑ j,m i j*(y i-y j)^2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _=>mul_nonneg (positive i j) (sq_nonneg _)
  rw [direct]
  linarith only [sums,swap,nonneg]
#print axioms lapPSD
end R3Spectral
