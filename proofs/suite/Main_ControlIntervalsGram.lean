import Main_SphericalHalf

open Finset R3Spectral
namespace SparseHalfSuite.ControlIntervals
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]

def product (H : I→K→ℝ) (i j : I) := ∑ k,H i k*H j k

omit [DecidableEq I] in
theorem gram_nonnegative (H : I→K→ℝ) {X : M I} (hx : X∈corr) :
    0≤dotCost (product H) X := by
  have eq : dotCost (product H) X=∑ k,form X (fun i=>H i k) (fun i=>H i k) := by
    simp only [dotCost,product,form,row,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl;intro i _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro k _;ring
  rw [eq]; exact sum_nonneg (fun k _=>hx.2.2 _)

theorem correlated_residual (C : M I) (H : I→K→ℝ) {X : M I} (hx : X∈corr) :
    -(∑ i,∑ j,|C i j-product H i j|)≤dotCost C X := by
  have bounds i j : -|C i j-product H i j| ≤ (C i j-product H i j)*X i j := by
    have unit : |X i j|≤1 := abs_le.mpr (corr_entry hx i j)
    have h := mul_le_mul_of_nonneg_left unit (abs_nonneg (C i j-product H i j))
    rw [←abs_mul,mul_one] at h
    exact (abs_le.mp h).1
  have total:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>bounds i j))
  simp only [sum_neg_distrib,sub_mul,sum_sub_distrib] at total
  change -(∑ i,∑ j,|C i j-product H i j|)≤dotCost C X-dotCost (product H) X at total
  linarith only [total,gram_nonnegative H hx]

theorem spherical_lower (A : M I) (w : V I) (H : I→K→ℝ) :
    form A w w/2-(∑ i,∑ j,|w i*A i j*w j/2-product H i j|)≤R4Sphere.sphereValue A w := by
  obtain ⟨X,hx,opt⟩:=minimum_exists A w
  rw [R4Sphere.valueAtMin A w hx opt]
  have bound:=correlated_residual (fun i j=>w i*A i j*w j/2) H hx
  have eq : dotCost (fun i j=>w i*A i j*w j/2) X=dotCost (fun i j=>w i*A i j*w j) X/2 := by
    simp only [dotCost,div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  rw [eq] at bound
  unfold gramCost
  linarith

theorem physical_floor {A : M I} (sym : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (median : ℝ) (H : I→K→ℝ) :
    (form A w w/2-(∑ i,∑ j,|w i*A i j*w j/2-product H i j|))/4
       -(∑ i,w i*|row A w i-median|)/4≤beta A w := by
  have h:=SphericalHalf.floor sym diag nn hw median
  exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right (spherical_lower A w H) (by norm_num)) _)
      ((le_max_right _ _).trans h)

end
end SparseHalfSuite.ControlIntervals
#print axioms SparseHalfSuite.ControlIntervals.gram_nonnegative
#print axioms SparseHalfSuite.ControlIntervals.correlated_residual
#print axioms SparseHalfSuite.ControlIntervals.spherical_lower
#print axioms SparseHalfSuite.ControlIntervals.physical_floor
