import Main_Cuts
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem colored_interval {x a b θ : ℝ} (xpos : 0<x) (a0 : 0≤a) (ab : a≤b) (total : x+a+b=1)
    (box : x≤4339/10000) (price : 0≤θ ∧ θ≤1/5) :
    0 < b ∧ 0≤1/2-x-θ*a ∧ 1/2-x-θ*a<b := by
  have cap := mul_le_mul_of_nonneg_right price.2 a0
  have paid := mul_nonneg price.1 a0
  exact ⟨by linarith, by linarith, by linarith⟩

omit [DecidableEq I] in
theorem colored_halves (X Y Z g : V I) {θ : ℝ}
    (cap : capacities (fun i=>X i+Y i+Z i)) (hx : ∀ i,0≤X i) (hy : ∀ i,0≤Y i)
    (quota : ∑ i,g i=1/2-(∑ i,X i)-θ*(∑ i,Y i))
    (bounds : ∀ i,0≤g i ∧ g i≤Z i) (hθ : 0≤θ ∧ θ≤1) :
    (fun i=>X i+θ*Y i+g i)∈halves (fun i=>X i+Y i+Z i) ∧
    (fun i=>(1-θ)*Y i+Z i-g i)∈halves (fun i=>X i+Y i+Z i) := by
  have total := cap.2
  simp only [sum_add_distrib] at total
  have plus i : 0≤X i+θ*Y i+g i := by linarith [hx i,mul_nonneg hθ.1 (hy i),(bounds i).1]
  have minus i : 0≤(1-θ)*Y i+Z i-g i := by
    linarith [mul_nonneg (sub_nonneg.mpr hθ.2) (hy i),(bounds i).2]
  constructor
  · refine ⟨fun i=>⟨plus i,by linarith [minus i]⟩,?_⟩
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,quota];ring
  · refine ⟨fun i=>⟨minus i,by linarith [plus i]⟩,?_⟩
    rw [sum_sub_distrib,sum_add_distrib,←mul_sum,quota];linarith

theorem colored_bills (A : M I) (sym : symm A) (X Y Z : V I) (θ k : ℝ) :
    energy A (fun i=>X i+θ*Y i+k*Z i) =
      (energy A X+θ*form A X Y+θ^2*energy A Y)+k*(form A X Z+θ*form A Y Z)+k^2*energy A Z ∧
    energy A (fun i=>(1-θ)*Y i+(1-k)*Z i) =
      ((1-θ)^2*energy A Y+(1-θ)*form A Y Z+energy A Z)+k*(-(1-θ)*form A Y Z-2*energy A Z)+k^2*energy A Z := by
  have f := R4Rounding.splitCost A sym (fun i=>1*X i+θ*Y i) Z 1 k
  rw [R4Rounding.splitCost A sym X Y,form_add_left] at f
  simp only [one_mul,one_pow,mul_one] at f
  have g := R4Rounding.splitCost A sym Y Z (1-θ) (1-k)
  constructor
  · unfold energy;rw [f];ring
  · unfold energy;rw [g];ring

omit [DecidableEq I] in
theorem proportional_profile (Z : V I) (hZ : ∀ i,0≤Z i) {b t : ℝ} (mass : ∑ i,Z i=b)
    (positive : 0<b) (quota : 0≤t ∧ t≤b) :
    (∀ i,0≤(t/b)*Z i ∧ (t/b)*Z i≤Z i) ∧ ∑ i,(t/b)*Z i=t := by
  constructor
  · intro i
    exact ⟨mul_nonneg (div_nonneg quota.1 positive.le) (hZ i),
      mul_le_of_le_one_left (hZ i) ((div_le_one positive).mpr quota.2)⟩
  · rw [←mul_sum,mass];field_simp

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.colored_interval
#print axioms SparseHalfSuite.Cuts.colored_halves
#print axioms SparseHalfSuite.Cuts.colored_bills
#print axioms SparseHalfSuite.Cuts.proportional_profile
