import Main_CutMoments
import R4_WeightedCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def neighborMass (A : M I) (ν : V I) (v i : I) := A v i*ν i

omit [DecidableEq I] in
theorem neighbor_zero (A : M I) (tf : R4Sphere.TF A) (ν : V I) (v : I) :
    energy A (neighborMass A ν v)=0 := by
  unfold energy R4Rounding.cost form row
  have term i j : neighborMass A ν v i*(A i j*neighborMass A ν v j)=0 := by
    have triangle := tf.triangle v i j
    rw [tf.symmetry j v] at triangle
    unfold neighborMass;linear_combination (ν i*ν j)*triangle
  simp only [mul_sum,term,sum_const_zero,zero_div]

theorem residual_energy (A : M I) (tf : R4Sphere.TF A) (ν : V I) (v : I) :
    let n := neighborMass A ν v
    let r i := ν i-n i
    energy A r=energy A ν-form A n ν ∧ form A n r=form A n ν := by
  let n := neighborMass A ν v
  let r i := ν i-n i
  have restore : (fun i=>1*n i+1*r i)=ν := by funext i;dsimp [r];ring
  have split := R4Rounding.splitCost A tf.symmetry n r 1 1
  have cross := form_add_right A n n r 1 1
  rw [restore] at split cross
  have zero := neighbor_zero A tf ν v
  change form A n n/2=0 at zero
  change energy A ν=1^2*energy A n+1^2*energy A r+1*1*form A n r at split
  have en : energy A n=0 := zero
  simp only [en,one_pow,mul_zero,one_mul,zero_add] at split
  change energy A r=energy A ν-form A n ν ∧ form A n r=form A n ν
  constructor <;> linarith

theorem physical_quota (A : M I) (sy : symm A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y T : ℝ} (yp : 0<y) (mass : ∑ i,X i=1-y)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (g : V I) (box : ∀ i,0≤g i ∧ g i≤ν i) :
    ((∑ i,g i)=1/(2*y) → T/y^2≤energy A g) ∧
    ((∑ i,g i)=1-1/(2*y) → (T-energy A X)/y^2≤energy A g+form A g X/y) := by
  let w i := X i+y*ν i
  have cap : capacities w := ⟨fun i=>add_nonneg (x0 i) (mul_nonneg yp.le (law.1 i)),by
    simp [w,sum_add_distrib,←mul_sum,mass,law.2]⟩
  have yp2 : 0<y^2 := sq_pos_of_pos yp
  constructor
  · intro quota
    have half : (fun i=>y*g i)∈halves w := by
      refine ⟨fun i=>⟨mul_nonneg yp.le (box i).1,?_⟩,?_⟩
      · change _≤X i+y*ν i;linarith only [x0 i,mul_le_mul_of_nonneg_left (box i).2 yp.le]
      · rw [←mul_sum,quota];field_simp;ring
    have bill := bad.trans (beta_le cap half)
    rw [energy,R4Rounding.costScale] at bill
    apply (div_le_iff₀ yp2).mpr
    change T≤y^2*energy A g at bill;linarith
  · intro quota
    have half : (fun i=>X i+y*g i)∈halves w := by
      refine ⟨fun i=>⟨add_nonneg (x0 i) (mul_nonneg yp.le (box i).1),?_⟩,?_⟩
      · exact add_le_add_left (mul_le_mul_of_nonneg_left (box i).2 yp.le) _
      · rw [sum_add_distrib,←mul_sum,mass,quota];field_simp;ring
    have bill := bad.trans (beta_le cap half)
    have expand := R4Rounding.splitCost A sy X g 1 y
    simp only [one_mul,one_pow] at expand
    change T≤R4Rounding.cost A (fun i=>X i+y*g i) at bill
    rw [expand,form_symm sy X g] at bill
    apply (div_le_iff₀ yp2).mpr
    have cancellation : (form A g X/y)*y^2=y*form A g X := by field_simp;ring
    unfold energy;rw [add_mul,cancellation];linarith
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbor_zero
#print axioms SparseHalfSuite.Cuts.residual_energy
#print axioms SparseHalfSuite.Cuts.physical_quota
