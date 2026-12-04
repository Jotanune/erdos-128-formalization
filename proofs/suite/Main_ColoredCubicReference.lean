import Main_ConvexAverages
import Main_CubicPurchase
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cubic_reference_price (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i) (law : capacities ν)
    {y T : ℝ} (yp : 1/2<y) (mass : (∑ i,X i)=1-y) (tp : 0<T)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) (b : I) :
    let a:=1-row A ν b
    let q:=1-1/(2*y)
    let z:=form A (neighborMass A ν b) X/y
    (T-energy A X)/y^2*a≤q*(form A ν X/y-z)+163/500*q^3 := by
  intro a q z
  let N:=neighborMass A ν b
  let R i:=ν i-N i
  have y0 : 0<y:=by linarith
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have room : q<a:=(convex_purchase_pair A tf X ν xn law yp mass tp bad b).1
  have ap:=qp.trans room
  have nr (i : I) : 0≤R i ∧ R i≤ν i:=by
    rcases tf.entries b i with h|h <;> simp [R,N,neighborMass,h,law.1 i]
  have mr : (∑ i,R i)=a:=by simp only [R,sum_sub_distrib,law.2];rfl
  obtain ⟨Ω,fin,π,g,prob,box,quota,center,bill⟩:=shore_law A tf R (fun i=>(nr i).1) mr ap ⟨qp.le,room.le⟩ bi tri
  letI : Fintype Ω:=fin
  let w i:=X i+y*ν i
  have cap : capacities w:=⟨fun i=>add_nonneg (xn i) (mul_nonneg y0.le (law.1 i)),by
    simp [w,sum_add_distrib,←mul_sum,mass,law.2]⟩
  have select (s : Ω) : (fun i=>X i+y*g s i)∈halves w:=by
    refine ⟨fun i=>⟨add_nonneg (xn i) (mul_nonneg y0.le (box s i).1),?_⟩,?_⟩
    · exact add_le_add_left (mul_le_mul_of_nonneg_left ((box s i).2.trans (nr i).2) y0.le) _
    · rw [sum_add_distrib,←mul_sum,mass,quota];dsimp only [q];field_simp;ring
  have cost : T≤average π (fun s=>energy A (fun i=>X i+y*g s i)):=by
    rw [←avg_constant π prob T];apply sum_le_sum;intro s _
    exact mul_le_mul_of_nonneg_left (bad.trans (beta_le cap (select s))) (prob.1 s)
  rw [mean_purchase_cost A tf.symmetry X R π prob g (q/a) y center] at cost
  have restore : (fun i=>1*N i+1*R i)=ν:=by funext i;dsimp only [R];ring
  have cross := form_add_right A X N R 1 1
  rw [restore] at cross
  have f : form A X R=form A ν X-form A N X:=by
    rw [form_symm tf.symmetry ν X,form_symm tf.symmetry N X]
    linarith only [cross]
  rw [f] at cost
  have act:=mul_le_mul_of_nonneg_right cost ap.le
  have charge : (energy A X+y*(q/a)*(form A ν X-form A N X)+y^2*average π (fun s=>energy A (g s)))*a=
      energy A X*a+y*q*(form A ν X-form A N X)+y^2*(a*average π (fun s=>energy A (g s))) := by field_simp;ring
  rw [charge] at act
  have paid:=mul_le_mul_of_nonneg_left bill (sq_nonneg y)
  apply le_of_mul_le_mul_left (a:=y^2) _ (sq_pos_of_pos y0)
  have lhs : y^2*((T-energy A X)/y^2*a)=(T-energy A X)*a:=by field_simp
  have rhs : y^2*(q*(form A ν X/y-z)+163/500*q^3)=
      y*q*(form A ν X-form A N X)+y^2*(163/500*q^3):=by dsimp only [z,N];field_simp;ring
  rw [lhs,rhs];linarith only [act,paid]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.cubic_reference_price
