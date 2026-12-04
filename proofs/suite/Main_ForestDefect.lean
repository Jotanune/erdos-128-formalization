import Main_PhysicalDual
import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- On an adjacent pair the two small-shore neighbourhoods are disjoint.
Averaging with the oriented large-shore edge law bounds the price moment. -/
theorem crossing_defect_nonnegative (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {x : ℝ} (xp : 0<x) (mx : ∑ i,X i=x) :
    let d := row A ν
    let W i := row A X i/x
    0≤average ν (fun i=>d i*(1/2-W i)) := by
  intro d W
  have cap i : neighborField A ν W i≤d i*(1-W i) := by
    simpa only [mx,div_self xp.ne',W,d] using price_cap A tf X ν x0 law xp i
  have paid := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (cap i) (law.1 i))
  rw [neighbor_expectation A tf.symmetry] at paid
  change 0≤∑ i,ν i*(d i*(1/2-W i))
  have eq i : ν i*(d i*(1-W i))-ν i*d i*W i=2*(ν i*(d i*(1/2-W i))) := by ring
  have gap := sub_nonneg.mpr paid
  rw [←sum_sub_distrib] at gap
  change 0≤∑ i,(ν i*(d i*(1-W i))-ν i*d i*W i) at gap
  simp only [eq,←mul_sum] at gap
  linarith only [gap]

/-- Mean uncovered edge energy from the complementary purchases on the actual graph. -/
theorem crossing_defect_budget (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (t0 : 0≤T) (bad : T≤beta A (fun i=>X i+y*ν i)) :
    let p := 1/(2*y)
    let q := 1-p
    let d := row A ν
    let W i := row A X i/x
    let r := average ν d
    let h := x/y
    let target := ((T-energy A X)/y^2)/q
    let C := (h*average ν W+energy A ν-target-4*T*p^2)/p
    let n := average ν (fun i=>max 0 (q-d i))
    let J := average ν (fun i=>d i*(1/2-W i))
    0≤J ∧ h*J≤r*(h/2-target)+max 0 C*n := by
  intro p q d W r h target C n J
  have hp : 0<h := div_pos xp (by linarith)
  refine ⟨crossing_defect_nonnegative A tf X ν x0 law xp mx,?_⟩
  let v i := max 0 (q-d i)
  let a := target/h-1/2
  let f i := d i*(1/2-W i)-(C/h)*v i
  have raw := physical_dual A tf X ν x0 law xp yp mx total bad f 0 0 a 0 (1/h) (-a*r)
    le_rfl le_rfl (one_div_nonneg.mpr hp.le)
  dsimp only at raw
  have site i (_ : 0<ν i) :
      f i+a*(d i-r)+0*(W i-average ν W)+0*(((energy A ν-4*T*p^2)/q-2*(4*T)*p)*v i-4*T*(v i)^2-(d i-r)^2)
      -0*(if 1/2<W i then d i else 0)+(1/h)*(d i*(h*W i)-target*d i+C*v i-4*T*(v i)^2)≤ -a*r := by
    simp only [zero_mul,add_zero,sub_zero]
    calc _ = -a*r-(4*T*(v i)^2)/h := by dsimp [f,a];field_simp;ring
         _ ≤ -a*r := sub_le_self _ (div_nonneg (by positivity) hp.le)
  have estimate := raw site
  simp only [zero_mul,add_zero] at estimate
  have piece i : ν i*f i=ν i*(d i*(1/2-W i))-(C/h)*(ν i*v i) := by dsimp [f];ring
  have mean : average ν f=J-C/h*n := by
    change (∑ i,ν i*f i)=_ ;simp only [piece,sum_sub_distrib,←mul_sum];rfl
  rw [mean] at estimate
  have scaled := mul_le_mul_of_nonneg_left estimate hp.le
  have ih : h*(C/h)=C := by field_simp
  have ia : h*a=target-h/2 := by dsimp [a];field_simp;ring
  have lift := mul_le_mul_of_nonneg_right (le_max_right 0 C)
    (show 0≤n from sum_nonneg (fun i _=>mul_nonneg (law.1 i) (le_max_left _ _)))
  calc h*J = h*(J-C/h*n)+(h*(C/h))*n := by ring
       _ ≤ h*(-a*r)+C*n := by rw [ih];exact add_le_add_right scaled _
       _ = r*(h/2-target)+C*n := by rw [show h*(-a*r)= -(h*a)*r by ring,ia];ring
       _ ≤ _ := add_le_add_left lift _
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.crossing_defect_nonnegative
#print axioms SparseHalfSuite.Cuts.crossing_defect_budget
