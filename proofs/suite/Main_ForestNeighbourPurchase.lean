import Main_ForestResidual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem neighbourhood_mass_cap (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y T : ℝ} (yp : 0<y) (mass : ∑ i,X i=1-y)
    (positive : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i)) (b : I) :
    row A ν b < 1/(2*y) := by
  by_contra! h
  let l := row A ν b
  let p := 1/(2*y)
  have p0 : 0<p := by dsimp [p];positivity
  have lp : 0<l := p0.trans_le h
  have unity := div_mul_cancel₀ p lp.ne'
  have test := paired_profiles A tf X ν x0 law yp mass bad b (p/l) 0
    (div_nonneg p0.le lp.le) ((div_le_one lp).mpr h) le_rfl zero_le_one
  have roof := (test (by change p/l*l+0*(1-l)=p;linarith only [unity])).1
  simp only [priceBill,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] at roof
  exact (not_lt_of_ge roof) (div_pos positive (sq_pos_of_pos yp))

/-- If both parts can supply the complementary quota, choose each part with probability
equal to its mass. The price terms add back to the total crossing price. -/
theorem neighbourhood_pair_purchase (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y T : ℝ} (yp : 1/2<y) (mass : ∑ i,X i=1-y)
    (t0 : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i)) (b : I)
    (room : 1-1/(2*y)≤row A ν b) :
    let l := row A ν b
    let q := 1-1/(2*y)
    let J := energy A (fun j=>ν j-neighborMass A ν b j)
    ((T-energy A X)/y^2)/q≤form A ν X/y+q*(J/(1-l)) := by
  intro l q J
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have upper := neighbourhood_mass_cap A tf X ν x0 law y0 mass t0 bad b
  have room2 : q≤1-l := by dsimp [q,l];linarith
  have l0 : 0<l := q0.trans_le room
  have rem : 0<1-l := q0.trans_le room2
  let a := q/l
  let c := q/(1-l)
  have a0 : 0≤a := div_nonneg q0.le l0.le
  have a1 : a≤1 := (div_le_one l0).mpr room
  have c0 : 0≤c := div_nonneg q0.le rem.le
  have c1 : c≤1 := (div_le_one rem).mpr room2
  have ax : a*l=q := div_mul_cancel₀ _ l0.ne'
  have cx : c*(1-l)=q := div_mul_cancel₀ _ rem.ne'
  let z := form A (neighborMass A ν b) X/y
  let total := form A ν X/y
  let pay := (T-energy A X)/y^2
  have first := paired_profiles A tf X ν x0 law y0 mass bad b (1-a) 1
    (by linarith) (by linarith) zero_le_one le_rfl
  have second := paired_profiles A tf X ν x0 law y0 mass bad b 1 (1-c)
    zero_le_one le_rfl (by linarith) (by linarith)
  have one := (first (by change (1-a)*l+1*(1-l)=1/(2*y);dsimp [q] at ax;linarith only [ax])).2
  have two := (second (by change 1*l+(1-c)*(1-l)=1/(2*y);dsimp [q] at cx;linarith only [cx])).2
  have eq := (residual_energy A tf ν b).1
  change J=energy A ν-form A (neighborMass A ν b) ν at eq
  have one' : pay≤a*z := by simpa [pay,z,exteriorBill,priceBill] using one
  have two' : pay≤c^2*J+c*(total-z) := by simpa [eq,pay,total,z,exteriorBill,priceBill] using two
  have o := mul_le_mul_of_nonneg_right one' l0.le
  have t := mul_le_mul_of_nonneg_right two' rem.le
  have ot : a*z*l=q*z := by rw [←ax];ring
  have tt : (c^2*J+c*(total-z))*(1-l)=q*(c*J+total-z) := by rw [←cx];ring
  rw [ot] at o;rw [tt] at t
  apply (div_le_iff₀ q0).mpr
  change pay≤(total+q*(J/(1-l)))*q
  rw [show q*(J/(1-l))=c*J by dsimp [c];ring]
  nlinarith only [o,t]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbourhood_mass_cap
#print axioms SparseHalfSuite.Cuts.neighbourhood_pair_purchase
