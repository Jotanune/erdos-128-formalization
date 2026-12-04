import Main_ForestNeighbourGuard
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem high_degree_price (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {x y T : ℝ} (yp : 1/2<y) (mx : ∑ i,X i=x)
    (total : x+y=1) (bad : T≤beta A (fun i=>X i+y*ν i)) (i : I)
    (high : 1-1/(2*y)≤row A ν i) :
    let q := 1-1/(2*y)
    let target := ((T-energy A X)/y^2)/q
    row A X i/y≤x/y-target := by
  intro q target
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  let d := row A ν i
  let c j := row A X j/y
  have d0 : 0<d := q0.trans_le high
  have id : form A (neighborMass A ν i) X/y=neighborField A ν c i := by
    unfold neighborField form c;rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl;intro j _;ring
  have cap := price_cap A tf X ν x0 law y0 i
  rw [mx] at cap
  have buy := ((physical_site A tf X ν x0 law yp (by linarith only [mx,total]) bad i).2 high).2
  change (T-energy A X)/y^2*d≤q*(form A (neighborMass A ν i) X/y) at buy
  rw [id,←show target*q=(T-energy A X)/y^2 from div_mul_cancel₀ _ q0.ne'] at buy
  have left : target*d≤neighborField A ν c i := by
    apply le_of_mul_le_mul_left (a:=q) _ q0
    linarith only [buy,show target*q*d=q*(target*d) by ring]
  have z : target*d≤(x/y-c i)*d := by
    rw [mul_comm (x/y-c i)];exact left.trans cap
  linarith only [le_of_mul_le_mul_right z d0]

theorem minimum_support_price (A : M I) (tf : R4Sphere.TF A) (w : V I) (S : Finset I)
    (minimum : ∀ t,insideCost A w S ≤ insideCost A w t) {x y : ℝ} (xp : 0<x) (yp : 0<y) :
    let X := shore w S
    let ν i := shore w Sᶜ i/y
    ∀ i,0<ν i → row A ν i≤row A X i/y := by
  intro X ν i pos
  have z := support_guard A tf.symmetry tf.diagonal w S minimum xp yp i pos
  have restore : y*(row A (shore w Sᶜ) i/y)=row A (shore w Sᶜ) i := by field_simp
  have cost : x*(row A (shore w S) i/x)=row A (shore w S) i := by field_simp
  rw [restore,cost] at z
  have norm : row A ν i=row A (shore w Sᶜ) i/y := by
    unfold row ν;rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro j _;ring
  rw [norm];exact div_le_div_of_nonneg_right z yp.le

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.high_degree_price
#print axioms SparseHalfSuite.Cuts.minimum_support_price
