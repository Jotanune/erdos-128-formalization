import Main_PriceDual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every evaluated dual row with these coefficients bounds its observable on
the actual graph. The parameters are computed before selecting a row. -/
theorem physical_dual (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (bad : T≤beta A (fun i=>X i+y*ν i))
    (obs : V I) (B K a e N ceiling : ℝ) (B0 : 0≤B) (K0 : 0≤K) (N0 : 0≤N) :
    let p := 1/(2*y)
    let q := 1-p
    let k := 4*T
    let d := row A ν
    let W i := row A X i/x
    let r := average ν d
    let L := average ν W
    let μ := energy A ν
    let s := (μ-k*p^2)/q
    let h := x/y
    let target := ((T-energy A X)/y^2)/q
    let C := (h*L+μ-target-k*p^2)/p
    let w i := max 0 (q-d i)
    let H i := (s-2*k*p)*w i-k*(w i)^2
    let Z i := d i*(h*W i)-target*d i+C*w i-k*(w i)^2
    (∀ i,0<ν i → obs i+a*(d i-r)+e*(W i-L)+B*(H i-(d i-r)^2)
      -K*(if 1/2<W i then d i else 0)+N*Z i≤ceiling) →
    average ν obs≤ceiling+B*(r*(s-r))+K*μ := by
  intro p q k d W r L μ s h target C w H Z cells
  have y0 : 0<y := by linarith
  have p0 : 0<p := by dsimp [p];positivity
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have pq : p+q=1 := by dsimp [q];ring
  have sq : s*q=μ-k*p^2 := div_mul_cancel₀ _ q0.ne'
  have tq : target*q=(T-energy A X)/y^2 := div_mul_cancel₀ _ q0.ne'
  let c i := row A X i/y
  have cval i : c i=h*W i := by dsimp [c,h,W];field_simp;ring
  have mean : form A ν X/y=h*L := by
    change (∑ i,ν i*row A X i)/y=h*(∑ i,ν i*W i)
    rw [div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl;intro i _
    have rel := cval i
    change row A X i/y=h*W i at rel
    rw [div_eq_mul_inv] at rel;linear_combination ν i*rel
  have field i : form A (neighborMass A ν i) X/y=neighborField A ν c i := by
    unfold neighborField form c;rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl;intro j _;ring
  have price (i : I) := physical_site A tf X ν x0 law yp (v:=i) (by linarith only [mx,total]) bad
  let en (i : I) := form A (neighborMass A ν i) ν
  have low i (hi : d i≤q) : en i≤μ-k*(1-d i)^2 ∧ target*q≤exteriorBill μ (en i)
      (neighborField A ν c i) (h*L) 1 ((q-d i)/(1-d i)) := by
    rw [tq,←mean,←field]
    exact (price i).1 hi
  have high i (hi : q≤d i) : en i≤d i*(μ-k*p^2)/q ∧ target*q*d i≤q*neighborField A ν c i := by
    rw [tq,←field]
    exact (price i).2 hi
  have variance := averaged_variance A tf.symmetry ν law p q k μ s pq sq q0
    (fun i hi=>(low i hi).1) (fun i hi=>(high i hi).1)
  have slack := tail_average A tf.symmetry ν c law q k C target
    (fun i=>priced_tail pq p0 q0 (low i) (fun hi=>(high i hi).2))
  have raw : 0≤average ν Z := by
    change 0≤∑ i,ν i*(d i*(h*W i)-target*d i+C*w i-k*(w i)^2)
    simp_rw [←cval];exact slack
  exact dual_budget ν law d W H Z obs r L (s-r) μ B K a e N ceiling B0 K0 N0 rfl rfl variance
    (high_price_budget A tf X ν x0 law mx xp) raw cells
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_dual
