import Main_PhysicalDual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At every site, including zero degree, the two complementary purchases
give a division-free bound on the forbidden part of the price cell. Moving
the cost parameter to its upper endpoint only relaxes this bound. -/
theorem forest_site_ledger (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {x y T t : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (bad : T≤beta A (fun i=>X i+y*ν i))
    (endpt : t≤((T-energy A X)/y^2)/(1-1/(2*y))) :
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
    let C := (h*L+μ-t-k*p^2)/p
    let w i := max 0 (q-d i)
    (∀ i,d i*h*W i≤d i*(h-t)+C*w i-k*(w i)^2) ∧
    average ν (fun i=>(d i-r)^2)≤r*(s-r)+average ν (fun i=>(s-2*k*p)*w i-k*(w i)^2) ∧
    0≤average ν (fun i=>d i*(h*W i)-t*d i+C*w i-k*(w i)^2) := by
  intro p q k d W r L μ s h C w
  have y0 : 0<y := by linarith
  have p0 : 0<p := by dsimp [p];positivity
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have pq : p+q=1 := by dsimp [q];ring
  have sq : s*q=μ-k*p^2 := div_mul_cancel₀ _ q0.ne'
  have tq : t*q≤(T-energy A X)/y^2 := (le_div_iff₀ q0).mp endpt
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
  have buy i := physical_site A tf X ν xn law yp (v:=i) (by linarith only [mx,total]) bad
  let e (i : I) := form A (neighborMass A ν i) ν
  have low i (hi : d i≤q) : e i≤μ-k*(1-d i)^2 ∧ t*q≤exteriorBill μ (e i)
      (neighborField A ν c i) (h*L) 1 ((q-d i)/(1-d i)) := by
    rw [←mean,←field];exact ⟨((buy i).1 hi).1,tq.trans ((buy i).1 hi).2⟩
  have high i (hi : q≤d i) : e i≤d i*(μ-k*p^2)/q ∧ t*q*d i≤q*neighborField A ν c i := by
    rw [←field];exact ⟨((buy i).2 hi).1,(mul_le_mul_of_nonneg_right tq (q0.le.trans hi)).trans ((buy i).2 hi).2⟩
  have lower i := priced_tail pq p0 q0 (low i) (fun hi=>(high i hi).2)
  have scalar i : t*d i-C*w i+k*(w i)^2≤neighborField A ν c i := lower i
  have v := averaged_variance A tf.symmetry ν law p q k μ s pq sq q0
    (fun i hi=>(low i hi).1) (fun i hi=>(high i hi).1)
  have a := tail_average A tf.symmetry ν c law q k C t scalar
  refine ⟨fun i=>?_,v,?_⟩
  · have cap := price_cap A tf X ν xn law y0 i
    rw [mx] at cap
    change neighborField A ν c i≤d i*(h-c i) at cap
    rw [cval] at cap
    linarith only [scalar i,cap]
  · change 0≤∑ i,ν i*(d i*(h*W i)-t*d i+C*w i-k*(w i)^2)
    simp_rw [←cval];exact a
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.forest_site_ledger
