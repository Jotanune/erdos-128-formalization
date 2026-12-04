import Main_ForestCovariance
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem physical_covariance_guard (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (mx : ∑ i,X i=x)
    (total : x+y=1) (t0 : 0≤T) (bad : T≤beta A (fun i=>X i+y*ν i))
    (flip : ∀ i,0<ν i → row A ν i≤row A X i/y) :
    let d := row A ν
    let W i := row A X i/x
    let p := 1/(2*y)
    let q := 1-p
    let r := average ν d
    let h := x/y
    let c i := row A X i/y
    let target := ((T-energy A X)/y^2)/q
    let C := (h*average ν W+energy A ν-target-4*T*p^2)/p
    let n := average ν (fun i=>max 0 (q-d i))
    let var := average ν (fun i=>(d i-r)^2)
    let k := max 0 (h-target-r)
    let lhs := r*(target-average ν c)-max 0 C*n-var
    q≤r → 0<lhs → 4*lhs^2≤k^2*var := by
  intro d W p q r h c target C n var k lhs band pos
  have y0 : 0<y := by linarith
  have convert i : h*W i=c i := by dsimp [h,W,c];field_simp;ring
  have j := (crossing_defect_budget A tf X ν x0 law xp yp mx total t0 bad).2
  let bill := average ν (fun i=>d i*c i)
  have pay : h*average ν (fun i=>d i*(1/2-W i))=h*r/2-bill := by
    change h*(∑ i,ν i*(d i*(1/2-W i)))=h*r/2-bill
    rw [mul_sum]
    have term i : h*(ν i*(d i*(1/2-W i)))=(h/2)*(ν i*d i)-ν i*(d i*c i) := by rw [←convert];ring
    simp only [term,sum_sub_distrib,←mul_sum]
    change h/2*r-bill=h*r/2-bill;ring
  change h*average ν (fun i=>d i*(1/2-W i))≤r*(h/2-target)+max 0 C*n at j
  rw [pay] at j
  let v := bill-r*average ν c-var
  have compare : lhs≤v := by dsimp only [lhs,v];nlinarith only [j]
  have pv := pos.trans_le compare
  have scalar := covariance_ceiling ν d c law flip (u:=h-target) (fun i _ big=>
    high_degree_price A tf X ν x0 law yp mx total bad i (band.trans big)) pv
  change 4*v^2≤k^2*var at scalar
  have mon := mul_self_le_mul_self pos.le compare
  nlinarith only [mon,scalar]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_covariance_guard
