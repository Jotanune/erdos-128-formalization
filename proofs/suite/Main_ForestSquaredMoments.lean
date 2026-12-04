import Main_ForestVariance
import Main_ForestDefect
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem square_of_mean (ν f : V I) (law : capacities ν) :
    (average ν f)^2≤average ν (fun i=>(f i)^2) := by
  let m := average ν f
  have v := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (law.1 i) (sq_nonneg (f i-m)))
  have piece i : ν i*(f i-m)^2=ν i*(f i)^2-(2*m)*(ν i*f i)+m^2*ν i := by ring
  simp only [piece,sum_sub_distrib,sum_add_distrib,←mul_sum,law.2,mul_one] at v
  change 0≤average ν (fun i=>(f i)^2)-2*m*m+m^2 at v
  change m^2≤_;nlinarith only [v]

theorem squared_purchase_bounds (ν d W : V I) (law : capacities ν) {q k p s target h C : ℝ} (k0 : 0≤k) :
    let w i := max 0 (q-d i)
    let n := average ν w
    let r := average ν d
    let J := average ν (fun i=>d i*(1/2-W i))
    average ν (fun i=>(d i-r)^2)≤r*(s-r)+average ν (fun i=>(s-2*k*p)*w i-k*(w i)^2) →
    0≤average ν (fun i=>d i*(h*W i)-target*d i+C*w i-k*(w i)^2) →
    (4+k)*n^2+(4*(r-q)-(s-2*k*p))*n≤r*(s-r) ∧ h*J≤r*(h/2-target)+C*n-k*n^2 := by
  intro w n r J var price
  let m := average ν (fun i=>(w i)^2)
  have convex := mul_le_mul_of_nonneg_left (square_of_mean ν w law) k0
  change k*n^2≤k*m at convex
  have floor := negative_part_moment ν d law q
  change 4*n^2+4*(r-q)*n≤average ν (fun i=>(d i-r)^2) at floor
  have H i : ν i*((s-2*k*p)*w i-k*(w i)^2)=(s-2*k*p)*(ν i*w i)-k*(ν i*(w i)^2) := by ring
  have bill : average ν (fun i=>(s-2*k*p)*w i-k*(w i)^2)=(s-2*k*p)*n-k*m := by
    change (∑ i,ν i*((s-2*k*p)*w i-k*(w i)^2))=_
    simp only [H,sum_sub_distrib,←mul_sum];rfl
  rw [bill] at var
  have Z i : ν i*(d i*(h*W i)-target*d i+C*w i-k*(w i)^2)=
      (h/2-target)*(ν i*d i)-h*(ν i*(d i*(1/2-W i)))+C*(ν i*w i)-k*(ν i*(w i)^2) := by ring
  change 0≤∑ i,ν i*(d i*(h*W i)-target*d i+C*w i-k*(w i)^2) at price
  simp only [Z,sum_sub_distrib,sum_add_distrib,←mul_sum] at price
  change 0≤(h/2-target)*r-h*J+C*n-k*m at price
  exact ⟨by nlinarith only [floor,var,convex],by nlinarith only [price,convex]⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.square_of_mean
#print axioms SparseHalfSuite.Cuts.squared_purchase_bounds
