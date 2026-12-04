import Main_RandomCuts
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_constant (π : V X) (p : capacities π) (c : ℝ) : average π (fun _=>c)=c := by
  change (∑ i,π i*c)=c;rw [←sum_mul,p.2,one_mul]

theorem avg_scale (π : V X) (f : V X) (c : ℝ) : average π (fun i=>c*f i)=c*average π f :=
  (average π).map_smul c f

theorem avg_swap (π : V X) (ν : V Y) (F : X→Y→ℝ) :
    average π (fun i=>average ν (F i))=average ν (fun j=>average π (fun i=>F i j)) := by
  change (∑ i,π i*(∑ j,ν j*F i j))=∑ j,ν j*(∑ i,π i*F i j)
  simp_rw [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _;ring

/- Average crossing charge conditioned on the two marked vertices of the large shore.
The signs on the endpoints are opposite precisely when their product below is positive. -/
omit [Fintype Y] in theorem crossing_at (π : V X) (prob : capacities π) (S : X→Y→ℝ) (u v : Y) :
    let h j := average π (fun e=>S e j)
    let K := average π (fun b=>S b u*S b v)
    average π (fun b=>average π (fun e=>(1+S e v)/2*((1-S b v*S b u*S e u)/2)))=
      (1+h v-K*(h u+K))/4 := by
  let h j := average π (fun e=>S e j)
  let K := average π (fun b=>S b u*S b v)
  have inner (b : X) :
      average π (fun e=>(1+S e v)/2*((1-S b v*S b u*S e u)/2))=
      (1+h v)/4-(S b u*S b v)*((h u+K)/4) := by
    let a := S b u*S b v
    have eq : (fun e=>(1+S e v)/2*((1-S b v*S b u*S e u)/2))=
        (fun _ : X=>(1/4:ℝ))+(fun e=>(1/4)*S e v)-(fun e=>(a/4)*S e u)-(fun e=>(a/4)*(S e u*S e v)) := by
      funext e;dsimp [a];ring
    rw [eq,map_sub,map_sub,map_add,avg_constant π prob,avg_scale,avg_scale,avg_scale]
    dsimp only [h,K,a];ring
  change _=(1+h v-K*(h u+K))/4
  simp_rw [inner]
  have eq : (fun b=>(1+h v)/4-S b u*S b v*((h u+K)/4))=
      (fun _ : X=>(1+h v)/4)-(fun b=>((h u+K)/4)*(S b u*S b v)) := by funext b;dsimp;ring
  rw [eq,map_sub,avg_constant π prob,avg_scale];dsimp only [K];ring

theorem bias_average (π : V X) (ν : V Y) (S : X→Y→ℝ) (u : Y) :
    average ν (fun v=>average π (fun b=>S b u*S b v))=
      average π (fun b=>S b u*average ν (S b)) := by
  rw [avg_swap];simp_rw [avg_scale]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.avg_constant
#print axioms SparseHalfSuite.Cuts.avg_scale
#print axioms SparseHalfSuite.Cuts.avg_swap
#print axioms SparseHalfSuite.Cuts.crossing_at
#print axioms SparseHalfSuite.Cuts.bias_average
