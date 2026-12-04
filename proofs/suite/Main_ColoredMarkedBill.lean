import Main_ColoredSixLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

theorem product_separable {I J : Type} [Fintype I] [Fintype J] (w : V I) (v : V J)
    (f : V I) (g : V J) :
    average (productLaw w v) (fun p=>f p.1*g p.2)=average w f*average v g := by
  rw [product_average]
  change average w (fun i=>average v (fun j=>f i*g j))=_
  simp_rw [avg_scale]
  rw [show (fun i=>f i*average v g)=(fun i=>average v g*f i) by funext i;ring,avg_scale,mul_comm]

variable {I : Type} [Fintype I]
theorem six_conditional_bill (A : M I) (w : V I) (F : I→I×I→ℝ) :
    let π:=productLaw w w
    let f i:=w i*average π (F i)
    average (sample w 6) (fun u=>A (u 0) (u 1)*F (u 0) (u 2,u 3)*F (u 1) (u 4,u 5))=2*energy A f := by
  intro π f
  let G (q : PairTriple I):=A q.1.1 q.1.2*F q.1.1 q.2.1*F q.1.2 q.2.2
  change average (sample w 6) (G ∘ sixPairs I)=_
  rw [six_pair_average,product_average]
  have sub (e : I×I) : average (productLaw π π) (fun p=>G (e,p))=
      A e.1 e.2*average π (F e.1)*average π (F e.2) := by
    change average (productLaw π π) (fun p=>(A e.1 e.2*F e.1 p.1)*F e.2 p.2)=_
    rw [product_separable π π (fun k=>A e.1 e.2*F e.1 k) (F e.2),avg_scale]
  change average π (fun e=>average (productLaw π π) (fun p=>G (e,p)))=_
  simp_rw [sub];rw [product_average]
  unfold energy R4Rounding.cost form row
  have term i j : w i*(w j*(A i j*average π (F i)*average π (F j)))=f i*(A i j*f j):=by dsimp only [f];ring
  change (∑ i,w i*(∑ j,w j*(A i j*average π (F i)*average π (F j))))=2*((∑ i,f i * ∑ j,A i j * f j)/2)
  simp_rw [mul_sum,term];ring

theorem six_denominator (w : V I) (law : capacities w) (factor : V (I×I)) :
    average (sample w 6) (fun u=>factor (u 2,u 3)*factor (u 4,u 5))=(average (productLaw w w) factor)^2 := by
  have eq:=triple_factor w (fun _=>1) factor factor
  simpa only [one_mul,avg_constant _ (product_probability law law),sq] using eq

theorem six_physical_bill (A : M I) (w : V I) (hw : capacities w) (F : I→I×I→ℝ) (den : V (I×I))
    (f : V I) (hf : f∈halves w) {s T : ℝ} (bad : T≤beta A w)
    (scaled : ∀ i,w i*average (productLaw w w) (F i)=s*average (productLaw w w) den*f i) :
    0≤average (sample w 6) (fun u=>
      A (u 0) (u 1)*F (u 0) (u 2,u 3)*F (u 1) (u 4,u 5)/2-
        s^2*T*(den (u 2,u 3)*den (u 4,u 5))) := by
  let π:=productLaw w w
  let lhs (u : Fin 6→I):=A (u 0) (u 1)*F (u 0) (u 2,u 3)*F (u 1) (u 4,u 5)
  let rhs (u : Fin 6→I):=den (u 2,u 3)*den (u 4,u 5)
  change 0≤average (sample w 6) ((fun u=>(lhs u)/2)-(fun u=>s^2*T*rhs u))
  rw [map_sub,show (fun u=>lhs u/2)=(fun u=>(1/2:ℝ)*lhs u) by funext u;ring,avg_scale,avg_scale]
  have v:=six_conditional_bill A w F
  change average (sample w 6) lhs=2*energy A (fun i=>w i*average π (F i)) at v
  have same : (fun i=>w i*average π (F i))=(fun i=>(s*average π den)*f i):=funext scaled
  have scale (c : ℝ) : energy A (fun i=>c*f i)=c^2*energy A f:=by
    unfold energy R4Rounding.cost form row
    have line i : (∑ j,A i j*(c*f j))=c*∑ j,A i j*f j:=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
    have term i : c*f i*(c*∑ j,A i j*f j)=c^2*(f i*∑ j,A i j*f j):=by ring
    simp_rw [line,term,←mul_sum];ring
  rw [same,scale] at v
  have d : average (sample w 6) rhs=(average π den)^2:=six_denominator w hw den
  rw [v,d]
  nlinarith only [mul_nonneg (sq_nonneg (s*average π den)) (sub_nonneg.mpr (bad.trans (beta_le hw hf)))]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.product_separable
#print axioms SparseHalfSuite.ColoredCuts.six_conditional_bill
#print axioms SparseHalfSuite.ColoredCuts.six_denominator
#print axioms SparseHalfSuite.ColoredCuts.six_physical_bill
