import Main_MarkedCross

open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing

noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Oriented contribution to the cost for two independent endpoints. -/
def charge {I J : Type} [Fintype I] [Fintype J] (π : V I) (ν : V J)
    (A : I → J → ℝ) (s : V I) (t : V J) :=
  average π (fun i => average ν (fun j => A i j * ((1+s i*t j)/2)))

theorem signed_block_bill (P : M X) (Q : M Y) (R : X→Y→ℝ) (π : V X) (ν : V Y)
    (x y : ℝ) (s : V X) (t : V Y) :
    signedCost (blockGraph P Q R) (mixedMass x y π ν) (Sum.elim s t) =
      x^2/2*charge π π P s s + y^2/2*charge ν ν Q t t + x*y*charge π ν R s t := by
  let k {I J : Type} (A : I→J→ℝ) (u : V I) (v : V J) (i : I) (j : J) :=
    A i j*((1+u i*v j)/2)
  have row {I J : Type} [Fintype J] (a : ℝ) (w : V J) (A : I→J→ℝ) (u : V I) (v : V J) (i : I) :
      (∑ j,A i j*(a*w j)*((1+u i*v j)/2))=a*average w (k A u v i) := by
    change _=a*(∑ j,w j*(A i j*((1+u i*v j)/2)))
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have coll {I : Type} [Fintype I] (w : V I) (a b c : ℝ) (f g : V I) :
      (∑ i,a*w i*(b*f i+c*g i))=a*b*average w f+a*c*average w g := by
    change _=a*b*(∑ i,w i*f i)+a*c*(∑ i,w i*g i)
    rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  let Rt (j : Y) (i : X) := R i j
  have rev : charge ν π Rt t s=charge π ν R s t := by
    unfold charge;rw [avg_swap];congr 1;funext i;congr 1;funext j;dsimp [Rt];ring
  rw [signed_cost_formula,Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  change ((∑ i,x*π i*((∑ j,P i j*(x*π j)*((1+s i*s j)/2))+
                     (∑ j,R i j*(y*ν j)*((1+s i*t j)/2))))+
          (∑ i,y*ν i*((∑ j,Rt i j*(x*π j)*((1+t i*s j)/2))+
                     (∑ j,Q i j*(y*ν j)*((1+t i*t j)/2)))))/2=_
  simp_rw [row,coll]
  change (x*x*charge π π P s s+x*y*charge π ν R s t+
      (y*x*charge ν π Rt t s+y*y*charge ν ν Q t t))/2=_
  rw [rev];ring

/-- The bias in the mixed block costs at most the product of the two mean absolute biases,
even when the second reference is degree-biased. -/
theorem crossing_bias (R : X→Y→Bool) (π : V X) (δ : V Y) (p : capacities π)
    (d : capacities δ) (m : V X) (h : V Y) :
    |average δ (fun u=>average π (fun a=>m a*signedBit (R a u)*h u))|≤
      average π (fun a=>|m a|)*average δ (fun u=>|h u|) := by
  have triangle {I : Type} [Fintype I] (w : V I) (w0 : ∀ i,0≤w i) (f : V I) :
      |average w f|≤average w (fun i=>|f i|) := by
    change |∑ i,w i*f i|≤∑ i,w i*|f i|
    simpa only [abs_mul,abs_of_nonneg (w0 _)] using
      (Finset.abs_sum_le_sum_abs (fun i=>w i*f i) (Finset.univ : Finset I))
  have ineq u : |average π (fun a=>m a*signedBit (R a u)*h u)|≤
      |h u| * average π (fun a=>|m a|) := by
    have unit a : |signedBit (R a u)|=1 := by cases e : R a u <;> norm_num [signedBit,bit,e]
    refine (triangle π p.1 _).trans_eq ?_
    simp_rw [abs_mul,unit,mul_one];rw [←avg_scale];congr 1;funext a;ring
  refine (triangle δ d.1 _).trans ?_
  have est := sum_le_sum (s:=univ) (fun u _=>mul_le_mul_of_nonneg_left (ineq u) (d.1 u))
  change _≤∑ u,δ u*(|h u| * average π (fun a=>|m a|)) at est
  simp_rw [←mul_assoc] at est;rw [←sum_mul] at est
  exact est.trans_eq (mul_comm _ _)

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.signed_block_bill
#print axioms SparseHalfSuite.Cuts.crossing_bias

