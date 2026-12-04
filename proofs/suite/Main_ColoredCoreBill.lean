import Main_ColoredCoreSigns
import Main_ColoredResidualSample
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem pair_conditional_draw (w : V I) (hw : capacities w) (g : I×I→I→ℝ) :
    average (sample w 6) (fun u=>g (u 0,u 1) (u 2))=average (productLaw w w) (fun p=>average w (g p)) := by
  let π:=productLaw w w
  let F (z : PairTriple I):=g z.1 z.2.1.1
  change average (sample w 6) (F ∘ sixPairs I)=_
  rw [six_pair_average,product_average]
  have cond (p : I×I) : average (productLaw π π) (fun q=>F (p,q))=average w (g p):=by
    rw [product_average]
    change average π (fun s=>average π (fun _=>g p s.1))=_
    simp_rw [avg_constant π (product_probability hw hw)]
    exact leading_mean w hw (g p)
  exact congrArg (average π) (funext cond)

def coreBill (A : M I) (S H : Finset I) (p : I×I) (b : I) :=
  if p.1∈H ∧ p.2∈H ∧ A p.1 p.2=1 then
    memberPay S b*((1/5:ℝ)-(1-A p.1 b)*(1-A p.2 b))/2 else 0

theorem core_reference_bill (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S : Finset I) :
    let H:=levelMark A w S (2/5)
    0≤average (sample w 5) (fun z=>coreBill A S H (z 0,z 1) (z 2)) := by
  intro H
  have pay (p : I×I):0≤average w (coreBill A S H p):=by
    by_cases active:p.1∈H ∧ p.2∈H ∧ A p.1 p.2=1
    · obtain ⟨hl,hr,edge⟩:=active
      have price (i : I) (mem : i∈H):(2/5)*value w S<row A (shore w S) i:=(mem_filter.mp mem).2
      have point (b : I) : w b*coreBill A S H p b=
          (A p.1 b*shore w S b + A p.2 b*shore w S b-(4/5)*shore w S b)/2 := by
        have dis:=tf.triangle p.1 p.2 b
        rw [edge,one_mul,tf.symmetry b p.1] at dis
        by_cases hit:b∈S
        · simp only [coreBill,if_pos (show p.1∈H ∧ p.2∈H ∧ A p.1 p.2=1 from ⟨hl,hr,edge⟩),memberPay,shore,if_pos hit,one_mul]
          linear_combination -(w b/2)*dis
        · simp [coreBill,hl,hr,edge,memberPay,shore,hit]
      change 0≤∑ b,w b*coreBill A S H p b
      simp_rw [point]
      have divide (f : V I) : (∑ i,f i/2)=(∑ i,f i)/2:=by simp only [div_eq_mul_inv,←sum_mul]
      rw [divide,sum_sub_distrib,sum_add_distrib,←mul_sum]
      have mass : (∑ i,shore w S i)=value w S:=by simp [value,shore]
      rw [mass]
      change 0≤(row A (shore w S) p.1+row A (shore w S) p.2-4/5*value w S)/2
      linarith only [price _ hl,price _ hr]
    · have zero : coreBill A S H p=(fun _=>0):=by funext b;simp [coreBill,active]
      rw [zero,avg_constant w hw]
  have entire : 0≤average (sample w 6) (fun u=>coreBill A S H (u 0,u 1) (u 2)):=by
    rw [pair_conditional_draw w hw];exact sum_nonneg (fun p _=>mul_nonneg ((product_probability hw hw).1 p) (pay p))
  exact (drop_last_draw w hw 5 (fun z=>coreBill A S H (z 0,z 1) (z 2))) ▸ entire
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pair_conditional_draw
#print axioms SparseHalfSuite.ColoredCuts.core_reference_bill
