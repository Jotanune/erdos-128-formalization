import Main_ColoredSecondaryPurchase
import Main_ColoredFlipObservation
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def insidePrice (A : M I) (S : Finset I) : V (I×I):=diagPrice A S+diagPrice A Sᶜ
def classPair (A : M I) (P Q : Finset I) (ed : Bool) (p : I×I):ℝ:=
  if p.1∈P ∧ p.2∈Q ∧ decide (A p.1 p.2=1)=ed then 1 else 0
def liftedCut (A : M I) (S U V P Q : Finset I) (ed : Bool) (b : ℝ) :=
  independentProduct ((fun p=>b*(independentProduct (memberPay Sᶜ) (memberPay Sᶜ) p))-diagPrice A U-diagPrice A V)
    (classPair A P Q ed) ∘ fourPairs I

theorem lifted_cut_payoff (A : M I) (w : V I) (hw : capacities w) (S U V P Q : Finset I) (ed : Bool) (b : ℝ)
    (bill : energy A (shore w U)+energy A (shore w V)≤b*(value w Sᶜ)^2) :
    0≤average (sample w 4) (liftedCut A S U V P Q ed b) := by
  unfold liftedCut
  rw [four_pair_average,independent_mean,map_sub,map_sub,avg_scale,independent_mean,member_mass,diag_price_mean,diag_price_mean]
  apply mul_nonneg
  · linarith only [bill]
  · apply sum_nonneg;intro p _
    apply mul_nonneg ((product_probability hw hw).1 p)
    by_cases h : p.1∈P ∧ p.2∈Q ∧ decide (A p.1 p.2=1)=ed <;> simp [classPair,h]

theorem auxiliary_cut_changes (A : M I) (w : V I) (hw : capacities w) (S U V : Finset I)
    (minimal : ∀ F,insideCost A w S ≤ insideCost A w F) (small : value w U≤value w V) :
    (0≤average (sample w 4) (leading (memberPay V-memberPay U) ∘ Prod.fst ∘ fourPairs I)) ∧
    ∀ B : Finset I,0≤average (sample w 4) ((fun p : (I×I)×(I×I)=>(insidePrice A (S∪B)-insidePrice A S) p.1) ∘ fourPairs I) := by
  let π:=productLaw w w
  constructor
  · change 0≤average (sample w 4) ((fun p : (I×I)×(I×I)=>leading (memberPay V-memberPay U) p.1) ∘ fourPairs I)
    rw [four_pair_average,product_average]
    change 0≤average π (fun p=>average π (fun _=>leading (memberPay V-memberPay U) p))
    simp_rw [avg_constant π (product_probability hw hw)]
    rw [leading_mean w hw,map_sub,member_mass,member_mass];exact sub_nonneg.mpr small
  · intro B;rw [four_pair_average,product_average]
    change 0≤average π (fun p=>average π (fun _=>(insidePrice A (S∪B)-insidePrice A S) p))
    simp_rw [avg_constant π (product_probability hw hw)]
    change 0≤average π (insidePrice A (S∪B)-insidePrice A S)
    rw [map_sub];simp only [insidePrice,map_add,π,diag_price_mean]
    exact sub_nonneg.mpr (minimal (S∪B))
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.lifted_cut_payoff
#print axioms SparseHalfSuite.ColoredCuts.auxiliary_cut_changes
