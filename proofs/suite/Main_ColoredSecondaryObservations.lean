import Main_ColoredSecondaryQuotas
import Main_ColoredSecondaryCuts
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

theorem member_complement (S:Finset I) (i:I):memberPay Sᶜ i=1-memberPay S i:=by
  by_cases h:i∈S <;> simp [memberPay,h]

omit [Fintype I] [DecidableEq I] in
theorem edge_decision (E:I→I→Prop) [DecidableRel E] (i j:I):decide (matrixOf E i j=1)=decide (E i j):=by
  by_cases a:E i j <;> simp [a,matrixOf]

omit [Fintype I] in
theorem class_pair_product (E:I→I→Prop) [DecidableRel E] (P Q:Finset I) (e:Bool) (i j:I):
    classPair (matrixOf E) P Q e (i,j)=memberPay P i*memberPay Q j*(eqUnit (decide (E i j)) e:ℝ):=by
  by_cases a:i∈P <;> by_cases b:j∈Q <;> by_cases c:decide (E i j)=e <;>
    simp [classPair,memberPay,eqUnit,edge_decision,a,b,c]

theorem cut_on_shore (E:I→I→Prop) [DecidableRel E] (S U V:Finset I) (parts:U∪V=Sᶜ)
    (dis:Disjoint U V) (small:Bool) (p q:Fin 3) (e:Bool) (u:Fin 4→I):
    (((SubcutField.cut small p q e).num (auxObservation E S U u):Int):ℝ)/23500000=
      liftedCut (matrixOf E) S U V (shade S U p) (shade S U q) e (if small then 1/25 else 2/47) u:=by
  obtain ⟨sub,eq⟩:=shade_partition S U V parts dis
  have x:shade S U 0=S:=by simp [shade]
  have m:shade S U 1=U:=by simp [shade]
  have pairs (v:Fin 4→I):fourPairs I v=((v 0,v 1),(v 2,v 3)):=rfl
  rw [secondary_cut_form]
  simp only [observable_class E S U sub,observable_edge,eq,x,m,liftedCut,Function.comp_apply,pairs,Pi.sub_apply,
    independentProduct,diagPrice,pair_as_product,class_pair_product,member_complement]
  simp only [auxObservation,observation]
  ring

theorem flip_on_shore (E:I→I→Prop) [DecidableRel E] (S U V:Finset I) (parts:U∪V=Sᶜ)
    (dis:Disjoint U V) (other:Bool) (s:Fin 3) (e:Bool) (u:Fin 4→I):
    (((SubcutField.flip other s e).num (auxObservation E S U u):Int):ℝ)/23500000=
      refFlip (matrixOf E) (if other then V else U) (if other then U else V) (shade S U s) e u:=by
  obtain ⟨sub,eq⟩:=shade_partition S U V parts dis
  have m:shade S U 1=U:=by simp [shade]
  have ref:memberPay (shade S U s) (u 2)*(eqUnit (decide (E (u 0) (u 2))) e:ℝ)=
      if u 2∈shade S U s ∧ decide (E (u 0) (u 2))=e then (1:ℝ) else 0:=by
    by_cases c:u 2∈shade S U s <;> by_cases b:decide (E (u 0) (u 2))=e <;> simp [memberPay,eqUnit,c,b]
  cases other <;>
    simp only [SubcutField.num,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Bool.false_eq_true,if_false,if_true,
      observable_class E S U sub,observable_edge,eq,m,refFlip,edge_decision,←ref] <;> simp only [auxObservation,observation] <;> ring

theorem cubic_on_shore (E:I→I→Prop) [DecidableRel E] (S U:Finset I) (sub:U⊆Sᶜ) (side:Bool) (u:Fin 4→I):
    (((SubcutField.cubic side).num (auxObservation E S U u):Int):ℝ)/23500000=
      secondaryCubic (matrixOf E) U (489/20000) side u:=by
  have m:shade S U 1=U:=by simp [shade]
  cases side <;> simp only [SubcutField.num,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat,
    Bool.false_eq_true,if_false,if_true,observable_class E S U sub,observable_edge,secondaryCubic,Pi.sub_apply,
    pair_as_product,member_complement,m] <;> ring

theorem smaller_on_shore (E:I→I→Prop) [DecidableRel E] (S U V:Finset I) (parts:U∪V=Sᶜ)
    (dis:Disjoint U V) (u:Fin 4→I):
    ((SubcutField.smaller.num (auxObservation E S U u):Int):ℝ)/23500000=memberPay V (u 0)-memberPay U (u 0):=by
  obtain ⟨sub,eq⟩:=shade_partition S U V parts dis
  have m:shade S U 1=U:=by simp [shade]
  simp only [SubcutField.num,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,observable_class E S U sub,eq,m];ring
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.member_complement
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.edge_decision
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.class_pair_product
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.cut_on_shore
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flip_on_shore
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.cubic_on_shore
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.smaller_on_shore
