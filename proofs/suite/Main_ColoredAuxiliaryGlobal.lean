import Main_ColoredSecondaryObservations
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

def memberUnit (A:Finset I) (i:I):Int:=if i∈A then 1 else 0

omit [Fintype I] in
theorem member_exactly (A:Finset I) (i:I):(memberUnit A i:ℝ)=memberPay A i:=by
  by_cases a:i∈A <;> simp [memberUnit,memberPay,a]

theorem class_integer {n:Nat} (E:I→I→Prop) [DecidableRel E] (S U:Finset I) (sub:U⊆Sᶜ)
    (u:Fin n→I) (i:Fin n) (s:Fin 3):classUnit (auxObservation E S U u) s i=memberUnit (shade S U s) (u i):=by
  have eq:=observable_class E S U sub u i s
  rw [←member_exactly] at eq
  exact_mod_cast eq

theorem union_price (S U:Finset I) (sub:U⊆Sᶜ) (v:I):memberUnit S v+memberUnit U v=memberUnit (S∪U) v:=by
  by_cases x:v∈S <;> by_cases y:v∈U
  · exact False.elim ((mem_compl.mp (sub y)) x)
  all_goals simp [memberUnit,x,y]

theorem inside_product (A:M I) (B:Finset I) (u v:I):
    insidePrice A B (u,v)=A u v*(eqUnit (memberUnit B u) (memberUnit B v):ℝ)/2:=by
  by_cases a:u∈B <;> by_cases b:v∈B <;> simp [insidePrice,diagPrice,pairSame,eqUnit,memberUnit,a,b]

theorem global_on_shore (E:I→I→Prop) [DecidableRel E] (S U V:Finset I) (parts:U∪V=Sᶜ)
    (dis:Disjoint U V) (side:Bool) (z:Fin 4→I):
    (((SubcutField.global side).num (auxObservation E S U z):Int):ℝ)/23500000=
      insidePrice (matrixOf E) (S∪(if side then V else U)) (z 0,z 1)-insidePrice (matrixOf E) S (z 0,z 1):=by
  obtain ⟨sub,eq⟩:=shade_partition S U V parts dis
  have subV:V⊆Sᶜ:=by rw [←parts];exact subset_union_right
  have x:shade S U 0=S:=by simp [shade]
  have m:shade S U 1=U:=by simp [shade]
  cases side <;>
    simp only [SubcutField.num,Bool.false_eq_true,if_false,if_true,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,
      observable_edge,class_integer E S U sub,eq,x,m,union_price S U sub,union_price S V subV,inside_product] <;> ring
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.member_exactly
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.class_integer
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.union_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.inside_product
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.global_on_shore
