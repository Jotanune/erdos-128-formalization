import Main_ColoredSmallFields
import Main_ColoredCoreBill
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

def shade (S H:Finset I) (s:Fin 3):Finset I:=if s=0 then S else if s=1 then H else Sᶜ\H

theorem observable_class {n:Nat} (E:I→I→Prop) [DecidableRel E] (S H:Finset I) (sub:H⊆Sᶜ)
    (u:Fin n→I) (i:Fin n) (s:Fin 3):
    (classUnit (auxObservation E S H u) s i:ℝ)=memberPay (shade S H s) (u i):=by
  by_cases x:u i∈S <;> by_cases y:u i∈H
  · exact False.elim ((mem_compl.mp (sub y)) x)
  all_goals fin_cases s <;> simp [shade,memberPay,classUnit,auxObservation,observation,flagBit,x,y]

omit [Fintype I] in
theorem observable_edge {n:Nat} (E:I→I→Prop) [DecidableRel E] (S H:Finset I) (u:Fin n→I)
    (i j:Fin n):(edgeUnit (auxObservation E S H u) i j:ℝ)=matrixOf E (u i) (u j):=by
  by_cases eq:E (u i) (u j) <;> simp [edgeUnit,auxObservation,observation,matrixOf,flagBit,eq]

theorem core_threshold_price (E:I→I→Prop) [DecidableRel E] (w:V I) (hw:capacities w)
    (S:Finset I) (m:Bool) (j:Fin 3) (e:Bool):
    let H:=levelMark (matrixOf E) w S (2/5)
    0≤average (sample w 5) (fun u=>(((CoreField.threshold m j e).num (auxObservation E S H u):Int):ℝ)/23500000):=by
  intro H
  have sub:H⊆Sᶜ:=filter_subset _ _
  have terms (u:Fin 5→I):
      (((CoreField.threshold m j e).num (auxObservation E S H u):Int):ℝ)/23500000=
        coreSignDraw E S H (shade S H j) m e (2/5) 0 1 2 u:=by
    simp only [core_threshold_form,observable_class E S H sub,observable_edge]
    let side:=if m then H else Sᶜ\H
    have root:shade S H (if m then 1 else 2)=side:=by cases m <;> simp [shade,side]
    have x:shade S H 0=S:=by simp [shade]
    have lev:memberPay S (u 1)*(matrixOf E (u 0) (u 1)-2/5)=levelField E S (2/5) (u 0) (u 1):=by
      by_cases p:u 1∈S <;> by_cases q:E (u 0) (u 1) <;> simp [memberPay,levelField,matrixOf,p,q,bit]
    have anchor:memberPay side (u 0)*memberPay (shade S H j) (u 2)*
        (eqUnit (decide (E (u 0) (u 2))) e:ℝ)=
        (if u 0∈side ∧ u 2∈shade S H j ∧ decide (E (u 0) (u 2))=e then (1:ℝ) else 0):=by
      by_cases a:u 0∈side <;> by_cases b:u 2∈shade S H j <;> by_cases c:decide (E (u 0) (u 2))=e <;>
        simp [memberPay,eqUnit,a,b,c]
    rw [root,x]
    change (if m then (1:ℝ) else -1)*memberPay side (u 0)*memberPay (shade S H j) (u 2)*
      (eqUnit (decide (E (u 0) (u 2))) e:ℝ)*memberPay S (u 1)*(matrixOf E (u 0) (u 1)-2/5)=_
    unfold coreSignDraw
    change _ = (if u 0∈side ∧ u 2∈shade S H j ∧ decide (E (u 0) (u 2))=e then (1:ℝ) else 0)*
      (signedPrice m*levelField E S (2/5) (u 0) (u 1))
    rw [←anchor,←lev]
    unfold signedPrice
    ring
  simp_rw [terms]
  exact core_threshold_rows E S _ w hw (2/5) m e

theorem projected_core_prices (E:I→I→Prop) [DecidableRel E] (tf:R4Sphere.TF (matrixOf E)) (w:V I)
    (hw:capacities w) (S:Finset I) (f:CoreField):
    let H:=levelMark (matrixOf E) w S (2/5)
    0≤average (sample w 5) (fun u=>((f.num (auxObservation E S H u):Int):ℝ)/23500000):=by
  intro H
  cases f with
  | threshold m j e=>exact core_threshold_price E w hw S m j e
  | pair=>
    have sub:H⊆Sᶜ:=filter_subset _ _
    have val (u:Fin 5→I):((CoreField.pair.num (auxObservation E S H u):Int):ℝ)/23500000=
        coreBill (matrixOf E) S H (u 0,u 1) (u 2):=by
      simp only [CoreField.num,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_one,
        observable_class E S H sub,observable_edge]
      by_cases a:u 0∈H <;> by_cases b:u 1∈H <;> by_cases x:u 2∈S <;> by_cases e:E (u 0) (u 1) <;>
        simp [coreBill,memberPay,shade,a,b,e,x,matrixOf]
      ring
    simp_rw [val]
    exact core_reference_bill (matrixOf E) tf w hw S
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.observable_class
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.observable_edge
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.core_threshold_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projected_core_prices
