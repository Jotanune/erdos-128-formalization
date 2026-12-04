import Main_ColoredMarkedFeatures
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem actual_buy_rows (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ)
    (w : V I) (hw : capacities w) (chosen complement : Bool) (h T : ℝ) (bad : T≤beta (matrixOf E) w)
    (small : value w S<1/2) (room : 1/2-value w S≤value w (cohortSites S U chosen)) (h0 : 0≤h) (h2 : h≤2) :
    0≤average (sample w 6) (fun z=>buyFeature chosen complement h T (markObservation E S U z)) := by
  let X:=memberPay S
  let Y:=memberPay Sᶜ
  let B:=memberPay (cohortSites S U chosen)
  let k:=1/2-value w S
  have xMass : average w X=value w S:=member_mass _ _
  have yMass : average w X+average w Y=1 :=by rw [←map_add,show X+Y=(fun _=>1) from funext (member_unit S),avg_constant w hw]
  have bMass : average w B=value w (cohortSites S U chosen):=member_mass _ _
  have kp : 0<k:=sub_pos.mpr small
  have includeSide : cohortSites S U chosen⊆Sᶜ:=by cases chosen with
    | false=>exact sdiff_subset
    | true=>exact inside
  have both:=paired_purchase_rows (matrixOf E) w X Y B hw (member_nonneg _) (member_nonneg _) (member_nonneg _)
    (member_le includeSide) (member_unit _) (y:=average w Y) (m:=average w B) (k:=k) rfl rfl
    (by dsimp only [k];linarith only [xMass]) (by linarith only [xMass,yMass,small]) (kp.trans_le (room.trans_eq bMass.symm))
    kp.le (by dsimp only [k];linarith only [xMass,yMass]) (room.trans_eq bMass.symm) h0 h2 bad
  simp_rw [observed_purchase E S U inside];cases complement
  · exact both.1
  · exact both.2

theorem actual_sat_rows (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ)
    (w : V I) (hw : capacities w) (complement : Bool) (T : ℝ) (bad : T≤beta (matrixOf E) w)
    (small : value w U≤1/2-value w S) (room : 1/2-value w S<value w (Sᶜ\U)) :
    0≤average (sample w 6) (fun z=>saturationFeature complement T (markObservation E S U z)) := by
  let X:=memberPay S
  let Y:=memberPay Sᶜ
  let B:=memberPay U
  let R:=memberPay (Sᶜ\U)
  let k:=1/2-value w S
  have xMass : average w X=value w S:=member_mass _ _
  have yMass : average w X+average w Y=1:=by rw [←map_add,show X+Y=(fun _=>1) from funext (member_unit S),avg_constant w hw]
  have bp : 0≤value w U:=sum_nonneg (fun i _=>hw.1 i)
  have both:=saturated_rows (matrixOf E) w X B R (Y-X) hw (member_nonneg _) (member_nonneg _) (member_nonneg _)
    (marked_partition inside) (member_mass w U) (member_mass w (Sᶜ\U)) (k:=k)
    (by rw [map_sub];dsimp only [k];linarith only [xMass,yMass])
    (by dsimp only [k];linarith only [xMass]) small (by linarith only [room,bp,small])
    (by dsimp only [k];linarith only [room,bp]) bad
  simp_rw [observed_saturation E S U inside];cases complement
  · exact both.1
  · exact both.2

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.actual_buy_rows
#print axioms SparseHalfSuite.ColoredCuts.actual_sat_rows
