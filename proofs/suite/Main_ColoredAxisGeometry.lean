import Main_ColoredAxisLayout
import Main_ColoredFastAxis
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def physicalAxes:Prop:=
  disjointAxes axes0 ∧ disjointAxes axes1 ∧ (markedAtlas.rows.map Prod.fst).Nodup ∧ 0∉markedAtlas.rows.map Prod.fst ∧
  (ordinaryAtlas.rows.map Prod.fst).Nodup ∧ 0∉ordinaryAtlas.rows.map Prod.fst ∧
  axes0.all plainAxisFits=true ∧ axes1.all markAxisFits=true
instance : Decidable physicalAxes:=by unfold physicalAxes;infer_instance
theorem axis_checked : axes0.all (safePlainFit baseAtlas geoAtlas ordinaryAtlas)=true ∧ axes1.all markAxisFits=true := by native_decide

theorem axis_factors : axes0.all plainAxisFits=true ∧ axes1.all markAxisFits=true := by
  have eq:safePlainFit baseAtlas geoAtlas ordinaryAtlas=plainAxisFits:=funext fast_axis_sound
  rw [←eq];exact axis_checked
theorem physical_axes : physicalAxes :=
  ⟨axis_layout.1,axis_layout.2.1,axis_layout.2.2.1,axis_layout.2.2.2.1,axis_layout.2.2.2.2.1,
    axis_layout.2.2.2.2.2,axis_factors⟩
theorem marked_axis (a:Axis) (used:a∈axes1):markAxisFits a=true:=
  List.all_eq_true.mp physical_axes.2.2.2.2.2.2.2 _ used

theorem plain_axis (a:Axis) (used:a∈axes0):plainAxisFits a=true:=
  List.all_eq_true.mp physical_axes.2.2.2.2.2.2.1 _ used
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.physical_axes
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_axis
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_axis

#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.axis_checked
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.axis_factors
