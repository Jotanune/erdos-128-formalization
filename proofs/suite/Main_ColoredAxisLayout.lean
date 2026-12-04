import Main_ColoredAxisDefinitions
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

theorem axis_layout : disjointAxes axes0 ∧ disjointAxes axes1 ∧ (markedAtlas.rows.map Prod.fst).Nodup ∧ 0∉markedAtlas.rows.map Prod.fst ∧
  (ordinaryAtlas.rows.map Prod.fst).Nodup ∧ 0∉ordinaryAtlas.rows.map Prod.fst := by native_decide
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.axis_layout
