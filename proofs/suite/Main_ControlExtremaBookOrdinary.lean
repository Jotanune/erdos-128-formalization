import Main_ControlExtremaBatchProof000
import Main_ControlExtremaBatchProof001
import Main_ControlExtremaBatchProof002
import Main_ControlExtremaBatchProof003
import Main_ControlExtremaBatchProof004
import Main_ControlExtremaBatchProof005
import Main_ControlExtremaBatchProof006
import Main_ControlExtremaBatchProof007
import Main_ControlExtremaBatchProof008
import Main_ControlExtremaBatchProof009
import Main_ControlExtremaBatchProof010
import Main_ControlExtremaBatchProof011
import Main_ControlExtremaBatchProof012
import Main_ControlExtremaBatchProof013
import Main_ControlExtremaBatchProof014
import Main_ControlExtremaBatchTail000
import Main_ControlExtremaBatchTail001
import Main_ControlExtremaBatchTail002
import Main_ControlExtremaBatchPivot059_00
import Main_ControlExtremaBatchCase006
namespace SparseHalfSuite.ControlExtrema
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem last_parameters : Fixed059.data.param=true := by decide +kernel
theorem last_pivots (j:Fixed059.data.Sites) : Fixed059.data.pivot j=true := by
  change Fin (23) at j
  fin_cases j
  · exact Fixed059.pivot00
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last0.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last1.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last2.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last2.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last2.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last2.checked _ (by decide +kernel)
  · exact pivot_group_sound _ Last2.checked _ (by decide +kernel)
theorem last_exact : Fixed059.data.betaValue=(5:ℝ)/288 :=
  TableRow.price_from_pivots _ last_parameters last_pivots
theorem fixed_costs (j : Fin 60) : (fixedControl j).betaValue=((fixedControl j).num:ℝ)/((fixedControl j).den:ℝ) := by
  fin_cases j
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact Fixed006.exact_fraction
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls1.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls2.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls2.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls2.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls3.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls4.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls5.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls5.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls6.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls6.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls7.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls7.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls8.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls9.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls9.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls9.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls9.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls0.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls10.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls11.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls11.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls11.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls11.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls11.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls12.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls12.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls12.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls12.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls13.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls14.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls14.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls14.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls14.checked _ (by decide +kernel))
  · exact TableRow.price_from_packet _ (group_sound Controls14.checked _ (by decide +kernel))
  · exact last_exact
end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.last_parameters
#print axioms SparseHalfSuite.ControlExtrema.last_pivots
#print axioms SparseHalfSuite.ControlExtrema.last_exact
#print axioms SparseHalfSuite.ControlExtrema.fixed_costs
