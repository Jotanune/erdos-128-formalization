import Rigidity_SupportTests
import Rigidity_SupportTable12
import Rigidity_SupportTable13
import Rigidity_SupportTable14
import Rigidity_SupportTable15
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_12 (k : Fin 8) : Realizes (active (96+k.val)) ↔ 96+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch12.mask96 (by decide +kernel)
  · exact dual_iff Batch12.mask97 (by decide +kernel)
  · exact dual_iff Batch12.mask98 (by decide +kernel)
  · exact dual_iff Batch12.mask99 (by decide +kernel)
  · exact dual_iff Batch12.mask100 (by decide +kernel)
  · exact dual_iff Batch12.mask101 (by decide +kernel)
  · exact dual_iff Batch12.mask102 (by decide +kernel)
  · exact dual_iff Batch12.mask103 (by decide +kernel)

theorem support_group_13 (k : Fin 8) : Realizes (active (104+k.val)) ↔ 104+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch13.mask104 (by decide +kernel)
  · exact dual_iff Batch13.mask105 (by decide +kernel)
  · exact dual_iff Batch13.mask106 (by decide +kernel)
  · exact dual_iff Batch13.mask107 (by decide +kernel)
  · exact dual_iff Batch13.mask108 (by decide +kernel)
  · exact dual_iff Batch13.mask109 (by decide +kernel)
  · exact dual_iff Batch13.mask110 (by decide +kernel)
  · exact dual_iff Batch13.mask111 (by decide +kernel)

theorem support_group_14 (k : Fin 8) : Realizes (active (112+k.val)) ↔ 112+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch14.mask112 (by decide +kernel)
  · exact dual_iff Batch14.mask113 (by decide +kernel)
  · exact dual_iff Batch14.mask114 (by decide +kernel)
  · exact dual_iff Batch14.mask115 (by decide +kernel)
  · exact dual_iff Batch14.mask116 (by decide +kernel)
  · exact dual_iff Batch14.mask117 (by decide +kernel)
  · exact dual_iff Batch14.mask118 (by decide +kernel)
  · exact dual_iff Batch14.mask119 (by decide +kernel)

theorem support_group_15 (k : Fin 8) : Realizes (active (120+k.val)) ↔ 120+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch15.mask120 (by decide +kernel)
  · exact dual_iff Batch15.mask121 (by decide +kernel)
  · exact dual_iff Batch15.mask122 (by decide +kernel)
  · exact dual_iff Batch15.mask123 (by decide +kernel)
  · exact dual_iff Batch15.mask124 (by decide +kernel)
  · exact dual_iff Batch15.mask125 (by decide +kernel)
  · exact dual_iff Batch15.mask126 (by decide +kernel)
  · exact dual_iff Batch15.mask127 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_12
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_13
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_14
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_15
