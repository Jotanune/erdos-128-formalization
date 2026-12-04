import Rigidity_SupportTests
import Rigidity_SupportTable16
import Rigidity_SupportTable17
import Rigidity_SupportTable18
import Rigidity_SupportTable19
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_16 (k : Fin 8) : Realizes (active (128+k.val)) ↔ 128+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch16.mask128 (by decide +kernel)
  · exact dual_iff Batch16.mask129 (by decide +kernel)
  · exact primal_iff Batch16.mask130 (by decide +kernel)
  · exact dual_iff Batch16.mask131 (by decide +kernel)
  · exact dual_iff Batch16.mask132 (by decide +kernel)
  · exact dual_iff Batch16.mask133 (by decide +kernel)
  · exact dual_iff Batch16.mask134 (by decide +kernel)
  · exact dual_iff Batch16.mask135 (by decide +kernel)

theorem support_group_17 (k : Fin 8) : Realizes (active (136+k.val)) ↔ 136+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch17.mask136 (by decide +kernel)
  · exact dual_iff Batch17.mask137 (by decide +kernel)
  · exact dual_iff Batch17.mask138 (by decide +kernel)
  · exact dual_iff Batch17.mask139 (by decide +kernel)
  · exact dual_iff Batch17.mask140 (by decide +kernel)
  · exact dual_iff Batch17.mask141 (by decide +kernel)
  · exact dual_iff Batch17.mask142 (by decide +kernel)
  · exact dual_iff Batch17.mask143 (by decide +kernel)

theorem support_group_18 (k : Fin 8) : Realizes (active (144+k.val)) ↔ 144+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch18.mask144 (by decide +kernel)
  · exact dual_iff Batch18.mask145 (by decide +kernel)
  · exact primal_iff Batch18.mask146 (by decide +kernel)
  · exact dual_iff Batch18.mask147 (by decide +kernel)
  · exact dual_iff Batch18.mask148 (by decide +kernel)
  · exact dual_iff Batch18.mask149 (by decide +kernel)
  · exact dual_iff Batch18.mask150 (by decide +kernel)
  · exact dual_iff Batch18.mask151 (by decide +kernel)

theorem support_group_19 (k : Fin 8) : Realizes (active (152+k.val)) ↔ 152+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch19.mask152 (by decide +kernel)
  · exact dual_iff Batch19.mask153 (by decide +kernel)
  · exact dual_iff Batch19.mask154 (by decide +kernel)
  · exact dual_iff Batch19.mask155 (by decide +kernel)
  · exact dual_iff Batch19.mask156 (by decide +kernel)
  · exact dual_iff Batch19.mask157 (by decide +kernel)
  · exact dual_iff Batch19.mask158 (by decide +kernel)
  · exact dual_iff Batch19.mask159 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_16
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_17
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_18
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_19
