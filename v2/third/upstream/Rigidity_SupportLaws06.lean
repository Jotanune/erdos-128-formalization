import Rigidity_SupportTests
import Rigidity_SupportTable24
import Rigidity_SupportTable25
import Rigidity_SupportTable26
import Rigidity_SupportTable27
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_24 (k : Fin 8) : Realizes (active (192+k.val)) ↔ 192+k.val∈viable := by
  fin_cases k
  · exact primal_iff Batch24.mask192 (by decide +kernel)
  · exact dual_iff Batch24.mask193 (by decide +kernel)
  · exact primal_iff Batch24.mask194 (by decide +kernel)
  · exact dual_iff Batch24.mask195 (by decide +kernel)
  · exact dual_iff Batch24.mask196 (by decide +kernel)
  · exact dual_iff Batch24.mask197 (by decide +kernel)
  · exact dual_iff Batch24.mask198 (by decide +kernel)
  · exact dual_iff Batch24.mask199 (by decide +kernel)

theorem support_group_25 (k : Fin 8) : Realizes (active (200+k.val)) ↔ 200+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch25.mask200 (by decide +kernel)
  · exact primal_iff Batch25.mask201 (by decide +kernel)
  · exact dual_iff Batch25.mask202 (by decide +kernel)
  · exact dual_iff Batch25.mask203 (by decide +kernel)
  · exact dual_iff Batch25.mask204 (by decide +kernel)
  · exact dual_iff Batch25.mask205 (by decide +kernel)
  · exact dual_iff Batch25.mask206 (by decide +kernel)
  · exact dual_iff Batch25.mask207 (by decide +kernel)

theorem support_group_26 (k : Fin 8) : Realizes (active (208+k.val)) ↔ 208+k.val∈viable := by
  fin_cases k
  · exact primal_iff Batch26.mask208 (by decide +kernel)
  · exact dual_iff Batch26.mask209 (by decide +kernel)
  · exact primal_iff Batch26.mask210 (by decide +kernel)
  · exact dual_iff Batch26.mask211 (by decide +kernel)
  · exact dual_iff Batch26.mask212 (by decide +kernel)
  · exact dual_iff Batch26.mask213 (by decide +kernel)
  · exact dual_iff Batch26.mask214 (by decide +kernel)
  · exact dual_iff Batch26.mask215 (by decide +kernel)

theorem support_group_27 (k : Fin 8) : Realizes (active (216+k.val)) ↔ 216+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch27.mask216 (by decide +kernel)
  · exact dual_iff Batch27.mask217 (by decide +kernel)
  · exact dual_iff Batch27.mask218 (by decide +kernel)
  · exact dual_iff Batch27.mask219 (by decide +kernel)
  · exact dual_iff Batch27.mask220 (by decide +kernel)
  · exact dual_iff Batch27.mask221 (by decide +kernel)
  · exact dual_iff Batch27.mask222 (by decide +kernel)
  · exact dual_iff Batch27.mask223 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_24
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_25
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_26
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_27
