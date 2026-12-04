import Rigidity_SupportTests
import Rigidity_SupportTable20
import Rigidity_SupportTable21
import Rigidity_SupportTable22
import Rigidity_SupportTable23
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_20 (k : Fin 8) : Realizes (active (160+k.val)) ↔ 160+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch20.mask160 (by decide +kernel)
  · exact dual_iff Batch20.mask161 (by decide +kernel)
  · exact dual_iff Batch20.mask162 (by decide +kernel)
  · exact dual_iff Batch20.mask163 (by decide +kernel)
  · exact dual_iff Batch20.mask164 (by decide +kernel)
  · exact dual_iff Batch20.mask165 (by decide +kernel)
  · exact dual_iff Batch20.mask166 (by decide +kernel)
  · exact dual_iff Batch20.mask167 (by decide +kernel)

theorem support_group_21 (k : Fin 8) : Realizes (active (168+k.val)) ↔ 168+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch21.mask168 (by decide +kernel)
  · exact dual_iff Batch21.mask169 (by decide +kernel)
  · exact dual_iff Batch21.mask170 (by decide +kernel)
  · exact dual_iff Batch21.mask171 (by decide +kernel)
  · exact dual_iff Batch21.mask172 (by decide +kernel)
  · exact dual_iff Batch21.mask173 (by decide +kernel)
  · exact dual_iff Batch21.mask174 (by decide +kernel)
  · exact dual_iff Batch21.mask175 (by decide +kernel)

theorem support_group_22 (k : Fin 8) : Realizes (active (176+k.val)) ↔ 176+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch22.mask176 (by decide +kernel)
  · exact dual_iff Batch22.mask177 (by decide +kernel)
  · exact dual_iff Batch22.mask178 (by decide +kernel)
  · exact dual_iff Batch22.mask179 (by decide +kernel)
  · exact dual_iff Batch22.mask180 (by decide +kernel)
  · exact dual_iff Batch22.mask181 (by decide +kernel)
  · exact dual_iff Batch22.mask182 (by decide +kernel)
  · exact dual_iff Batch22.mask183 (by decide +kernel)

theorem support_group_23 (k : Fin 8) : Realizes (active (184+k.val)) ↔ 184+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch23.mask184 (by decide +kernel)
  · exact dual_iff Batch23.mask185 (by decide +kernel)
  · exact dual_iff Batch23.mask186 (by decide +kernel)
  · exact dual_iff Batch23.mask187 (by decide +kernel)
  · exact dual_iff Batch23.mask188 (by decide +kernel)
  · exact dual_iff Batch23.mask189 (by decide +kernel)
  · exact dual_iff Batch23.mask190 (by decide +kernel)
  · exact dual_iff Batch23.mask191 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_20
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_21
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_22
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_23
