import Rigidity_SupportTests
import Rigidity_SupportTable28
import Rigidity_SupportTable29
import Rigidity_SupportTable30
import Rigidity_SupportTable31
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_28 (k : Fin 8) : Realizes (active (224+k.val)) ↔ 224+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch28.mask224 (by decide +kernel)
  · exact dual_iff Batch28.mask225 (by decide +kernel)
  · exact dual_iff Batch28.mask226 (by decide +kernel)
  · exact dual_iff Batch28.mask227 (by decide +kernel)
  · exact primal_iff Batch28.mask228 (by decide +kernel)
  · exact dual_iff Batch28.mask229 (by decide +kernel)
  · exact dual_iff Batch28.mask230 (by decide +kernel)
  · exact dual_iff Batch28.mask231 (by decide +kernel)

theorem support_group_29 (k : Fin 8) : Realizes (active (232+k.val)) ↔ 232+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch29.mask232 (by decide +kernel)
  · exact dual_iff Batch29.mask233 (by decide +kernel)
  · exact dual_iff Batch29.mask234 (by decide +kernel)
  · exact dual_iff Batch29.mask235 (by decide +kernel)
  · exact dual_iff Batch29.mask236 (by decide +kernel)
  · exact dual_iff Batch29.mask237 (by decide +kernel)
  · exact dual_iff Batch29.mask238 (by decide +kernel)
  · exact dual_iff Batch29.mask239 (by decide +kernel)

theorem support_group_30 (k : Fin 8) : Realizes (active (240+k.val)) ↔ 240+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch30.mask240 (by decide +kernel)
  · exact dual_iff Batch30.mask241 (by decide +kernel)
  · exact dual_iff Batch30.mask242 (by decide +kernel)
  · exact dual_iff Batch30.mask243 (by decide +kernel)
  · exact dual_iff Batch30.mask244 (by decide +kernel)
  · exact dual_iff Batch30.mask245 (by decide +kernel)
  · exact dual_iff Batch30.mask246 (by decide +kernel)
  · exact dual_iff Batch30.mask247 (by decide +kernel)

theorem support_group_31 (k : Fin 8) : Realizes (active (248+k.val)) ↔ 248+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch31.mask248 (by decide +kernel)
  · exact dual_iff Batch31.mask249 (by decide +kernel)
  · exact dual_iff Batch31.mask250 (by decide +kernel)
  · exact dual_iff Batch31.mask251 (by decide +kernel)
  · exact dual_iff Batch31.mask252 (by decide +kernel)
  · exact dual_iff Batch31.mask253 (by decide +kernel)
  · exact dual_iff Batch31.mask254 (by decide +kernel)
  · exact dual_iff Batch31.mask255 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_28
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_29
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_30
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_31
