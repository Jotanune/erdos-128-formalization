import Rigidity_SupportTests
import Rigidity_SupportTable00
import Rigidity_SupportTable01
import Rigidity_SupportTable02
import Rigidity_SupportTable03
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_0 (k : Fin 8) : Realizes (active (0+k.val)) ↔ 0+k.val∈viable := by
  fin_cases k
  · exact primal_iff Batch00.mask0 (by decide +kernel)
  · exact dual_iff Batch00.mask1 (by decide +kernel)
  · exact dual_iff Batch00.mask2 (by decide +kernel)
  · exact dual_iff Batch00.mask3 (by decide +kernel)
  · exact dual_iff Batch00.mask4 (by decide +kernel)
  · exact primal_iff Batch00.mask5 (by decide +kernel)
  · exact dual_iff Batch00.mask6 (by decide +kernel)
  · exact dual_iff Batch00.mask7 (by decide +kernel)

theorem support_group_1 (k : Fin 8) : Realizes (active (8+k.val)) ↔ 8+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch01.mask8 (by decide +kernel)
  · exact primal_iff Batch01.mask9 (by decide +kernel)
  · exact dual_iff Batch01.mask10 (by decide +kernel)
  · exact dual_iff Batch01.mask11 (by decide +kernel)
  · exact dual_iff Batch01.mask12 (by decide +kernel)
  · exact primal_iff Batch01.mask13 (by decide +kernel)
  · exact dual_iff Batch01.mask14 (by decide +kernel)
  · exact dual_iff Batch01.mask15 (by decide +kernel)

theorem support_group_2 (k : Fin 8) : Realizes (active (16+k.val)) ↔ 16+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch02.mask16 (by decide +kernel)
  · exact dual_iff Batch02.mask17 (by decide +kernel)
  · exact primal_iff Batch02.mask18 (by decide +kernel)
  · exact dual_iff Batch02.mask19 (by decide +kernel)
  · exact dual_iff Batch02.mask20 (by decide +kernel)
  · exact dual_iff Batch02.mask21 (by decide +kernel)
  · exact dual_iff Batch02.mask22 (by decide +kernel)
  · exact dual_iff Batch02.mask23 (by decide +kernel)

theorem support_group_3 (k : Fin 8) : Realizes (active (24+k.val)) ↔ 24+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch03.mask24 (by decide +kernel)
  · exact dual_iff Batch03.mask25 (by decide +kernel)
  · exact dual_iff Batch03.mask26 (by decide +kernel)
  · exact primal_iff Batch03.mask27 (by decide +kernel)
  · exact dual_iff Batch03.mask28 (by decide +kernel)
  · exact dual_iff Batch03.mask29 (by decide +kernel)
  · exact dual_iff Batch03.mask30 (by decide +kernel)
  · exact dual_iff Batch03.mask31 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_0
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_1
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_2
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_3
