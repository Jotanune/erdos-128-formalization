import Rigidity_SupportTests
import Rigidity_SupportTable08
import Rigidity_SupportTable09
import Rigidity_SupportTable10
import Rigidity_SupportTable11
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_8 (k : Fin 8) : Realizes (active (64+k.val)) ↔ 64+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch08.mask64 (by decide +kernel)
  · exact dual_iff Batch08.mask65 (by decide +kernel)
  · exact dual_iff Batch08.mask66 (by decide +kernel)
  · exact dual_iff Batch08.mask67 (by decide +kernel)
  · exact dual_iff Batch08.mask68 (by decide +kernel)
  · exact dual_iff Batch08.mask69 (by decide +kernel)
  · exact dual_iff Batch08.mask70 (by decide +kernel)
  · exact dual_iff Batch08.mask71 (by decide +kernel)

theorem support_group_9 (k : Fin 8) : Realizes (active (72+k.val)) ↔ 72+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch09.mask72 (by decide +kernel)
  · exact dual_iff Batch09.mask73 (by decide +kernel)
  · exact dual_iff Batch09.mask74 (by decide +kernel)
  · exact dual_iff Batch09.mask75 (by decide +kernel)
  · exact dual_iff Batch09.mask76 (by decide +kernel)
  · exact dual_iff Batch09.mask77 (by decide +kernel)
  · exact dual_iff Batch09.mask78 (by decide +kernel)
  · exact dual_iff Batch09.mask79 (by decide +kernel)

theorem support_group_10 (k : Fin 8) : Realizes (active (80+k.val)) ↔ 80+k.val∈viable := by
  fin_cases k
  · exact primal_iff Batch10.mask80 (by decide +kernel)
  · exact dual_iff Batch10.mask81 (by decide +kernel)
  · exact primal_iff Batch10.mask82 (by decide +kernel)
  · exact dual_iff Batch10.mask83 (by decide +kernel)
  · exact dual_iff Batch10.mask84 (by decide +kernel)
  · exact dual_iff Batch10.mask85 (by decide +kernel)
  · exact dual_iff Batch10.mask86 (by decide +kernel)
  · exact dual_iff Batch10.mask87 (by decide +kernel)

theorem support_group_11 (k : Fin 8) : Realizes (active (88+k.val)) ↔ 88+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch11.mask88 (by decide +kernel)
  · exact dual_iff Batch11.mask89 (by decide +kernel)
  · exact dual_iff Batch11.mask90 (by decide +kernel)
  · exact dual_iff Batch11.mask91 (by decide +kernel)
  · exact dual_iff Batch11.mask92 (by decide +kernel)
  · exact dual_iff Batch11.mask93 (by decide +kernel)
  · exact dual_iff Batch11.mask94 (by decide +kernel)
  · exact dual_iff Batch11.mask95 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_8
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_9
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_10
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_11
