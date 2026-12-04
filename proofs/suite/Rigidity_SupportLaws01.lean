import Rigidity_SupportTests
import Rigidity_SupportTable04
import Rigidity_SupportTable05
import Rigidity_SupportTable06
import Rigidity_SupportTable07
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem support_group_4 (k : Fin 8) : Realizes (active (32+k.val)) ↔ 32+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch04.mask32 (by decide +kernel)
  · exact dual_iff Batch04.mask33 (by decide +kernel)
  · exact dual_iff Batch04.mask34 (by decide +kernel)
  · exact dual_iff Batch04.mask35 (by decide +kernel)
  · exact primal_iff Batch04.mask36 (by decide +kernel)
  · exact primal_iff Batch04.mask37 (by decide +kernel)
  · exact dual_iff Batch04.mask38 (by decide +kernel)
  · exact dual_iff Batch04.mask39 (by decide +kernel)

theorem support_group_5 (k : Fin 8) : Realizes (active (40+k.val)) ↔ 40+k.val∈viable := by
  fin_cases k
  · exact primal_iff Batch05.mask40 (by decide +kernel)
  · exact primal_iff Batch05.mask41 (by decide +kernel)
  · exact dual_iff Batch05.mask42 (by decide +kernel)
  · exact dual_iff Batch05.mask43 (by decide +kernel)
  · exact primal_iff Batch05.mask44 (by decide +kernel)
  · exact primal_iff Batch05.mask45 (by decide +kernel)
  · exact dual_iff Batch05.mask46 (by decide +kernel)
  · exact dual_iff Batch05.mask47 (by decide +kernel)

theorem support_group_6 (k : Fin 8) : Realizes (active (48+k.val)) ↔ 48+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch06.mask48 (by decide +kernel)
  · exact dual_iff Batch06.mask49 (by decide +kernel)
  · exact dual_iff Batch06.mask50 (by decide +kernel)
  · exact dual_iff Batch06.mask51 (by decide +kernel)
  · exact dual_iff Batch06.mask52 (by decide +kernel)
  · exact dual_iff Batch06.mask53 (by decide +kernel)
  · exact primal_iff Batch06.mask54 (by decide +kernel)
  · exact dual_iff Batch06.mask55 (by decide +kernel)

theorem support_group_7 (k : Fin 8) : Realizes (active (56+k.val)) ↔ 56+k.val∈viable := by
  fin_cases k
  · exact dual_iff Batch07.mask56 (by decide +kernel)
  · exact dual_iff Batch07.mask57 (by decide +kernel)
  · exact dual_iff Batch07.mask58 (by decide +kernel)
  · exact dual_iff Batch07.mask59 (by decide +kernel)
  · exact dual_iff Batch07.mask60 (by decide +kernel)
  · exact dual_iff Batch07.mask61 (by decide +kernel)
  · exact dual_iff Batch07.mask62 (by decide +kernel)
  · exact dual_iff Batch07.mask63 (by decide +kernel)


end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_4
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_5
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_6
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_group_7
