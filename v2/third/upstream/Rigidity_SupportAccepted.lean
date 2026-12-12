import Rigidity_SupportLaws00
import Rigidity_SupportLaws01
import Rigidity_SupportLaws02
import Rigidity_SupportLaws03
import Rigidity_SupportLaws04
import Rigidity_SupportLaws05
import Rigidity_SupportLaws06
import Rigidity_SupportLaws07
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem active_realizes (m : Fin 256) : Realizes (active m.val) ↔ m.val∈viable := by
  let g : Fin 32:=⟨m.val/8,by have :=m.isLt;omega⟩
  let k : Fin 8:=⟨m.val%8,Nat.mod_lt _ (by decide)⟩
  have value : 8*g.val+k.val=m.val := by dsimp [g,k];omega
  rw [←value]
  have branch (i : Fin 32) : Realizes (active (8*i.val+k.val)) ↔ 8*i.val+k.val∈viable := by
    fin_cases i
    · exact support_group_0 k
    · exact support_group_1 k
    · exact support_group_2 k
    · exact support_group_3 k
    · exact support_group_4 k
    · exact support_group_5 k
    · exact support_group_6 k
    · exact support_group_7 k
    · exact support_group_8 k
    · exact support_group_9 k
    · exact support_group_10 k
    · exact support_group_11 k
    · exact support_group_12 k
    · exact support_group_13 k
    · exact support_group_14 k
    · exact support_group_15 k
    · exact support_group_16 k
    · exact support_group_17 k
    · exact support_group_18 k
    · exact support_group_19 k
    · exact support_group_20 k
    · exact support_group_21 k
    · exact support_group_22 k
    · exact support_group_23 k
    · exact support_group_24 k
    · exact support_group_25 k
    · exact support_group_26 k
    · exact support_group_27 k
    · exact support_group_28 k
    · exact support_group_29 k
    · exact support_group_30 k
    · exact support_group_31 k
  exact branch g

theorem support_classification (S : Finset (Fin 20)) (core : canonical⊆S) :
    Realizes S ↔ ∃ m : Fin 256,m.val∈viable ∧ active m.val=S := by
  constructor
  · intro law;obtain ⟨m,e⟩:=represents_support S core
    exact ⟨m,(active_realizes m).mp (e.symm ▸ law),e⟩
  · rintro ⟨m,vm,rfl⟩;exact (active_realizes m).mpr vm

theorem viable_card : viable.card=23 := by decide +kernel

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.active_realizes
#print axioms SparseHalfSuite.ChvatalModel.Supports.support_classification
#print axioms SparseHalfSuite.ChvatalModel.Supports.viable_card
