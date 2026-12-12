import Rigidity_ChvatalLine27Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line27
noncomputable section

theorem offered_half (t : ℝ) (cap : ∀ i,0≤law t i) : hand t∈halves (law t) := by
  constructor
  · intro i;fin_cases i
    · change 0≤(1/12-t/2) ∧ (1/12-t/2)≤(1/12-t/2)
      exact ⟨cap (0:Fin 16),le_rfl⟩
    · change 0≤(1/12-t/2) ∧ (1/12-t/2)≤(1/12-t/2)
      exact ⟨cap (1:Fin 16),le_rfl⟩
    · change 0≤(t) ∧ (t)≤(t)
      exact ⟨cap (2:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(t)
      exact ⟨le_rfl,cap (3:Fin 16)⟩
    · change 0≤(1/12-t/2) ∧ (1/12-t/2)≤(1/12-t/2)
      exact ⟨cap (4:Fin 16),le_rfl⟩
    · change 0≤(1/12-t/2) ∧ (1/12-t/2)≤(1/12-t/2)
      exact ⟨cap (5:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12-t/2)
      exact ⟨le_rfl,cap (6:Fin 16)⟩
    · change 0≤0 ∧ 0≤(1/12-t/2)
      exact ⟨le_rfl,cap (7:Fin 16)⟩
    · change 0≤0 ∧ 0≤(t)
      exact ⟨le_rfl,cap (8:Fin 16)⟩
    · change 0≤0 ∧ 0≤(1/12-t/2)
      exact ⟨le_rfl,cap (9:Fin 16)⟩
    · change 0≤(t) ∧ (t)≤(t)
      exact ⟨cap (10:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12-t/2)
      exact ⟨le_rfl,cap (11:Fin 16)⟩
    · change 0≤(1/12-t/2) ∧ (1/12-t/2)≤(1/12-t/2)
      exact ⟨cap (12:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12+t/2)
      exact ⟨le_rfl,cap (13:Fin 16)⟩
    · change 0≤(1/12+t/2) ∧ (1/12+t/2)≤(1/12+t/2)
      exact ⟨cap (14:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12-t/2)
      exact ⟨le_rfl,cap (15:Fin 16)⟩
  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change ((1/12-t/2)+((1/12-t/2)+((t)+(0+((1/12-t/2)+((1/12-t/2)+(0+(0+(0+(0+((t)+(0+((1/12-t/2)+(0+((1/12+t/2)+0)))))))))))))))=1/2;ring

end
end SparseHalfSuite.ChvatalModel.Supports.Line27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.offered_half
