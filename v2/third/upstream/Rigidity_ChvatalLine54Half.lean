import Rigidity_ChvatalLine54Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line54
noncomputable section

theorem offered_half (t : ℝ) (cap : ∀ i,0≤law t i) : hand t∈halves (law t) := by
  constructor
  · intro i;fin_cases i
    · change 0≤(1/12) ∧ (1/12)≤(1/12)
      exact ⟨cap (0:Fin 16),le_rfl⟩
    · change 0≤(1/12-t) ∧ (1/12-t)≤(1/12-t)
      exact ⟨cap (1:Fin 16),le_rfl⟩
    · change 0≤(t) ∧ (t)≤(t)
      exact ⟨cap (2:Fin 16),le_rfl⟩
    · change 0≤(1/12) ∧ (1/12)≤(1/12)
      exact ⟨cap (3:Fin 16),le_rfl⟩
    · change 0≤(t) ∧ (t)≤(t)
      exact ⟨cap (4:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12-t)
      exact ⟨le_rfl,cap (5:Fin 16)⟩
    · change 0≤0 ∧ 0≤(1/12)
      exact ⟨le_rfl,cap (6:Fin 16)⟩
    · change 0≤0 ∧ 0≤(1/12-t)
      exact ⟨le_rfl,cap (7:Fin 16)⟩
    · change 0≤0 ∧ 0≤(1/12)
      exact ⟨le_rfl,cap (8:Fin 16)⟩
    · change 0≤0 ∧ 0≤(t)
      exact ⟨le_rfl,cap (9:Fin 16)⟩
    · change 0≤0 ∧ 0≤(t)
      exact ⟨le_rfl,cap (10:Fin 16)⟩
    · change 0≤(1/12-t) ∧ (1/12-t)≤(1/12-t)
      exact ⟨cap (11:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12)
      exact ⟨le_rfl,cap (12:Fin 16)⟩
    · change 0≤(1/12) ∧ (1/12)≤(1/12)
      exact ⟨cap (13:Fin 16),le_rfl⟩
    · change 0≤0 ∧ 0≤(1/12)
      exact ⟨le_rfl,cap (14:Fin 16)⟩
    · change 0≤(1/12) ∧ (1/12)≤(1/12)
      exact ⟨cap (15:Fin 16),le_rfl⟩
  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change ((1/12)+((1/12-t)+((t)+((1/12)+((t)+(0+(0+(0+(0+(0+(0+((1/12-t)+(0+((1/12)+(0+(1/12))))))))))))))))=1/2;ring

end
end SparseHalfSuite.ChvatalModel.Supports.Line54
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line54.offered_half
