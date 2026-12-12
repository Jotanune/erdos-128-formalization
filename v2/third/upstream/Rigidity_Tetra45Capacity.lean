import Rigidity_Tetra45Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def coord (w : V (Fin 16)) : V (Fin 4) := ![6*(w 0),6*(w 2),6*(w 6),6*(w 8)]

theorem parameterize (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row (massMatrix E) w i) :
    capacities (coord w) ∧ mix (coord w) (fun k i=>(root k i:ℝ))=w := by
  have flat:=regulator_core_rows E regZ adjacency.2.2.2.1 adjacency.2.2.2.2 w hw low
  have h0:=flat (0 : Fin 16) (by decide);rw [rows] at h0
  change (w 6+(w 7+(w 8+(w 9+(w 10+w 11)))))=1/3 at h0
  have h1:=flat (1 : Fin 16) (by decide);rw [rows] at h1
  change (w 6+(w 7+(w 8+(w 9+w 12))))=1/3 at h1
  have h2:=flat (2 : Fin 16) (by decide);rw [rows] at h2
  change (w 6+(w 7+(w 8+(w 10+(w 11+w 13)))))=1/3 at h2
  have h4:=flat (3 : Fin 16) (by decide);rw [rows] at h4
  change (w 6+(w 7+(w 10+(w 13+w 14))))=1/3 at h4
  have h5:=flat (4 : Fin 16) (by decide);rw [rows] at h5
  change (w 6+(w 8+(w 9+(w 10+(w 11+w 15)))))=1/3 at h5
  have h6:=flat (5 : Fin 16) (by decide);rw [rows] at h6
  change (w 6+(w 8+(w 10+(w 11+(w 13+w 15)))))=1/3 at h6
  have h7:=flat (6 : Fin 16) (by decide);rw [rows] at h7
  change (w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))=1/3 at h7
  have h8:=flat (7 : Fin 16) (by decide);rw [rows] at h8
  change (w 0+(w 1+(w 2+(w 3+w 15))))=1/3 at h8
  have h9:=flat (8 : Fin 16) (by decide);rw [rows] at h9
  change (w 0+(w 1+(w 2+(w 4+(w 5+w 14)))))=1/3 at h9
  have h10:=flat (9 : Fin 16) (by decide);rw [rows] at h10
  change (w 0+(w 1+(w 4+(w 13+w 14))))=1/3 at h10
  have h12:=flat (10 : Fin 16) (by decide);rw [rows] at h12
  change (w 0+(w 2+(w 3+(w 4+(w 5+w 12)))))=1/3 at h12
  have h13:=flat (11 : Fin 16) (by decide);rw [rows] at h13
  change (w 0+(w 2+(w 4+(w 5+(w 12+w 14)))))=1/3 at h13
  have h15:=flat (12 : Fin 16) (by decide);rw [rows] at h15
  change (w 1+(w 10+(w 11+(w 13+w 15))))=1/3 at h15
  have h16:=flat (13 : Fin 16) (by decide);rw [rows] at h16
  change (w 2+(w 3+(w 5+(w 9+w 12))))=1/3 at h16
  have h17:=flat (14 : Fin 16) (by decide);rw [rows] at h17
  change (w 3+(w 8+(w 9+(w 11+w 15))))=1/3 at h17
  have h19:=flat (15 : Fin 16) (by decide);rw [rows] at h19
  change (w 4+(w 5+(w 7+(w 12+w 14))))=1/3 at h19
  constructor
  · constructor
    · intro k;fin_cases k
      · change 0≤6*(w 0);exact mul_nonneg (by norm_num) (hw.1 0)
      · change 0≤6*(w 2);exact mul_nonneg (by norm_num) (hw.1 2)
      · change 0≤6*(w 6);exact mul_nonneg (by norm_num) (hw.1 6)
      · change 0≤6*(w 8);exact mul_nonneg (by norm_num) (hw.1 8)
    · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0))+((6*(w 2))+((6*(w 6))+(6*(w 8)))))=1
      linear_combination (-3) * h0 + (-3/2) * h1 + (9) * h2 + (-9/2) * h4 + (6) * h5 + (-3) * h7 + (6) * h8 + (3/2) * h9 + (3) * h10 + (-3/2) * h12 + (-15/2) * h15 + (3) * h16 + (-9/2) * h17
  · funext i;fin_cases i
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 0
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 1
      push_cast
      linear_combination (-1) * h0 + (1) * h2 + (1) * h5 + (-1) * h15
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 2
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 3
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1) * h2 + (-1/2) * h4 + (1) * h5 + (1/2) * h9 + (-1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 4
      push_cast
      linear_combination (-1/2) * h1 + (1) * h2 + (-1/2) * h4 + (-1) * h7 + (1) * h8 + (1/2) * h9 + (-1/2) * h12 + (-1/2) * h15 + (1) * h16 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 5
      push_cast
      linear_combination (1) * h0 + (-1/2) * h1 + (-1/2) * h4 + (-1) * h7 + (1) * h8 + (-1/2) * h9 + (1) * h10 + (1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 6
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 7
      push_cast
      linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (1) * h5 + (-1) * h7 + (1) * h8 + (1) * h10 + (-1) * h15 + (1) * h16 + (-1) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 8
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 9
      push_cast
      linear_combination (-1/2) * h1 + (1) * h2 + (-1/2) * h4 + (-1) * h7 + (1) * h8 + (1/2) * h9 + (1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 10
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1) * h2 + (-1/2) * h4 + (1/2) * h9 + (-1/2) * h12 + (-1/2) * h15 + (1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 11
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1/2) * h4 + (1) * h5 + (1) * h7 + (-1/2) * h9 + (-1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 12
      push_cast
      linear_combination (-1) * h0 + (1) * h2 + (1) * h5 + (1) * h7 + (-1) * h12 + (-1) * h15
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 13
      push_cast
      linear_combination (1) * h0 + (-1/2) * h1 + (-1/2) * h4 + (-1) * h7 + (1) * h8 + (1/2) * h9 + (1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 2)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*(w 8)*(((1/6):ℚ):ℝ)))))=w 14
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1) * h2 + (-1/2) * h4 + (1) * h5 + (1) * h7 + (-1/2) * h9 + (-1/2) * h12 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 2)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*(w 8)*((0:ℚ):ℝ)))))=w 15
      push_cast
      linear_combination (1) * h0 + (-1) * h1 + (1) * h2 + (-1) * h4 + (-1) * h7 + (1) * h8 + (1) * h10 + (-1) * h15 + (1) * h16 + (-1) * h17

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.parameterize
