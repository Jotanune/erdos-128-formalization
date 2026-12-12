import Rigidity_Tetra13Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def coord (w : V (Fin 15)) : V (Fin 4) := ![6*(w 0),6*(w 4),6*(w 6),6*((3/2)*w 8)]

theorem parameterize (w : V (Fin 15)) (hw : capacities w) (low : ∀ i,1/3≤row (massMatrix E) w i) :
    capacities (coord w) ∧ mix (coord w) (fun k i=>(root k i:ℝ))=w := by
  have flat:=regulator_core_rows E regZ adjacency.2.2.2.1 adjacency.2.2.2.2 w hw low
  have h0:=flat (0 : Fin 15) (by decide);rw [rows] at h0
  change (w 6+(w 7+(w 8+(w 9+w 10))))=1/3 at h0
  have h1:=flat (1 : Fin 15) (by decide);rw [rows] at h1
  change (w 6+(w 7+(w 8+(w 9+w 11))))=1/3 at h1
  have h4:=flat (3 : Fin 15) (by decide);rw [rows] at h4
  change (w 6+(w 7+(w 12+w 13)))=1/3 at h4
  have h6:=flat (5 : Fin 15) (by decide);rw [rows] at h6
  change (w 6+(w 8+(w 10+(w 12+w 14))))=1/3 at h6
  have h7:=flat (6 : Fin 15) (by decide);rw [rows] at h7
  change (w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))=1/3 at h7
  have h8:=flat (7 : Fin 15) (by decide);rw [rows] at h8
  change (w 0+(w 1+(w 2+(w 3+w 14))))=1/3 at h8
  have h10:=flat (9 : Fin 15) (by decide);rw [rows] at h10
  change (w 0+(w 1+(w 4+(w 12+w 13))))=1/3 at h10
  have h13:=flat (10 : Fin 15) (by decide);rw [rows] at h13
  change (w 0+(w 2+(w 4+(w 5+(w 11+w 13)))))=1/3 at h13
  have h15:=flat (11 : Fin 15) (by decide);rw [rows] at h15
  change (w 1+(w 10+(w 12+w 14)))=1/3 at h15
  have h16:=flat (12 : Fin 15) (by decide);rw [rows] at h16
  change (w 2+(w 3+(w 5+(w 9+w 11))))=1/3 at h16
  have h17:=flat (13 : Fin 15) (by decide);rw [rows] at h17
  change (w 3+(w 8+(w 9+(w 10+w 14))))=1/3 at h17
  have h19:=flat (14 : Fin 15) (by decide);rw [rows] at h19
  change (w 4+(w 5+(w 7+(w 11+w 13))))=1/3 at h19
  have low2:=low (2 : Fin 15);rw [rows] at low2
  change 1/3≤(w 6+(w 7+(w 8+(w 10+w 12)))) at low2
  have low5:=low (4 : Fin 15);rw [rows] at low5
  change 1/3≤(w 6+(w 8+(w 9+(w 10+w 14)))) at low5
  have low9:=low (8 : Fin 15);rw [rows] at low9
  change 1/3≤(w 0+(w 1+(w 2+(w 4+(w 5+w 13))))) at low9
  have h2 : (w 6+(w 7+(w 8+(w 10+w 12))))=1/3 := by linarith only [h0,h6,low2,low5]
  have h5 : (w 6+(w 8+(w 9+(w 10+w 14))))=1/3 := by linarith only [h0,h6,low2,low5]
  constructor
  · constructor
    · intro k;fin_cases k
      · change 0≤6*(w 0);exact mul_nonneg (by norm_num) (hw.1 0)
      · change 0≤6*(w 4);exact mul_nonneg (by norm_num) (hw.1 4)
      · change 0≤6*(w 6);exact mul_nonneg (by norm_num) (hw.1 6)
      · change 0≤6*((3/2)*w 8);exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hw.1 8))
    · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0))+((6*(w 4))+((6*(w 6))+(6*((3/2)*w 8)))))=1
      linear_combination (-6) * h0 + (3) * h1 + (6) * h2 + (-3) * h4 + (6) * h5 + (3) * h7 + (3) * h10 + (-6) * h15 + (-3) * h16
  · funext i;fin_cases i
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 0
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 1
      push_cast
      linear_combination (-1) * h0 + (1) * h2 + (1) * h5 + (-1) * h15
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 2
      push_cast
      linear_combination (-1) * h0 + (1) * h1 + (1) * h7 + (-1) * h8 + (-1) * h16 + (1) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 3
      push_cast
      linear_combination (1) * h5 + (-1) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 4
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 5
      push_cast
      linear_combination (1) * h2 + (-1) * h4 + (-1) * h7 + (1) * h8 + (1) * h10 + (-1) * h15
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 6
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 7
      push_cast
      linear_combination (-1) * h0 + (1) * h2 + (-1) * h4 + (1) * h5 + (1) * h10 + (-1) * h15
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 8
      push_cast
      ring
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 9
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1) * h2 + (-1/2) * h4 + (1/2) * h7 + (1/2) * h13 + (-1/2) * h15 + (-1) * h16 + (1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 10
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1/2) * h4 + (1) * h5 + (1/2) * h7 + (-1/2) * h13 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*((0:ℚ):ℝ)))))=w 11
      push_cast
      linear_combination (-1/2) * h1 + (1/2) * h4 + (1) * h5 + (1/2) * h7 + (-1/2) * h13 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 12
      push_cast
      linear_combination (1/2) * h1 + (-1/2) * h4 + (1/2) * h7 + (1/2) * h13 + (-1/2) * h15 + (-1) * h16 + (1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*((0:ℚ):ℝ))+((6*(w 4)*((0:ℚ):ℝ))+((6*(w 6)*(((1/6):ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 13
      push_cast
      linear_combination (-1) * h0 + (1/2) * h1 + (1) * h2 + (-1/2) * h4 + (1) * h5 + (1/2) * h7 + (-1/2) * h13 + (-1/2) * h15 + (-1/2) * h17
    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((6*(w 0)*(((1/6):ℚ):ℝ))+((6*(w 4)*(((1/6):ℚ):ℝ))+((6*(w 6)*((0:ℚ):ℝ))+(6*((3/2)*w 8)*(((1/9):ℚ):ℝ)))))=w 14
      push_cast
      linear_combination (1) * h2 + (-1) * h4 + (1) * h10 + (-1) * h15

end
end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.parameterize
