import Rigidity_ChvatalLine54Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line54
noncomputable section

theorem fixed_degrees (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :
    ∀ i,row Mx w i=1/3 := by
  have sym : symm Mx := by intro i j;unfold Mx;simp only [adjacency.2.2.2 i j]
  let u:=law (1/24)
  apply regulator_forces_degrees Mx sym u _ _ _ hw low
  · intro i;fin_cases i <;> norm_num [u,law,Matrix.cons_val_succ,Matrix.cons_val_zero]
  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(((1/24))+((1/12-(1/24))+((1/12)+((1/12-(1/24))+((1/12)+(((1/24))+(((1/24))+((1/12-(1/24))+((1/12)+((1/12)+((1/12)+(1/12))))))))))))))))=1;norm_num
  · intro i;rw [rows];fin_cases i
    · change ((1/12)+((1/12-(1/24))+((1/12)+(((1/24))+(((1/24))+(1/12-(1/24)))))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+((1/12)+(((1/24))+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12)+(((1/24))+((1/12-(1/24))+(1/12)))))=1/3;norm_num
    · change ((1/12)+(((1/24))+((1/12-(1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(((1/24))+(1/12-(1/24)))))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+(((1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12)+((1/12)+(((1/24))+((1/12-(1/24))+(1/12)))))=1/3;norm_num
    · change ((1/12)+(((1/24))+((1/12-(1/24))+((1/12)+(1/12)))))=1/3;norm_num
    · change ((1/12-(1/24))+(((1/24))+(((1/24))+((1/12-(1/24))+((1/12)+(1/12))))))=1/3;norm_num
    · change ((1/12)+((1/12-(1/24))+((1/12)+(((1/24))+(1/12)))))=1/3;norm_num
    · change (((1/24))+((1/12)+((1/12)+((1/12-(1/24))+(1/12)))))=1/3;norm_num
    · change (((1/24))+((1/12-(1/24))+((1/12-(1/24))+(((1/24))+((1/12)+(1/12))))))=1/3;norm_num

theorem capacity_line (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) : w=law (w 2) := by
  have flat:=fixed_degrees w hw low
  have h0:=flat (0 : Fin 16);rw [rows] at h0
  change (w 6+(w 7+(w 8+(w 9+(w 10+w 11)))))=1/3 at h0
  have h1:=flat (1 : Fin 16);rw [rows] at h1
  change (w 6+(w 7+(w 8+(w 9+w 12))))=1/3 at h1
  have h2:=flat (2 : Fin 16);rw [rows] at h2
  change (w 6+(w 7+(w 9+(w 12+w 14))))=1/3 at h2
  have h3:=flat (3 : Fin 16);rw [rows] at h3
  change (w 6+(w 7+(w 10+(w 13+w 14))))=1/3 at h3
  have h4:=flat (4 : Fin 16);rw [rows] at h4
  change (w 6+(w 8+(w 10+(w 11+w 15))))=1/3 at h4
  have h5:=flat (5 : Fin 16);rw [rows] at h5
  change (w 6+(w 10+(w 11+(w 13+w 15))))=1/3 at h5
  have h6:=flat (6 : Fin 16);rw [rows] at h6
  change (w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))=1/3 at h6
  have h7:=flat (7 : Fin 16);rw [rows] at h7
  change (w 0+(w 1+(w 2+(w 3+w 15))))=1/3 at h7
  have h8:=flat (8 : Fin 16);rw [rows] at h8
  change (w 0+(w 1+(w 4+(w 13+w 14))))=1/3 at h8
  have h9:=flat (9 : Fin 16);rw [rows] at h9
  change (w 0+(w 1+(w 2+(w 13+w 15))))=1/3 at h9
  have h10:=flat (10 : Fin 16);rw [rows] at h10
  change (w 0+(w 3+(w 4+(w 5+w 12))))=1/3 at h10
  have h11:=flat (11 : Fin 16);rw [rows] at h11
  change (w 0+(w 4+(w 5+(w 12+w 14))))=1/3 at h11
  have h12:=flat (12 : Fin 16);rw [rows] at h12
  change (w 1+(w 2+(w 10+(w 11+(w 13+w 15)))))=1/3 at h12
  have h13:=flat (13 : Fin 16);rw [rows] at h13
  change (w 3+(w 5+(w 8+(w 9+w 12))))=1/3 at h13
  have h14:=flat (14 : Fin 16);rw [rows] at h14
  change (w 2+(w 3+(w 8+(w 11+w 15))))=1/3 at h14
  have h15:=flat (15 : Fin 16);rw [rows] at h15
  change (w 4+(w 5+(w 7+(w 9+(w 12+w 14)))))=1/3 at h15
  funext i;fin_cases i
  · change w 0=1/12;linear_combination (11/16) * h0 + (-3/4) * h1 + (7/16) * h2 + (-1/16) * h3 + (3/16) * h4 + (-1/2) * h5 + (-5/16) * h6 + (-1/4) * h7 + (-1/16) * h8 + (15/16) * h9 + (11/16) * h10 + (-5/16) * h12 + (-1/16) * h13 + (-1/16) * h14 + (-5/16) * h15
  · change w 1=1/12-w 2;linear_combination (-5/16) * h0 + (1/4) * h1 + (7/16) * h2 + (-1/16) * h3 + (3/16) * h4 + (-1/2) * h5 + (11/16) * h6 + (-1/4) * h7 + (-1/16) * h8 + (-1/16) * h9 + (-5/16) * h10 + (11/16) * h12 + (-1/16) * h13 + (-1/16) * h14 + (-5/16) * h15
  · change w 2=w 2;rfl
  · change w 3=1/12;linear_combination (-1/16) * h0 + (1/4) * h1 + (-5/16) * h2 + (3/16) * h3 + (-9/16) * h4 + (1/2) * h5 + (-1/16) * h6 + (3/4) * h7 + (3/16) * h8 + (-13/16) * h9 + (-1/16) * h10 + (-1/16) * h12 + (3/16) * h13 + (3/16) * h14 + (-1/16) * h15
  · change w 4=w 2;linear_combination (-1/4) * h0 + (1) * h1 + (-5/4) * h2 + (-1/4) * h3 + (-1/4) * h4 + (1) * h5 + (-1/4) * h6 + (1) * h7 + (3/4) * h8 + (-5/4) * h9 + (-1/4) * h10 + (-1/4) * h12 + (-1/4) * h13 + (-1/4) * h14 + (3/4) * h15
  · change w 5=1/12-w 2;linear_combination (-1/16) * h0 + (-3/4) * h1 + (11/16) * h2 + (3/16) * h3 + (7/16) * h4 + (-1/2) * h5 + (15/16) * h6 + (-5/4) * h7 + (-13/16) * h8 + (19/16) * h9 + (-1/16) * h10 + (-1/16) * h12 + (3/16) * h13 + (3/16) * h14 + (-1/16) * h15
  · change w 6=1/12;linear_combination (-5/16) * h0 + (1/4) * h1 + (7/16) * h2 + (-1/16) * h3 + (3/16) * h4 + (1/2) * h5 + (11/16) * h6 + (-1/4) * h7 + (-1/16) * h8 + (-1/16) * h9 + (-5/16) * h10 + (-5/16) * h12 + (-1/16) * h13 + (-1/16) * h14 + (-5/16) * h15
  · change w 7=1/12-w 2;linear_combination (3/16) * h0 + (1/4) * h1 + (-1/16) * h2 + (7/16) * h3 + (-5/16) * h4 + (-1/2) * h5 + (3/16) * h6 + (-1/4) * h7 + (-9/16) * h8 + (7/16) * h9 + (3/16) * h10 + (3/16) * h12 + (-9/16) * h13 + (7/16) * h14 + (3/16) * h15
  · change w 8=1/12;linear_combination (-1/16) * h0 + (1/4) * h1 + (-5/16) * h2 + (3/16) * h3 + (7/16) * h4 + (-1/2) * h5 + (-1/16) * h6 + (-1/4) * h7 + (3/16) * h8 + (3/16) * h9 + (-1/16) * h10 + (-1/16) * h12 + (3/16) * h13 + (3/16) * h14 + (-1/16) * h15
  · change w 9=w 2;linear_combination (1/2) * h0 + (-1/2) * h2 + (-1/2) * h3 + (-1/2) * h4 + (1) * h5 + (-1/2) * h6 + (1) * h7 + (1/2) * h8 + (-1/2) * h9 + (-1/2) * h10 + (-1/2) * h12 + (1/2) * h13 + (-1/2) * h14 + (1/2) * h15
  · change w 10=w 2;linear_combination (1/4) * h0 + (-3/4) * h2 + (1/4) * h3 + (1/4) * h4 + (-3/4) * h6 + (1) * h7 + (1/4) * h8 + (-3/4) * h9 + (1/4) * h10 + (1/4) * h12 + (1/4) * h13 + (-3/4) * h14 + (1/4) * h15
  · change w 11=1/12-w 2;linear_combination (7/16) * h0 + (-3/4) * h1 + (19/16) * h2 + (-5/16) * h3 + (-1/16) * h4 + (-1/2) * h5 + (7/16) * h6 + (-5/4) * h7 + (-5/16) * h8 + (11/16) * h9 + (7/16) * h10 + (7/16) * h12 + (-5/16) * h13 + (11/16) * h14 + (-9/16) * h15
  · change w 12=1/12;linear_combination (-5/16) * h0 + (1/4) * h1 + (7/16) * h2 + (-1/16) * h3 + (3/16) * h4 + (-1/2) * h5 + (-5/16) * h6 + (-1/4) * h7 + (-1/16) * h8 + (-1/16) * h9 + (11/16) * h10 + (11/16) * h12 + (-1/16) * h13 + (-1/16) * h14 + (-5/16) * h15
  · change w 13=1/12;linear_combination (-1/16) * h0 + (1/4) * h1 + (-5/16) * h2 + (3/16) * h3 + (-9/16) * h4 + (1/2) * h5 + (-1/16) * h6 + (-1/4) * h7 + (3/16) * h8 + (3/16) * h9 + (-1/16) * h10 + (-1/16) * h12 + (3/16) * h13 + (3/16) * h14 + (-1/16) * h15
  · change w 14=1/12;linear_combination (-1/16) * h0 + (-3/4) * h1 + (11/16) * h2 + (3/16) * h3 + (7/16) * h4 + (-1/2) * h5 + (-1/16) * h6 + (-1/4) * h7 + (3/16) * h8 + (3/16) * h9 + (-1/16) * h10 + (-1/16) * h12 + (3/16) * h13 + (3/16) * h14 + (-1/16) * h15
  · change w 15=1/12;linear_combination (-5/16) * h0 + (1/4) * h1 + (-9/16) * h2 + (-1/16) * h3 + (3/16) * h4 + (1/2) * h5 + (-5/16) * h6 + (3/4) * h7 + (-1/16) * h8 + (-1/16) * h9 + (-5/16) * h10 + (-5/16) * h12 + (-1/16) * h13 + (-1/16) * h14 + (11/16) * h15

end
end SparseHalfSuite.ChvatalModel.Supports.Line54
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line54.fixed_degrees
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line54.capacity_line
