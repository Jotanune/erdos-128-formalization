import Rigidity_ChvatalLine27Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line27
noncomputable section

theorem fixed_degrees (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :
    ∀ i,row Mx w i=1/3 := by
  have sym : symm Mx := by intro i j;unfold Mx;simp only [adjacency.2.2.2 i j]
  let u:=law (1/18)
  apply regulator_forces_degrees Mx sym u _ _ _ hw low
  · intro i;fin_cases i <;> norm_num [u,law,Matrix.cons_val_succ,Matrix.cons_val_zero]
  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+(((1/18))+((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12+(1/18)/2)+((1/12+(1/18)/2)+(1/12-(1/18)/2))))))))))))))))=1;norm_num
  · intro i;rw [rows];fin_cases i
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(((1/18))+(1/12-(1/18)/2))))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(((1/18))+(1/12-(1/18)/2))))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(1/12+(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(1/12+(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12+(1/18)/2)+(1/12+(1/18)/2))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+((1/12+(1/18)/2)+(1/12-(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+(((1/18))+((1/12-(1/18)/2)+(1/12-(1/18)/2))))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+(((1/18))+((1/12-(1/18)/2)+(1/12-(1/18)/2))))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(1/12+(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12+(1/18)/2)+(1/12+(1/18)/2))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12+(1/18)/2)+(1/12-(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+((1/12-(1/18)/2)+(1/12+(1/18)/2)))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+((1/12+(1/18)/2)+(1/12-(1/18)/2)))))=1/3;norm_num
    · change (((1/18))+((1/12-(1/18)/2)+((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+(1/12-(1/18)/2))))))=1/3;norm_num
    · change (((1/18))+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+((1/12-(1/18)/2)+(1/12-(1/18)/2))))))=1/3;norm_num
    · change ((1/12-(1/18)/2)+((1/12-(1/18)/2)+(((1/18))+((1/12-(1/18)/2)+(1/12+(1/18)/2)))))=1/3;norm_num

theorem capacity_line (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) : w=law (w 2) := by
  have flat:=fixed_degrees w hw low
  have h0:=flat (0 : Fin 16);rw [rows] at h0
  change (w 6+(w 7+(w 8+(w 9+(w 10+w 11)))))=1/3 at h0
  have h1:=flat (1 : Fin 16);rw [rows] at h1
  change (w 6+(w 7+(w 8+(w 9+(w 10+w 12)))))=1/3 at h1
  have h2:=flat (2 : Fin 16);rw [rows] at h2
  change (w 6+(w 7+(w 8+(w 11+w 13))))=1/3 at h2
  have h3:=flat (3 : Fin 16);rw [rows] at h3
  change (w 6+(w 7+(w 10+(w 12+w 14))))=1/3 at h3
  have h4:=flat (4 : Fin 16);rw [rows] at h4
  change (w 6+(w 7+(w 13+w 14)))=1/3 at h4
  have h5:=flat (5 : Fin 16);rw [rows] at h5
  change (w 6+(w 8+(w 11+(w 13+w 15))))=1/3 at h5
  have h6:=flat (6 : Fin 16);rw [rows] at h6
  change (w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))=1/3 at h6
  have h7:=flat (7 : Fin 16);rw [rows] at h7
  change (w 0+(w 1+(w 2+(w 3+(w 4+w 15)))))=1/3 at h7
  have h8:=flat (8 : Fin 16);rw [rows] at h8
  change (w 0+(w 1+(w 2+(w 5+w 14))))=1/3 at h8
  have h9:=flat (9 : Fin 16);rw [rows] at h9
  change (w 0+(w 1+(w 13+w 14)))=1/3 at h9
  have h10:=flat (10 : Fin 16);rw [rows] at h10
  change (w 0+(w 1+(w 3+(w 13+w 15))))=1/3 at h10
  have h11:=flat (11 : Fin 16);rw [rows] at h11
  change (w 0+(w 2+(w 5+(w 12+w 14))))=1/3 at h11
  have h12:=flat (12 : Fin 16);rw [rows] at h12
  change (w 1+(w 3+(w 11+(w 13+w 15))))=1/3 at h12
  have h13:=flat (13 : Fin 16);rw [rows] at h13
  change (w 2+(w 4+(w 5+(w 9+(w 10+w 12)))))=1/3 at h13
  have h14:=flat (14 : Fin 16);rw [rows] at h14
  change (w 3+(w 4+(w 8+(w 9+(w 11+w 15)))))=1/3 at h14
  have h15:=flat (15 : Fin 16);rw [rows] at h15
  change (w 5+(w 7+(w 10+(w 12+w 14))))=1/3 at h15
  funext i;fin_cases i
  · change w 0=1/12-w 2/2;linear_combination (3/4) * h0 + (-1/4) * h1 + (-1/8) * h2 + (-3/8) * h3 + (1/2) * h7 + (-5/8) * h8 + (1/4) * h9 + (1/8) * h10 + (3/4) * h11 + (-1/4) * h12 + (-1/8) * h13 + (-3/8) * h14
  · change w 1=1/12-w 2/2;linear_combination (-1/4) * h0 + (3/4) * h1 + (-1/8) * h2 + (-3/8) * h3 + (1/2) * h7 + (3/8) * h8 + (1/4) * h9 + (-7/8) * h10 + (-1/4) * h11 + (3/4) * h12 + (-1/8) * h13 + (-3/8) * h14
  · change w 2=w 2;rfl
  · change w 3=w 2;linear_combination (-1/2) * h2 + (1/2) * h3 + (1) * h6 + (-1) * h7 + (-1/2) * h8 + (1/2) * h10 + (-1/2) * h13 + (1/2) * h14
  · change w 4=1/12-w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (3/8) * h2 + (1/8) * h3 + (1/2) * h7 + (-1/8) * h8 + (1/4) * h9 + (-3/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (3/8) * h13 + (1/8) * h14
  · change w 5=1/12-w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (3/8) * h2 + (1/8) * h3 + (-1/2) * h7 + (7/8) * h8 + (-3/4) * h9 + (5/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (3/8) * h13 + (1/8) * h14
  · change w 6=1/12-w 2/2;linear_combination (3/4) * h0 + (3/4) * h1 + (-13/8) * h2 + (-7/8) * h3 + (1) * h4 + (1) * h5 + (1) * h6 + (1/2) * h7 + (-9/8) * h8 + (1/4) * h9 + (-11/8) * h10 + (3/4) * h11 + (3/4) * h12 + (-5/8) * h13 + (-7/8) * h14
  · change w 7=1/12-w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (11/8) * h2 + (1/8) * h3 + (-1) * h5 + (-1) * h6 + (1/2) * h7 + (7/8) * h8 + (-3/4) * h9 + (5/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (3/8) * h13 + (1/8) * h14
  · change w 8=w 2;linear_combination (-1) * h0 + (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h7 + (1) * h8 + (1) * h10 + (-1) * h11 + (-1) * h12 + (1) * h14
  · change w 9=1/12-w 2/2;linear_combination (3/4) * h0 + (3/4) * h1 + (-9/8) * h2 + (-11/8) * h3 + (1) * h4 + (1/2) * h7 + (-5/8) * h8 + (1/4) * h9 + (-7/8) * h10 + (3/4) * h11 + (3/4) * h12 + (-1/8) * h13 + (-3/8) * h14
  · change w 10=w 2;linear_combination (-1) * h1 + (1/2) * h2 + (3/2) * h3 + (-1) * h4 + (-1) * h7 + (1/2) * h8 + (3/2) * h10 + (-1) * h11 + (-1) * h12 + (1/2) * h13 + (1/2) * h14
  · change w 11=1/12-w 2/2;linear_combination (3/4) * h0 + (-1/4) * h1 + (-1/8) * h2 + (-3/8) * h3 + (1/2) * h7 + (-5/8) * h8 + (1/4) * h9 + (-7/8) * h10 + (3/4) * h11 + (3/4) * h12 + (-1/8) * h13 + (-3/8) * h14
  · change w 12=1/12-w 2/2;linear_combination (-1/4) * h0 + (3/4) * h1 + (-1/8) * h2 + (-3/8) * h3 + (1/2) * h7 + (-5/8) * h8 + (1/4) * h9 + (-7/8) * h10 + (3/4) * h11 + (3/4) * h12 + (-1/8) * h13 + (-3/8) * h14
  · change w 13=1/12+w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (3/8) * h2 + (1/8) * h3 + (-1/2) * h7 + (-1/8) * h8 + (1/4) * h9 + (5/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (3/8) * h13 + (1/8) * h14
  · change w 14=1/12+w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (-1/8) * h2 + (5/8) * h3 + (-1/2) * h7 + (3/8) * h8 + (1/4) * h9 + (1/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (-1/8) * h13 + (5/8) * h14
  · change w 15=1/12-w 2/2;linear_combination (-1/4) * h0 + (-1/4) * h1 + (3/8) * h2 + (1/8) * h3 + (-1) * h6 + (1/2) * h7 + (7/8) * h8 + (-3/4) * h9 + (5/8) * h10 + (-1/4) * h11 + (-1/4) * h12 + (3/8) * h13 + (1/8) * h14

end
end SparseHalfSuite.ChvatalModel.Supports.Line27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.fixed_degrees
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.capacity_line
