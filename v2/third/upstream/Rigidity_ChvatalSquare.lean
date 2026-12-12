import Rigidity_ChvatalFrame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section

/-- All twelve lower degree inequalities are imposed, including rows of
zero capacity. They determine the entire two-dimensional affine square. -/
theorem capacity_square (w : V (Fin 12)) (hw : capacities w) (low : ∀ i,1/3≤row A w i) :
    w=laws (w 10) (w 11) ∧ w 10∈Set.Icc 0 (1/6) ∧ w 11∈Set.Icc 0 (1/6) := by
  have flat:=fixed_degrees w hw low
  have l0 := flat (0 : Fin 12)
  rw [row_sum] at l0
  change (∑ j∈{1,2,3,4},w j)=1/3 at l0
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,3,4} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({3,4} : Finset (Fin 12))),sum_insert (by decide : (3:Fin 12)∉({4} : Finset (Fin 12))),sum_singleton] at l0
  have l1 := flat (1 : Fin 12)
  rw [row_sum] at l1
  change (∑ j∈{0,5,6,7},w j)=1/3 at l1
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,6,7} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({6,7} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({7} : Finset (Fin 12))),sum_singleton] at l1
  have l2 := flat (2 : Fin 12)
  rw [row_sum] at l2
  change (∑ j∈{0,5,6,8},w j)=1/3 at l2
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,6,8} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({6,8} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({8} : Finset (Fin 12))),sum_singleton] at l2
  have l3 := flat (3 : Fin 12)
  rw [row_sum] at l3
  change (∑ j∈{0,5,9,10},w j)=1/3 at l3
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,9,10} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({9,10} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at l3
  have l4 := flat (4 : Fin 12)
  rw [row_sum] at l4
  change (∑ j∈{0,7,9,11},w j)=1/3 at l4
  simp only [sum_insert (by decide : (0:Fin 12)∉({7,9,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({9,11} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at l4
  have l5 := flat (5 : Fin 12)
  rw [row_sum] at l5
  change (∑ j∈{1,2,3,11},w j)=1/3 at l5
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,3,11} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({3,11} : Finset (Fin 12))),sum_insert (by decide : (3:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at l5
  have l6 := flat (6 : Fin 12)
  rw [row_sum] at l6
  change (∑ j∈{1,2,9,10},w j)=1/3 at l6
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,9,10} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({9,10} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at l6
  have l7 := flat (7 : Fin 12)
  rw [row_sum] at l7
  change (∑ j∈{1,4,8,10},w j)=1/3 at l7
  simp only [sum_insert (by decide : (1:Fin 12)∉({4,8,10} : Finset (Fin 12))),sum_insert (by decide : (4:Fin 12)∉({8,10} : Finset (Fin 12))),sum_insert (by decide : (8:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at l7
  have l8 := flat (8 : Fin 12)
  rw [row_sum] at l8
  change (∑ j∈{2,7,9,11},w j)=1/3 at l8
  simp only [sum_insert (by decide : (2:Fin 12)∉({7,9,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({9,11} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at l8
  have l9 := flat (9 : Fin 12)
  rw [row_sum] at l9
  change (∑ j∈{3,4,6,8},w j)=1/3 at l9
  simp only [sum_insert (by decide : (3:Fin 12)∉({4,6,8} : Finset (Fin 12))),sum_insert (by decide : (4:Fin 12)∉({6,8} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({8} : Finset (Fin 12))),sum_singleton] at l9
  have l10 := flat (10 : Fin 12)
  rw [row_sum] at l10
  change (∑ j∈{3,6,7,11},w j)=1/3 at l10
  simp only [sum_insert (by decide : (3:Fin 12)∉({6,7,11} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({7,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at l10
  have l11 := flat (11 : Fin 12)
  rw [row_sum] at l11
  change (∑ j∈{4,5,8,10},w j)=1/3 at l11
  simp only [sum_insert (by decide : (4:Fin 12)∉({5,8,10} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({8,10} : Finset (Fin 12))),sum_insert (by decide : (8:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at l11
  have eq : w=laws (w 10) (w 11) := by
    funext i;fin_cases i
    · change w 0=w 10;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 1=1/6-w 10;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 2=w 10;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 3=1/6-w 11;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 4=w 11;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 5=1/6-w 10;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 6=w 11;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 7=1/6-w 11;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 8=1/6-w 11;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 9=1/6-w 10;linarith only [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11]
    · change w 10=w 10;rfl
    · change w 11=w 11;rfl
  have sLow:=hw.1 1;have tLow:=hw.1 3
  have left:=congrFun eq (1:Fin 12);have right:=congrFun eq (3:Fin 12)
  change w 1=1/6-w 10 at left;change w 3=1/6-w 11 at right
  exact ⟨eq,⟨hw.1 _,by linarith⟩,hw.1 _,by linarith⟩
end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.capacity_square
