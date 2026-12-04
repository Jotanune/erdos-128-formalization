import Rigidity_SupportRestriction
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line27
noncomputable section

def label : Fin 16→Fin 20 := ![0,1,2,3,4,6,7,8,9,10,11,13,15,16,17,19]
def near : Fin 16→Finset (Fin 16) := ![{6,7,8,9,10,11},{6,7,8,9,10,12},{6,7,8,11,13},{6,7,10,12,14},{6,7,13,14},{6,8,11,13,15},{0,1,2,3,4,5},{0,1,2,3,4,15},{0,1,2,5,14},{0,1,13,14},{0,1,3,13,15},{0,2,5,12,14},{1,3,11,13,15},{2,4,5,9,10,12},{3,4,8,9,11,15},{5,7,10,12,14}]
def E (i j : Fin 16) := decide (j∈near i)
def Mx (i j : Fin 16) : ℝ := if j∈near i then 1 else 0
def law (t : ℝ) : V (Fin 16) := ![(1/12-t/2),(1/12-t/2),(t),(t),(1/12-t/2),(1/12-t/2),(1/12-t/2),(1/12-t/2),(t),(1/12-t/2),(t),(1/12-t/2),(1/12-t/2),(1/12+t/2),(1/12+t/2),(1/12-t/2)]
def hand (t : ℝ) : V (Fin 16) := ![(1/12-t/2),(1/12-t/2),(t),0,(1/12-t/2),(1/12-t/2),0,0,0,0,(t),0,(1/12-t/2),0,(1/12+t/2),0]

theorem adjacency : (∀ i j,label i=label j → i=j) ∧
    (∀ i,i∈active 27 ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧
    ∀ i j,j∈near i ↔ i∈near j := by decide +kernel

theorem matrix_ident : massMatrix E=Mx := by
  funext i j;by_cases h : j∈near i <;> simp [massMatrix,E,Mx,h]

theorem row_sum (w : V (Fin 16)) (i : Fin 16) : row Mx w i=∑ j∈near i,w j := by
  classical
  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp
  simp only [row,Mx,ite_mul,one_mul,zero_mul,←Finset.sum_filter,eq]

theorem rows (w : V (Fin 16)) : ∀ i,row Mx w i=![(w 6+(w 7+(w 8+(w 9+(w 10+w 11))))),(w 6+(w 7+(w 8+(w 9+(w 10+w 12))))),(w 6+(w 7+(w 8+(w 11+w 13)))),(w 6+(w 7+(w 10+(w 12+w 14)))),(w 6+(w 7+(w 13+w 14))),(w 6+(w 8+(w 11+(w 13+w 15)))),(w 0+(w 1+(w 2+(w 3+(w 4+w 5))))),(w 0+(w 1+(w 2+(w 3+(w 4+w 15))))),(w 0+(w 1+(w 2+(w 5+w 14)))),(w 0+(w 1+(w 13+w 14))),(w 0+(w 1+(w 3+(w 13+w 15)))),(w 0+(w 2+(w 5+(w 12+w 14)))),(w 1+(w 3+(w 11+(w 13+w 15)))),(w 2+(w 4+(w 5+(w 9+(w 10+w 12))))),(w 3+(w 4+(w 8+(w 9+(w 11+w 15))))),(w 5+(w 7+(w 10+(w 12+w 14))))] i := by
  intro i;rw [row_sum];fin_cases i
  · change (∑ j∈{6,7,8,9,10,11},w j)=(w 6+(w 7+(w 8+(w 9+(w 10+w 11)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,9,10,11} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,10,11} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({10,11} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,8,9,10,12},w j)=(w 6+(w 7+(w 8+(w 9+(w 10+w 12)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,12} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,9,10,12} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,10,12} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({10,12} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({12} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,8,11,13},w j)=(w 6+(w 7+(w 8+(w 11+w 13))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,11,13} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,11,13} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({11,13} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,10,12,14},w j)=(w 6+(w 7+(w 10+(w 12+w 14))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,10,12,14} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({10,12,14} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({12,14} : Finset (Fin 16))),sum_insert (by decide : (12:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,13,14},w j)=(w 6+(w 7+(w 13+w 14)))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,13,14} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({13,14} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,8,11,13,15},w j)=(w 6+(w 8+(w 11+(w 13+w 15))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({8,11,13,15} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({11,13,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13,15} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,3,4,5},w j)=(w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,3,4,5} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({3,4,5} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({4,5} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,3,4,15},w j)=(w 0+(w 1+(w 2+(w 3+(w 4+w 15)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,15} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,3,4,15} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({3,4,15} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({4,15} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,5,14},w j)=(w 0+(w 1+(w 2+(w 5+w 14))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,5,14} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,5,14} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({5,14} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,13,14},w j)=(w 0+(w 1+(w 13+w 14)))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,13,14} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({13,14} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,3,13,15},w j)=(w 0+(w 1+(w 3+(w 13+w 15))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,3,13,15} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({3,13,15} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({13,15} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,2,5,12,14},w j)=(w 0+(w 2+(w 5+(w 12+w 14))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({2,5,12,14} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({5,12,14} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({12,14} : Finset (Fin 16))),sum_insert (by decide : (12:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{1,3,11,13,15},w j)=(w 1+(w 3+(w 11+(w 13+w 15))))
    simp only [sum_insert (by decide : (1:Fin 16)∉({3,11,13,15} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({11,13,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13,15} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{2,4,5,9,10,12},w j)=(w 2+(w 4+(w 5+(w 9+(w 10+w 12)))))
    simp only [sum_insert (by decide : (2:Fin 16)∉({4,5,9,10,12} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5,9,10,12} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({9,10,12} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({10,12} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({12} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{3,4,8,9,11,15},w j)=(w 3+(w 4+(w 8+(w 9+(w 11+w 15)))))
    simp only [sum_insert (by decide : (3:Fin 16)∉({4,8,9,11,15} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({8,9,11,15} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,11,15} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({11,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{5,7,10,12,14},w j)=(w 5+(w 7+(w 10+(w 12+w 14))))
    simp only [sum_insert (by decide : (5:Fin 16)∉({7,10,12,14} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({10,12,14} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({12,14} : Finset (Fin 16))),sum_insert (by decide : (12:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]

end
end SparseHalfSuite.ChvatalModel.Supports.Line27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.adjacency
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.matrix_ident
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.row_sum
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.rows
