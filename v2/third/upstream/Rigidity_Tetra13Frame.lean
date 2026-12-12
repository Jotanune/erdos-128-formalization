import Rigidity_SupportCoreRows
import Rigidity_TetraTree
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet13
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def label : Fin 15→Fin 20 := ![0,1,2,4,5,6,7,8,9,10,13,15,16,17,19]
def near : Fin 15→Finset (Fin 15) := ![{6,7,8,9,10},{6,7,8,9,11},{6,7,8,10,12},{6,7,12,13},{6,8,9,10,14},{6,8,10,12,14},{0,1,2,3,4,5},{0,1,2,3,14},{0,1,2,4,5,13},{0,1,4,12,13},{0,2,4,5,11,13},{1,10,12,14},{2,3,5,9,11},{3,8,9,10,14},{4,5,7,11,13}]
def E (i j : Fin 15) := decide (j∈near i)
def regZ : Fin 15→ℕ := ![1,1,0,1,0,1,1,1,0,1,1,1,1,1,1]
def root : Fin 4→Fin 15→ℚ := ![![(1/6),0,0,0,0,(1/6),0,(1/6),0,(1/6),0,0,(1/6),0,(1/6)],![0,0,(1/6),0,(1/6),0,0,(1/6),0,(1/6),0,0,(1/6),0,(1/6)],![0,(1/6),0,(1/6),0,0,(1/6),0,0,0,(1/6),(1/6),0,(1/6),0],![0,(1/9),(1/9),0,0,(1/9),0,(1/9),(1/9),(1/9),0,0,(1/9),(1/9),(1/9)]]

theorem adjacency : (∀ i j,label i=label j → i=j) ∧
    (∀ i,i∈active 13 ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧
    (∀ i j,E i j=E j i) ∧ ∀ i,3*loadRow E regZ i=∑ j,regZ j := by decide +kernel

theorem row_sum (w : V (Fin 15)) (i : Fin 15) : row (massMatrix E) w i=∑ j∈near i,w j := by
  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp
  unfold row;rw [←eq];simp only [Finset.sum_filter]
  apply sum_congr rfl;intro j _;by_cases h:j∈near i <;> simp [massMatrix,E,h]

theorem rows (w : V (Fin 15)) : ∀ i,row (massMatrix E) w i=![(w 6+(w 7+(w 8+(w 9+w 10)))),(w 6+(w 7+(w 8+(w 9+w 11)))),(w 6+(w 7+(w 8+(w 10+w 12)))),(w 6+(w 7+(w 12+w 13))),(w 6+(w 8+(w 9+(w 10+w 14)))),(w 6+(w 8+(w 10+(w 12+w 14)))),(w 0+(w 1+(w 2+(w 3+(w 4+w 5))))),(w 0+(w 1+(w 2+(w 3+w 14)))),(w 0+(w 1+(w 2+(w 4+(w 5+w 13))))),(w 0+(w 1+(w 4+(w 12+w 13)))),(w 0+(w 2+(w 4+(w 5+(w 11+w 13))))),(w 1+(w 10+(w 12+w 14))),(w 2+(w 3+(w 5+(w 9+w 11)))),(w 3+(w 8+(w 9+(w 10+w 14)))),(w 4+(w 5+(w 7+(w 11+w 13))))] i := by
  intro i;rw [row_sum];fin_cases i
  · change (∑ j∈{6,7,8,9,10},w j)=(w 6+(w 7+(w 8+(w 9+w 10))))
    simp only [sum_insert (by decide : (6:Fin 15)∉({7,8,9,10} : Finset (Fin 15))),sum_insert (by decide : (7:Fin 15)∉({8,9,10} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({9,10} : Finset (Fin 15))),sum_insert (by decide : (9:Fin 15)∉({10} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{6,7,8,9,11},w j)=(w 6+(w 7+(w 8+(w 9+w 11))))
    simp only [sum_insert (by decide : (6:Fin 15)∉({7,8,9,11} : Finset (Fin 15))),sum_insert (by decide : (7:Fin 15)∉({8,9,11} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({9,11} : Finset (Fin 15))),sum_insert (by decide : (9:Fin 15)∉({11} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{6,7,8,10,12},w j)=(w 6+(w 7+(w 8+(w 10+w 12))))
    simp only [sum_insert (by decide : (6:Fin 15)∉({7,8,10,12} : Finset (Fin 15))),sum_insert (by decide : (7:Fin 15)∉({8,10,12} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({10,12} : Finset (Fin 15))),sum_insert (by decide : (10:Fin 15)∉({12} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{6,7,12,13},w j)=(w 6+(w 7+(w 12+w 13)))
    simp only [sum_insert (by decide : (6:Fin 15)∉({7,12,13} : Finset (Fin 15))),sum_insert (by decide : (7:Fin 15)∉({12,13} : Finset (Fin 15))),sum_insert (by decide : (12:Fin 15)∉({13} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{6,8,9,10,14},w j)=(w 6+(w 8+(w 9+(w 10+w 14))))
    simp only [sum_insert (by decide : (6:Fin 15)∉({8,9,10,14} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({9,10,14} : Finset (Fin 15))),sum_insert (by decide : (9:Fin 15)∉({10,14} : Finset (Fin 15))),sum_insert (by decide : (10:Fin 15)∉({14} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{6,8,10,12,14},w j)=(w 6+(w 8+(w 10+(w 12+w 14))))
    simp only [sum_insert (by decide : (6:Fin 15)∉({8,10,12,14} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({10,12,14} : Finset (Fin 15))),sum_insert (by decide : (10:Fin 15)∉({12,14} : Finset (Fin 15))),sum_insert (by decide : (12:Fin 15)∉({14} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{0,1,2,3,4,5},w j)=(w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))
    simp only [sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5} : Finset (Fin 15))),sum_insert (by decide : (1:Fin 15)∉({2,3,4,5} : Finset (Fin 15))),sum_insert (by decide : (2:Fin 15)∉({3,4,5} : Finset (Fin 15))),sum_insert (by decide : (3:Fin 15)∉({4,5} : Finset (Fin 15))),sum_insert (by decide : (4:Fin 15)∉({5} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{0,1,2,3,14},w j)=(w 0+(w 1+(w 2+(w 3+w 14))))
    simp only [sum_insert (by decide : (0:Fin 15)∉({1,2,3,14} : Finset (Fin 15))),sum_insert (by decide : (1:Fin 15)∉({2,3,14} : Finset (Fin 15))),sum_insert (by decide : (2:Fin 15)∉({3,14} : Finset (Fin 15))),sum_insert (by decide : (3:Fin 15)∉({14} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{0,1,2,4,5,13},w j)=(w 0+(w 1+(w 2+(w 4+(w 5+w 13)))))
    simp only [sum_insert (by decide : (0:Fin 15)∉({1,2,4,5,13} : Finset (Fin 15))),sum_insert (by decide : (1:Fin 15)∉({2,4,5,13} : Finset (Fin 15))),sum_insert (by decide : (2:Fin 15)∉({4,5,13} : Finset (Fin 15))),sum_insert (by decide : (4:Fin 15)∉({5,13} : Finset (Fin 15))),sum_insert (by decide : (5:Fin 15)∉({13} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{0,1,4,12,13},w j)=(w 0+(w 1+(w 4+(w 12+w 13))))
    simp only [sum_insert (by decide : (0:Fin 15)∉({1,4,12,13} : Finset (Fin 15))),sum_insert (by decide : (1:Fin 15)∉({4,12,13} : Finset (Fin 15))),sum_insert (by decide : (4:Fin 15)∉({12,13} : Finset (Fin 15))),sum_insert (by decide : (12:Fin 15)∉({13} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{0,2,4,5,11,13},w j)=(w 0+(w 2+(w 4+(w 5+(w 11+w 13)))))
    simp only [sum_insert (by decide : (0:Fin 15)∉({2,4,5,11,13} : Finset (Fin 15))),sum_insert (by decide : (2:Fin 15)∉({4,5,11,13} : Finset (Fin 15))),sum_insert (by decide : (4:Fin 15)∉({5,11,13} : Finset (Fin 15))),sum_insert (by decide : (5:Fin 15)∉({11,13} : Finset (Fin 15))),sum_insert (by decide : (11:Fin 15)∉({13} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{1,10,12,14},w j)=(w 1+(w 10+(w 12+w 14)))
    simp only [sum_insert (by decide : (1:Fin 15)∉({10,12,14} : Finset (Fin 15))),sum_insert (by decide : (10:Fin 15)∉({12,14} : Finset (Fin 15))),sum_insert (by decide : (12:Fin 15)∉({14} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{2,3,5,9,11},w j)=(w 2+(w 3+(w 5+(w 9+w 11))))
    simp only [sum_insert (by decide : (2:Fin 15)∉({3,5,9,11} : Finset (Fin 15))),sum_insert (by decide : (3:Fin 15)∉({5,9,11} : Finset (Fin 15))),sum_insert (by decide : (5:Fin 15)∉({9,11} : Finset (Fin 15))),sum_insert (by decide : (9:Fin 15)∉({11} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{3,8,9,10,14},w j)=(w 3+(w 8+(w 9+(w 10+w 14))))
    simp only [sum_insert (by decide : (3:Fin 15)∉({8,9,10,14} : Finset (Fin 15))),sum_insert (by decide : (8:Fin 15)∉({9,10,14} : Finset (Fin 15))),sum_insert (by decide : (9:Fin 15)∉({10,14} : Finset (Fin 15))),sum_insert (by decide : (10:Fin 15)∉({14} : Finset (Fin 15))),sum_singleton]
  · change (∑ j∈{4,5,7,11,13},w j)=(w 4+(w 5+(w 7+(w 11+w 13))))
    simp only [sum_insert (by decide : (4:Fin 15)∉({5,7,11,13} : Finset (Fin 15))),sum_insert (by decide : (5:Fin 15)∉({7,11,13} : Finset (Fin 15))),sum_insert (by decide : (7:Fin 15)∉({11,13} : Finset (Fin 15))),sum_insert (by decide : (11:Fin 15)∉({13} : Finset (Fin 15))),sum_singleton]

end
end SparseHalfSuite.ChvatalModel.Supports.Tet13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.adjacency
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.row_sum
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet13.rows
