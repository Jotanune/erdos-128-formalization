import Rigidity_SupportCoreRows
import Rigidity_TetraTree
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def label : Fin 16→Fin 20 := ![0,1,2,4,5,6,7,8,9,10,12,13,15,16,17,19]
def near : Fin 16→Finset (Fin 16) := ![{6,7,8,9,10,11},{6,7,8,9,12},{6,7,8,10,11,13},{6,7,10,13,14},{6,8,9,10,11,15},{6,8,10,11,13,15},{0,1,2,3,4,5},{0,1,2,3,15},{0,1,2,4,5,14},{0,1,4,13,14},{0,2,3,4,5,12},{0,2,4,5,12,14},{1,10,11,13,15},{2,3,5,9,12},{3,8,9,11,15},{4,5,7,12,14}]
def E (i j : Fin 16) := decide (j∈near i)
def regZ : Fin 16→ℕ := ![1,2,1,2,1,1,1,2,1,2,1,1,2,2,2,2]
def root : Fin 4→Fin 16→ℚ := ![![(1/6),0,0,0,0,(1/6),0,(1/6),0,(1/6),0,0,0,(1/6),0,(1/6)],![0,0,(1/6),0,(1/6),0,0,(1/6),0,(1/6),0,0,0,(1/6),0,(1/6)],![0,(1/6),0,(1/6),0,0,(1/6),0,0,0,0,(1/6),(1/6),0,(1/6),0],![0,(1/6),0,(1/6),0,0,0,0,(1/6),0,(1/6),0,(1/6),0,(1/6),0]]

theorem adjacency : (∀ i j,label i=label j → i=j) ∧
    (∀ i,i∈active 45 ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧
    (∀ i j,E i j=E j i) ∧ ∀ i,3*loadRow E regZ i=∑ j,regZ j := by decide +kernel

theorem row_sum (w : V (Fin 16)) (i : Fin 16) : row (massMatrix E) w i=∑ j∈near i,w j := by
  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp
  unfold row;rw [←eq];simp only [Finset.sum_filter]
  apply sum_congr rfl;intro j _;by_cases h:j∈near i <;> simp [massMatrix,E,h]

theorem rows (w : V (Fin 16)) : ∀ i,row (massMatrix E) w i=![(w 6+(w 7+(w 8+(w 9+(w 10+w 11))))),(w 6+(w 7+(w 8+(w 9+w 12)))),(w 6+(w 7+(w 8+(w 10+(w 11+w 13))))),(w 6+(w 7+(w 10+(w 13+w 14)))),(w 6+(w 8+(w 9+(w 10+(w 11+w 15))))),(w 6+(w 8+(w 10+(w 11+(w 13+w 15))))),(w 0+(w 1+(w 2+(w 3+(w 4+w 5))))),(w 0+(w 1+(w 2+(w 3+w 15)))),(w 0+(w 1+(w 2+(w 4+(w 5+w 14))))),(w 0+(w 1+(w 4+(w 13+w 14)))),(w 0+(w 2+(w 3+(w 4+(w 5+w 12))))),(w 0+(w 2+(w 4+(w 5+(w 12+w 14))))),(w 1+(w 10+(w 11+(w 13+w 15)))),(w 2+(w 3+(w 5+(w 9+w 12)))),(w 3+(w 8+(w 9+(w 11+w 15)))),(w 4+(w 5+(w 7+(w 12+w 14))))] i := by
  intro i;rw [row_sum];fin_cases i
  · change (∑ j∈{6,7,8,9,10,11},w j)=(w 6+(w 7+(w 8+(w 9+(w 10+w 11)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,9,10,11} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,10,11} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({10,11} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,8,9,12},w j)=(w 6+(w 7+(w 8+(w 9+w 12))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,9,12} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,9,12} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,12} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({12} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,8,10,11,13},w j)=(w 6+(w 7+(w 8+(w 10+(w 11+w 13)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,8,10,11,13} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({8,10,11,13} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({10,11,13} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11,13} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,7,10,13,14},w j)=(w 6+(w 7+(w 10+(w 13+w 14))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({7,10,13,14} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({10,13,14} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({13,14} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,8,9,10,11,15},w j)=(w 6+(w 8+(w 9+(w 10+(w 11+w 15)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({8,9,10,11,15} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,10,11,15} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({10,11,15} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{6,8,10,11,13,15},w j)=(w 6+(w 8+(w 10+(w 11+(w 13+w 15)))))
    simp only [sum_insert (by decide : (6:Fin 16)∉({8,10,11,13,15} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({10,11,13,15} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11,13,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13,15} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,3,4,5},w j)=(w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,3,4,5} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({3,4,5} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({4,5} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,3,15},w j)=(w 0+(w 1+(w 2+(w 3+w 15))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,3,15} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,3,15} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({3,15} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,2,4,5,14},w j)=(w 0+(w 1+(w 2+(w 4+(w 5+w 14)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,2,4,5,14} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({2,4,5,14} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({4,5,14} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5,14} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,1,4,13,14},w j)=(w 0+(w 1+(w 4+(w 13+w 14))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({1,4,13,14} : Finset (Fin 16))),sum_insert (by decide : (1:Fin 16)∉({4,13,14} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({13,14} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,2,3,4,5,12},w j)=(w 0+(w 2+(w 3+(w 4+(w 5+w 12)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({2,3,4,5,12} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({3,4,5,12} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({4,5,12} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5,12} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({12} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{0,2,4,5,12,14},w j)=(w 0+(w 2+(w 4+(w 5+(w 12+w 14)))))
    simp only [sum_insert (by decide : (0:Fin 16)∉({2,4,5,12,14} : Finset (Fin 16))),sum_insert (by decide : (2:Fin 16)∉({4,5,12,14} : Finset (Fin 16))),sum_insert (by decide : (4:Fin 16)∉({5,12,14} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({12,14} : Finset (Fin 16))),sum_insert (by decide : (12:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{1,10,11,13,15},w j)=(w 1+(w 10+(w 11+(w 13+w 15))))
    simp only [sum_insert (by decide : (1:Fin 16)∉({10,11,13,15} : Finset (Fin 16))),sum_insert (by decide : (10:Fin 16)∉({11,13,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({13,15} : Finset (Fin 16))),sum_insert (by decide : (13:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{2,3,5,9,12},w j)=(w 2+(w 3+(w 5+(w 9+w 12))))
    simp only [sum_insert (by decide : (2:Fin 16)∉({3,5,9,12} : Finset (Fin 16))),sum_insert (by decide : (3:Fin 16)∉({5,9,12} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({9,12} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({12} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{3,8,9,11,15},w j)=(w 3+(w 8+(w 9+(w 11+w 15))))
    simp only [sum_insert (by decide : (3:Fin 16)∉({8,9,11,15} : Finset (Fin 16))),sum_insert (by decide : (8:Fin 16)∉({9,11,15} : Finset (Fin 16))),sum_insert (by decide : (9:Fin 16)∉({11,15} : Finset (Fin 16))),sum_insert (by decide : (11:Fin 16)∉({15} : Finset (Fin 16))),sum_singleton]
  · change (∑ j∈{4,5,7,12,14},w j)=(w 4+(w 5+(w 7+(w 12+w 14))))
    simp only [sum_insert (by decide : (4:Fin 16)∉({5,7,12,14} : Finset (Fin 16))),sum_insert (by decide : (5:Fin 16)∉({7,12,14} : Finset (Fin 16))),sum_insert (by decide : (7:Fin 16)∉({12,14} : Finset (Fin 16))),sum_insert (by decide : (12:Fin 16)∉({14} : Finset (Fin 16))),sum_singleton]

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.adjacency
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.row_sum
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.rows
