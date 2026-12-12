import Rigidity_SupportCoreRows
import Rigidity_TetraTree
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet5
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def label : Fin 14→Fin 20 := ![0,1,2,4,5,6,7,8,10,13,15,16,17,19]
def near : Fin 14→Finset (Fin 14) := ![{6,7,8,9},{6,7,8,10},{6,7,9,11},{6,7,11,12},{6,8,9,13},{6,9,11,13},{0,1,2,3,4,5},{0,1,2,3,13},{0,1,4,11,12},{0,2,4,5,10,12},{1,9,11,13},{2,3,5,8,10},{3,8,9,13},{4,5,7,10,12}]
def E (i j : Fin 14) := decide (j∈near i)
def regZ : Fin 14→ℕ := ![1,1,1,1,1,1,1,2,2,1,1,2,1,2]
def root : Fin 4→Fin 14→ℚ := ![![(1/6),0,0,0,0,(1/6),0,(1/6),(1/6),0,0,(1/6),0,(1/6)],![0,0,(1/6),0,(1/6),0,0,(1/6),(1/6),0,0,(1/6),0,(1/6)],![0,(1/6),0,(1/6),0,0,(1/6),0,0,(1/6),(1/6),0,(1/6),0],![0,(1/6),0,(1/6),0,0,(1/6),0,0,(1/6),(1/6),0,(1/6),0]]

theorem adjacency : (∀ i j,label i=label j → i=j) ∧
    (∀ i,i∈active 5 ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧
    (∀ i j,E i j=E j i) ∧ ∀ i,3*loadRow E regZ i=∑ j,regZ j := by decide +kernel

theorem row_sum (w : V (Fin 14)) (i : Fin 14) : row (massMatrix E) w i=∑ j∈near i,w j := by
  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp
  unfold row;rw [←eq];simp only [Finset.sum_filter]
  apply sum_congr rfl;intro j _;by_cases h:j∈near i <;> simp [massMatrix,E,h]

theorem rows (w : V (Fin 14)) : ∀ i,row (massMatrix E) w i=![(w 6+(w 7+(w 8+w 9))),(w 6+(w 7+(w 8+w 10))),(w 6+(w 7+(w 9+w 11))),(w 6+(w 7+(w 11+w 12))),(w 6+(w 8+(w 9+w 13))),(w 6+(w 9+(w 11+w 13))),(w 0+(w 1+(w 2+(w 3+(w 4+w 5))))),(w 0+(w 1+(w 2+(w 3+w 13)))),(w 0+(w 1+(w 4+(w 11+w 12)))),(w 0+(w 2+(w 4+(w 5+(w 10+w 12))))),(w 1+(w 9+(w 11+w 13))),(w 2+(w 3+(w 5+(w 8+w 10)))),(w 3+(w 8+(w 9+w 13))),(w 4+(w 5+(w 7+(w 10+w 12))))] i := by
  intro i;rw [row_sum];fin_cases i
  · change (∑ j∈{6,7,8,9},w j)=(w 6+(w 7+(w 8+w 9)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({7,8,9} : Finset (Fin 14))),sum_insert (by decide : (7:Fin 14)∉({8,9} : Finset (Fin 14))),sum_insert (by decide : (8:Fin 14)∉({9} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{6,7,8,10},w j)=(w 6+(w 7+(w 8+w 10)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({7,8,10} : Finset (Fin 14))),sum_insert (by decide : (7:Fin 14)∉({8,10} : Finset (Fin 14))),sum_insert (by decide : (8:Fin 14)∉({10} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{6,7,9,11},w j)=(w 6+(w 7+(w 9+w 11)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({7,9,11} : Finset (Fin 14))),sum_insert (by decide : (7:Fin 14)∉({9,11} : Finset (Fin 14))),sum_insert (by decide : (9:Fin 14)∉({11} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{6,7,11,12},w j)=(w 6+(w 7+(w 11+w 12)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({7,11,12} : Finset (Fin 14))),sum_insert (by decide : (7:Fin 14)∉({11,12} : Finset (Fin 14))),sum_insert (by decide : (11:Fin 14)∉({12} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{6,8,9,13},w j)=(w 6+(w 8+(w 9+w 13)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({8,9,13} : Finset (Fin 14))),sum_insert (by decide : (8:Fin 14)∉({9,13} : Finset (Fin 14))),sum_insert (by decide : (9:Fin 14)∉({13} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{6,9,11,13},w j)=(w 6+(w 9+(w 11+w 13)))
    simp only [sum_insert (by decide : (6:Fin 14)∉({9,11,13} : Finset (Fin 14))),sum_insert (by decide : (9:Fin 14)∉({11,13} : Finset (Fin 14))),sum_insert (by decide : (11:Fin 14)∉({13} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{0,1,2,3,4,5},w j)=(w 0+(w 1+(w 2+(w 3+(w 4+w 5)))))
    simp only [sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5} : Finset (Fin 14))),sum_insert (by decide : (1:Fin 14)∉({2,3,4,5} : Finset (Fin 14))),sum_insert (by decide : (2:Fin 14)∉({3,4,5} : Finset (Fin 14))),sum_insert (by decide : (3:Fin 14)∉({4,5} : Finset (Fin 14))),sum_insert (by decide : (4:Fin 14)∉({5} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{0,1,2,3,13},w j)=(w 0+(w 1+(w 2+(w 3+w 13))))
    simp only [sum_insert (by decide : (0:Fin 14)∉({1,2,3,13} : Finset (Fin 14))),sum_insert (by decide : (1:Fin 14)∉({2,3,13} : Finset (Fin 14))),sum_insert (by decide : (2:Fin 14)∉({3,13} : Finset (Fin 14))),sum_insert (by decide : (3:Fin 14)∉({13} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{0,1,4,11,12},w j)=(w 0+(w 1+(w 4+(w 11+w 12))))
    simp only [sum_insert (by decide : (0:Fin 14)∉({1,4,11,12} : Finset (Fin 14))),sum_insert (by decide : (1:Fin 14)∉({4,11,12} : Finset (Fin 14))),sum_insert (by decide : (4:Fin 14)∉({11,12} : Finset (Fin 14))),sum_insert (by decide : (11:Fin 14)∉({12} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{0,2,4,5,10,12},w j)=(w 0+(w 2+(w 4+(w 5+(w 10+w 12)))))
    simp only [sum_insert (by decide : (0:Fin 14)∉({2,4,5,10,12} : Finset (Fin 14))),sum_insert (by decide : (2:Fin 14)∉({4,5,10,12} : Finset (Fin 14))),sum_insert (by decide : (4:Fin 14)∉({5,10,12} : Finset (Fin 14))),sum_insert (by decide : (5:Fin 14)∉({10,12} : Finset (Fin 14))),sum_insert (by decide : (10:Fin 14)∉({12} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{1,9,11,13},w j)=(w 1+(w 9+(w 11+w 13)))
    simp only [sum_insert (by decide : (1:Fin 14)∉({9,11,13} : Finset (Fin 14))),sum_insert (by decide : (9:Fin 14)∉({11,13} : Finset (Fin 14))),sum_insert (by decide : (11:Fin 14)∉({13} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{2,3,5,8,10},w j)=(w 2+(w 3+(w 5+(w 8+w 10))))
    simp only [sum_insert (by decide : (2:Fin 14)∉({3,5,8,10} : Finset (Fin 14))),sum_insert (by decide : (3:Fin 14)∉({5,8,10} : Finset (Fin 14))),sum_insert (by decide : (5:Fin 14)∉({8,10} : Finset (Fin 14))),sum_insert (by decide : (8:Fin 14)∉({10} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{3,8,9,13},w j)=(w 3+(w 8+(w 9+w 13)))
    simp only [sum_insert (by decide : (3:Fin 14)∉({8,9,13} : Finset (Fin 14))),sum_insert (by decide : (8:Fin 14)∉({9,13} : Finset (Fin 14))),sum_insert (by decide : (9:Fin 14)∉({13} : Finset (Fin 14))),sum_singleton]
  · change (∑ j∈{4,5,7,10,12},w j)=(w 4+(w 5+(w 7+(w 10+w 12))))
    simp only [sum_insert (by decide : (4:Fin 14)∉({5,7,10,12} : Finset (Fin 14))),sum_insert (by decide : (5:Fin 14)∉({7,10,12} : Finset (Fin 14))),sum_insert (by decide : (7:Fin 14)∉({10,12} : Finset (Fin 14))),sum_insert (by decide : (10:Fin 14)∉({12} : Finset (Fin 14))),sum_singleton]

end
end SparseHalfSuite.ChvatalModel.Supports.Tet5
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet5.adjacency
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet5.row_sum
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet5.rows
