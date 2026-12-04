import Rigidity_Tetra45Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def reorderSite : Fin 8→Fin 16→Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![0,1,4,14,2,5,8,9,6,7,11,10,12,15,3,13],![2,3,0,1,5,4,6,7,10,13,8,11,14,9,12,15],![2,3,5,12,0,4,10,13,6,7,11,8,14,15,1,9],![6,7,8,9,10,11,0,1,2,3,4,5,15,14,13,12],![6,7,10,13,8,11,2,3,0,1,5,4,15,12,9,14],![8,9,6,7,11,10,0,1,4,14,2,5,13,3,15,12],![8,9,11,15,6,10,4,14,0,1,5,2,13,12,7,3]]
def undoSite : Fin 8→Fin 16→Fin 16 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],![0,1,4,14,2,5,8,9,6,7,11,10,12,15,3,13],![2,3,0,1,5,4,6,7,10,13,8,11,14,9,12,15],![4,14,0,1,5,2,8,9,11,15,6,10,3,7,12,13],![6,7,8,9,10,11,0,1,2,3,4,5,15,14,13,12],![8,9,6,7,11,10,0,1,4,14,2,5,13,3,15,12],![6,7,10,13,8,11,2,3,0,1,5,4,15,12,9,14],![8,9,11,15,6,10,4,14,0,1,5,2,13,12,7,3]]
def reorderMass : Fin 8→Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![1,0,2,3],![1,0,3,2],![2,3,0,1],![2,3,1,0],![3,2,0,1],![3,2,1,0]]
def undoMass : Fin 8→Fin 4→Fin 4 := ![![0,1,2,3],![0,1,3,2],![1,0,2,3],![1,0,3,2],![2,3,0,1],![3,2,0,1],![2,3,1,0],![3,2,1,0]]

theorem inverse_tables : (∀ k i,undoSite k (reorderSite k i)=i) ∧ (∀ k i,reorderSite k (undoSite k i)=i) ∧
    (∀ k j,undoMass k (reorderMass k j)=j) ∧ ∀ k j,reorderMass k (undoMass k j)=j := by decide +kernel

theorem invariants : (∀ k i j,E (reorderSite k i) (reorderSite k j)=E i j) ∧
    (∀ k j i,root (reorderMass k j) (reorderSite k i)=root j i) ∧
    (∀ j i,0≤root j i) ∧ ∀ j,(∑ i,root j i)=1 := by decide +kernel

def sitePerm (k : Fin 8) : Fin 16≃Fin 16 := ⟨_,_,inverse_tables.1 k,inverse_tables.2.1 k⟩
def massPerm (k : Fin 8) : Fin 4≃Fin 4 := ⟨_,_,inverse_tables.2.2.1 k,inverse_tables.2.2.2 k⟩

theorem sorted (q : V (Fin 4)) : ∃ k : Fin 8,let a:=q∘reorderMass k;
    a 1≤a 0 ∧ a 3≤a 2 ∧ a 0+a 1≤a 2+a 3 := by
  by_cases order : q 0+q 1≤q 2+q 3
  · by_cases fst : q 1≤q 0
    · by_cases snd : q 3≤q 2
      · refine ⟨0,?_⟩
        change q 1≤q 0 ∧ q 3≤q 2 ∧ q 0+q 1≤q 2+q 3
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
      · refine ⟨1,?_⟩
        change q 1≤q 0 ∧ q 2≤q 3 ∧ q 0+q 1≤q 3+q 2
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
    · by_cases snd : q 3≤q 2
      · refine ⟨2,?_⟩
        change q 0≤q 1 ∧ q 3≤q 2 ∧ q 1+q 0≤q 2+q 3
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
      · refine ⟨3,?_⟩
        change q 0≤q 1 ∧ q 2≤q 3 ∧ q 1+q 0≤q 3+q 2
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
  · by_cases fst : q 3≤q 2
    · by_cases snd : q 1≤q 0
      · refine ⟨4,?_⟩
        change q 3≤q 2 ∧ q 1≤q 0 ∧ q 2+q 3≤q 0+q 1
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
      · refine ⟨5,?_⟩
        change q 3≤q 2 ∧ q 0≤q 1 ∧ q 2+q 3≤q 1+q 0
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
    · by_cases snd : q 1≤q 0
      · refine ⟨6,?_⟩
        change q 2≤q 3 ∧ q 1≤q 0 ∧ q 3+q 2≤q 0+q 1
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩
      · refine ⟨7,?_⟩
        change q 2≤q 3 ∧ q 0≤q 1 ∧ q 3+q 2≤q 1+q 0
        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.inverse_tables
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.invariants
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.sorted
