import Rigidity_ChvatalFrame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section

def reorder : Fin 3→Fin 12→Fin 12 := ![![5,2,1,3,11,0,6,8,7,10,9,4],![2,5,0,6,8,1,3,11,4,9,10,7],![4,7,11,9,0,8,10,1,5,3,6,2]]

theorem reorder_facts : (∀ k i,reorder k (reorder k i)=i) ∧
    (∀ k i j,reorder k j∈near (reorder k i) ↔ j∈near i) := by decide +kernel

def symmetry (k : Fin 3) : Fin 12≃Fin 12 :=
  ⟨reorder k,reorder k,reorder_facts.1 k,reorder_facts.1 k⟩

theorem symmetry_cost (k : Fin 3) (w : V (Fin 12)) (hw : capacities w) :
    beta A (w∘reorder k)=beta A w := by
  have adj : (fun i j=>A (symmetry k i) (symmetry k j))=A := by
    funext i j;unfold A;change (if reorder k j∈near (reorder k i) then (1:ℝ) else 0)=_
    simp only [reorder_facts.2 k i j]
  have eq:=Cuts.relabel_beta (symmetry k) A hw
  rw [adj] at eq;exact eq

theorem transform_0 (s t : ℝ) : laws s t ∘reorder 0=laws (1/6-s) (t) := by
  funext i;fin_cases i
  · change 1/6-(s)=1/6-s;ring
  · change s=1/6-(1/6-s);ring
  · change 1/6-(s)=1/6-s;ring
  · change 1/6-(t)=1/6-(t);ring
  · change t=t;ring
  · change s=1/6-(1/6-s);ring
  · change t=t;ring
  · change 1/6-(t)=1/6-(t);ring
  · change 1/6-(t)=1/6-(t);ring
  · change s=1/6-(1/6-s);ring
  · change 1/6-(s)=1/6-s;ring
  · change t=t;ring

theorem transform_1 (s t : ℝ) : laws s t ∘reorder 1=laws (s) (1/6-t) := by
  funext i;fin_cases i
  · change s=s;ring
  · change 1/6-(s)=1/6-(s);ring
  · change s=s;ring
  · change t=1/6-(1/6-t);ring
  · change 1/6-(t)=1/6-t;ring
  · change 1/6-(s)=1/6-(s);ring
  · change 1/6-(t)=1/6-t;ring
  · change t=1/6-(1/6-t);ring
  · change t=1/6-(1/6-t);ring
  · change 1/6-(s)=1/6-(s);ring
  · change s=s;ring
  · change 1/6-(t)=1/6-t;ring

theorem transform_2 (s t : ℝ) : laws s t ∘reorder 2=laws (t) (s) := by
  funext i;fin_cases i
  · change t=t;ring
  · change 1/6-(t)=1/6-(t);ring
  · change t=t;ring
  · change 1/6-(s)=1/6-(s);ring
  · change s=s;ring
  · change 1/6-(t)=1/6-(t);ring
  · change s=s;ring
  · change 1/6-(s)=1/6-(s);ring
  · change 1/6-(s)=1/6-(s);ring
  · change 1/6-(t)=1/6-(t);ring
  · change t=t;ring
  · change s=s;ring

end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.reorder_facts
#print axioms SparseHalfSuite.ChvatalModel.symmetry_cost
#print axioms SparseHalfSuite.ChvatalModel.transform_0
#print axioms SparseHalfSuite.ChvatalModel.transform_1
#print axioms SparseHalfSuite.ChvatalModel.transform_2
