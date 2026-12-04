import Rigidity_PatternFibres
import Rigidity_SecondCentreTable
import Rigidity_SecondResidual
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem middle_degree (sy : Symmetric E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) (k : Fin 4) (x : I) (here : φ x=middle k) :
    fibreField E φ w x (mate k)+fibreField E φ w x 20=push φ w 20 := by
  let f:=fibreField E φ w x
  let p:=push φ w
  have rest j : φ j∈remaining := absent_labels _ (fun i=>empty_unjoined_pair sy m w law positive reg high i (none i) j)
  have cut : (∑ j∈nearCore k,f j)=row (matrixOf E) w x := by
    rw [←fibre_ledger E φ w x]
    apply sum_subset (subset_univ _);intro j _ off;apply fibre_miss;intro y label edge
    apply off
    rw [←label];apply middle_neighbours _ _ (rest y)
    rw [←here];exact m.edge _ _ edge
  have take (j : Fin 25) (fix : forced (middle k) j) : f j=p j := by
    apply fibre_full;intro y hy;apply m.complete;simpa only [here,hy] using fix
  obtain ⟨p0,p9,p21,p22,_,_,_,_⟩:=residual_weights sy m w law positive reg high none
  let a:=(1/3-p 20)/2
  have bill₁ : f (anchor₁ k)=a := by rw [take _ (fixed_anchors k).1];rcases (anchor_targets k).1 with e|e <;> rw [e] <;> assumption
  have bill₂ : f (anchor₂ k)=a := by rw [take _ (fixed_anchors k).2];rcases (anchor_targets k).2 with e|e <;> rw [e] <;> assumption
  obtain ⟨h₁,h₂,h₃⟩:=different_core k
  unfold nearCore at cut
  rw [sum_insert h₁,sum_insert h₂,sum_insert (by simpa using h₃ : mate k∉({20}:Finset (Fin 25))),sum_singleton,reg,bill₁,bill₂] at cut
  change f (mate k)+f 20=p 20;dsimp only [a] at cut;linarith
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.middle_degree

