import Rigidity_SecondPalette
import Rigidity_SecondActive
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section

def reducedStar : Fin 12→Finset (Fin 25):=![{0,5,6},{9,14,15},{9,14,15},{9,20,21},{9,20,22},{0,5,6},
  {0,20,21},{0,20,22},{5,14,22},{5,14,22},{6,15,21},{6,15,21}]
theorem reduced_stars : ∀ k,star k∩remaining=reducedStar k := by decide +kernel
theorem independent_triples : meeting {9,22,14} ∧ meeting {9,21,15} := by decide +kernel

theorem residual_law (p : V (Fin 25)) (outside : ∀ i,i∉remaining → p i=0)
    (stars : ∀ k,value p (star k)=1/3) (upper : ∀ S,meeting S → value p S≤1/3) :
    let a:=(1/3-p 20)/2
    p 0=a ∧ p 9=a ∧ p 21=a ∧ p 22=a ∧ p 5=p 15 ∧ p 6=p 14 ∧ p 5+p 6=(1/3+p 20)/2 ∧ 1/9≤p 20 := by
  intro a
  have eq (k : Fin 12) : value p (reducedStar k)=1/3 := by
    rw [←reduced_stars,←stars k]
    apply sum_subset (inter_subset_left)
    intro i hi off;apply outside i;exact fun hr=>off (mem_inter.mpr ⟨hi,hr⟩)
  have e0:=eq 0;have e1:=eq 1;have e3:=eq 3;have e4:=eq 4
  have e6:=eq 6;have e8:=eq 8;have e10:=eq 10
  have u:=upper _ independent_triples.1;have v:=upper _ independent_triples.2
  change value p {0,5,6}=1/3 at e0
  change value p {9,14,15}=1/3 at e1
  change value p {9,20,21}=1/3 at e3
  change value p {9,20,22}=1/3 at e4
  change value p {0,20,21}=1/3 at e6
  change value p {5,14,22}=1/3 at e8
  change value p {6,15,21}=1/3 at e10
  simp (disch := decide) only [value,Finset.sum_insert,Finset.sum_singleton] at e0 e1 e3 e4 e6 e8 e10 u v
  dsimp only [a];refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem residual_weights {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) :
    let p:=push φ w
    let a:=(1/3-p 20)/2
    p 0=a ∧ p 9=a ∧ p 21=a ∧ p 22=a ∧ p 5=p 15 ∧ p 6=p 14 ∧ p 5+p 6=(1/3+p 20)/2 ∧ 1/9≤p 20 := by
  have rest x : φ x∈remaining:=absent_labels _ (fun i=>empty_unjoined_pair sy m w law positive reg high i (none i) x)
  obtain ⟨eq,cap⟩:=constraints m w reg high
  apply residual_law _ _ eq cap
  intro i absent;have nowhere (x : I) : φ x≠i:=fun h=>absent (h ▸ rest x)
  simp [push,nowhere]
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.reduced_stars
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.independent_triples
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.residual_law
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.residual_weights

