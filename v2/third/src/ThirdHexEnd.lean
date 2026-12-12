import ThirdHexReceipt
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


def triad : Fin 9→Fin 3:=![0,1,2,1,2,1,2,0,0]
theorem conflict : ∀ i j,j∈available i → triad i=triad j →
    (i=7 ∨ i=8) ∧ (j=7 ∨ j=8) := by decide +kernel
theorem last_two : ∀ k j,label k j=7 ∨ label k j=8 →
    j=core (k+1) ∨ j=core (k+2):=by decide +kernel

namespace Ground
variable (h : Ground E w t φ)
include h
theorem colours (k : Fin 3) (alone : ∀ l,l≠k → ¬RealEdge E φ l) {z : I}
    (cheap : gap E φ w k z≤0) : ThreeColours E := by
  have full (x) (tag : label k (φ x)=7 ∨ label k (φ x)=8) : E z x:=by
    by_contra miss
    have e:=field_gap (δ:=φ) h.pos miss
    have f (i) : fibreField E φ w z (core i)≤hub φ w i:=field_cap h.law z _
    unfold gap coreDegree at cheap
    rcases last_two _ _ tag with hx|hx <;> rw [hx] at e <;>
      change _<hub φ w _ at e <;> linarith only [e,f (k+1),f (k+2),cheap]
  refine ⟨triad ∘ label k ∘ φ,?_⟩
  intro x y same edge
  have present : label k (φ y)∈available (label k (φ x)) := by
    have given:=h.upper k alone x y
    by_contra none
    norm_num [matrixOf,edge,overlay,none] at given
  obtain ⟨a,b⟩:=conflict _ _ present same
  exact h.tf _ _ _ (full x a) edge (h.sy (full y b))
end Ground

def LastCase (E : I→I→Prop) [DecidableRel E] (w : V I) :=
  ∃ (t : Fin 6→I) (φ : I→Fin 9) (k : Fin 3), Ground E w t φ ∧ RealEdge E φ k ∧
    (∀ l,l≠k → ¬RealEdge E φ l) ∧ ∀ z,φ z=core k→0<gap E φ w k z ∧ gap E φ w k z≤7/150

theorem pair_index : ∀ k l : Fin 3,l≠k → ∃ d,
    (k=d+1 ∧ l=d+2) ∨ (k=d+2 ∧ l=d+1):=by decide +kernel

theorem endpoint_reduced [DecidableEq I] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E) (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3≤row (matrixOf E) w i) (costly : 1/50≤beta (matrixOf E) w) :
    FourOccurrenceProperty E ∨ ThreeColours E ∨ LastCase E w := by
  rcases endpoint_alternatives sy ir tf maxi w law positive low with d|c|hex|strict
  · exact Or.inl d
  · exact Or.inr (Or.inl c)
  · obtain ⟨t,φ,_,atlas,hubs,⟨k,live⟩,fixed⟩:=hex
    have h : Ground E w t φ:=⟨sy,ir,tf,maxi,atlas,hubs,fixed,law,positive,low⟩
    have alone (l) (off : l≠k) (active : RealEdge E φ l) : False:=by
      obtain ⟨d,tag⟩:=pair_index k l off
      have strict : beta (matrixOf E) w≤23/1152:=by
        rcases tag with ⟨a,b⟩|⟨a,b⟩
        · exact h.two_active d (a ▸ live) (b ▸ active)
        · exact h.two_active d (b ▸ active) (a ▸ live)
      linarith only [strict,costly]
    by_cases c : ThreeColours E
    · exact Or.inr (Or.inl c)
    refine Or.inr (Or.inr ⟨t,φ,k,h,live,alone,?_⟩)
    intro z hz
    exact ⟨lt_of_not_ge (fun cheap=>c (h.colours k alone cheap)),
      (h.single_bound k alone hz live).resolve_right costly.not_gt⟩
  · linarith only [strict,costly]

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.conflict
#print axioms SparseHalfSuite.Graphon.Third.Six.last_two
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.colours
#print axioms SparseHalfSuite.Graphon.Third.Six.endpoint_reduced
