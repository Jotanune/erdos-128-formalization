import ThirdHexFloor
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


theorem different : ∀ i j : Fin 3, i≠j → j=i+1 ∨ j=i+2:=by decide +kernel

namespace Ground
variable (h : Ground E w t φ)
include h

theorem absent (k l : Fin 3) (off : k≠l) {z : I} (none : ∀ x,φ x=core l→ ¬E z x) :
    hub φ w l≤gap E φ w k z := by
  have zero:=fibre_miss (w:=w) none
  have f (i) : fibreField E φ w z (core i)≤hub φ w i:=field_cap h.law z _
  unfold gap coreDegree
  rcases different k l off with rfl|rfl <;> linarith only [zero,f (k+1),f (k+2)]

theorem pair (k l : Fin 3) (live : RealEdge E φ k) (off : k≠l) :
    ∃ z x,φ z=core k ∧ φ x=core l ∧ E z x := by
  by_contra! empty
  obtain ⟨z,hz⟩:=h.hubs k
  obtain ⟨x,hx⟩:=h.hubs l
  have a:=h.absent k l off (z:=z) (fun u hu=>empty z u hz hu)
  have b:=h.absent l k off.symm (z:=x) (fun u hu edge=>empty u x hu hx (h.sy edge))
  linarith only [a,b,h.gap_lt k hz live,h.gap_le l hx]

theorem same (k : Fin 3) (live : RealEdge E φ k) {z z' : I}
    (hz : φ z=core k) (hz' : φ z'=core k) : gap E φ w k z=gap E φ w k z' := by
  have eq (l : Fin 3) (loc : l=k+1 ∨ l=k+2) :
      fibreField E φ w z (core l)=fibreField E φ w z' (core l):=by
    apply sum_congr rfl
    intro x _
    exact if_congr (h.fixed _ live _ _ _ hz hz' (by
      rw [x.property]
      exact loc.imp (congrArg core) (congrArg core))) rfl rfl
  unfold gap coreDegree
  rw [eq _ (Or.inl rfl),eq _ (Or.inr rfl)]

theorem head_side (k : Fin 3) (b : Bool) {z : I} (hz : φ z=core k) :
    wing φ w k-hub φ w k+gap E φ w k z≤fibreField E φ w z (side k b) := by
  have a : fibreField E φ w z (first k)≤wing φ w k:=h.cap k false z
  have c : fibreField E φ w z (last k)≤wing φ w k:=h.cap k true z
  cases b
  · change _≤fibreField E φ w z (first k)
    linarith only [a,c,h.head_low k hz]
  · change _≤fibreField E φ w z (last k)
    linarith only [a,c,h.head_low k hz]

theorem touching (k : Fin 3) (b : Bool) {x z : I}
    (hz : φ z=core k) (edge : E z x) :
    fibreField E φ w x (side k (!b))+gap E φ w k z≤hub φ w k := by
  have a:=anti (δ:=φ) h.sy h.tf h.law edge (side k (!b))
  rw [h.pair_mass] at a
  linarith only [a,h.head_side k (!b) hz]

theorem spoke (k : Fin 3) (live : RealEdge E φ k) (b : Bool) {x z : I}
    (hx : φ x=side k b) (hz : φ z=core k) :
    gap E φ w k z≤fibreField E φ w x (core k) := by
  obtain ⟨y,hy,e⟩:=touch h.sy h.maxi h.atlas k b x hx
  linarith only [h.same k live hz hy,h.touching k b hy e,h.side_low k b hx]

theorem loss (k : Fin 3) (live : RealEdge E φ k) {z : I} (hz : φ z=core k) :
    2*gap E φ w k z≤hub φ w k := by
  obtain ⟨x,y,e⟩:=live
  have a:=anti (δ:=φ) h.sy h.tf h.law e (core k)
  change _≤hub φ w k at a
  have b:=h.spoke k ⟨x,y,e⟩ false x.property hz
  have c:=h.spoke k ⟨x,y,e⟩ true y.property hz
  linarith only [a,b,c]
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.absent
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.pair
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.same
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.head_side
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.touching
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.spoke
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.loss
