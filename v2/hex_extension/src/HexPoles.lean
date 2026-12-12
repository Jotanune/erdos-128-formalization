import HexWeights
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

def sidePole (d : Bool) (i : Fin 3) : Place:=if d then east i else west i

theorem pole_cover : ∀ b k d i, (∃ x,∀ m,seat b (label k (representative x)) m=some (sidePole d i))
    ∨ seat b (label k (core (k+1))) true=some (sidePole d i)
    ∨ seat b (label k (core (k+2))) true=some (sidePole d i) := by decide +kernel

theorem adjacent_indices : ∀ k:Fin 3, k≠k+1 ∧ k≠k+2:=by decide

variable [DecidableEq I]
namespace Ground
variable (h : Ground E w t φ)
include h
theorem poles (k : Fin 3) (live : RealEdge E φ k) {z : I} (hz : φ z=core k) (b d : Bool)
    (i : Fin 3) : 0<share E φ w k z b (.inr (sidePole d i)):=by
  have reached {j : Fin 3} (off : k≠j)
      (tag : seat b (label k (core j)) true=some (sidePole d i)) :
      0<share E φ w k z b (.inr (sidePole d i)):=by
    obtain ⟨y,x,hy,hx,e⟩:=h.pair k j live off
    have ok : contact E z x=true:=decide_eq_true (h.transfer k j live off hy hz hx e)
    refine share_pos _ h.pos (i:=x) ?_
    rw [outside_fibre,route,hx,ok]
    exact tag
  rcases pole_cover b k d i with ⟨j,f⟩|u|v
  · refine share_pos _ h.pos (i:=t j) ?_
    rw [outside_fibre,route,h.atlas.rooted]
    exact f _
  · exact reached (adjacent_indices k).1 u
  · exact reached (adjacent_indices k).2 v

omit [DecidableEq I] in
theorem inner_symm (k : Fin 3) : symm (innerMatrix E φ k):=by
  intro i j
  unfold innerMatrix matrixOf
  exact if_congr ⟨fun ⟨a,b,c⟩=>⟨b,a,h.sy c⟩,fun ⟨a,b,c⟩=>⟨b,a,h.sy c⟩⟩ rfl rfl

omit [DecidableEq I] in
theorem inner_pure (k : Fin 3) (i j : I) (same : tint k φ i=tint k φ j) :
    innerMatrix E φ k i j=0:=by
  have off : ∀ k i j,inCore k i→inCore k j→
      centreColour (label k i)=centreColour (label k j) →i=j:=by decide +kernel
  unfold innerMatrix matrixOf
  apply if_neg
  rintro ⟨a,d,e⟩
  have eq:=off k _ _ a d same
  have dis:=h.atlas.edge _ _ e
  rw [eq] at dis
  exact distinct_patterns _ dis

omit [DecidableEq I] in
theorem inner_free (k : Fin 3) (i j l : I) (a : 0 < innerMatrix E φ k i j)
    (d : 0 < innerMatrix E φ k i l) : innerMatrix E φ k j l=0:=by
  have ij:=(h.inner_info _ a).1
  have il:=(h.inner_info _ d).1
  unfold innerMatrix matrixOf
  apply if_neg
  exact fun e=>h.tf i j l ij e.2.2 (h.sy il)
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.pole_cover
#print axioms SparseHalfSuite.Graphon.Third.Six.adjacent_indices
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.poles
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.inner_symm
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.inner_pure
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.inner_free
