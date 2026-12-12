import HexOrder
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

def arc (k : Fin 3) (i j : Fin 9) :=
  i=first k ∧ j=last k ∨ i=last k ∧ j=core k ∨ i=core k ∧ j=first k
instance (k : Fin 3) (i j : Fin 9) : Decidable (arc k i j) := by unfold arc;infer_instance

theorem winding : ∀ k i j,inCore k i → inCore k j → i≠j → arc k i j ∨ arc k j i :=
  by decide +kernel
theorem separate : ∀ k, last k≠first k ∧ core k≠first k ∧ core k≠last k :=
  by decide +kernel

namespace Ground
variable (h : Ground E w t φ)
include h
theorem inner_info (k : Fin 3) {i j : I} (edge : 0 < innerMatrix E φ k i j) :
    E i j ∧ (arc k (φ i) (φ j) ∨ arc k (φ j) (φ i)):=by
  have ok : insideAdj E φ k i j:=by
    by_contra miss
    simp [innerMatrix,matrixOf,miss] at edge
  obtain ⟨a,b,c⟩:=ok
  refine ⟨c,winding _ _ _ a b ?_⟩
  intro eq
  have dis:=h.atlas.edge _ _ c
  rw [eq] at dis
  exact distinct_patterns _ dis

theorem drops (k : Fin 3) (fall : ∀ z,φ z=core k→0<gap E φ w k z)
    {i j : I} (e : E i j) (dir : arc k (φ i) (φ j)) :
    tint k φ j=tint k φ i+1 ∧ earlier (tint k φ) (height E w φ k) i j:=by
  have a:=tint_cases (φ:=φ) k i
  have b:=tint_cases (φ:=φ) k j
  obtain ⟨lf,cf,cl⟩:=separate k
  rcases dir with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · rw [a.1 u,b.2.1 v]
    refine ⟨by decide,?_⟩
    have d:=h.side_low k false u
    have f:=anti (δ:=φ) h.sy h.tf h.law e (core k)
    change hub φ w k≤fibreField E φ w i (last k)+fibreField E φ w i (core k) at d
    change _≤hub φ w k at f
    have weak : height E w φ k j≤height E w φ k i := by
      simp only [height,u,v,lf,if_true,if_false]
      linarith only [d,f]
    exact weak.lt_or_eq.imp_right fun eq=>⟨eq,by rw [a.1 u,b.2.1 v];decide⟩
  · rw [a.2.1 u,b.2.2 v]
    refine ⟨by decide,?_⟩
    have d:=h.side_low k true u
    have f:=anti (δ:=φ) h.sy h.tf h.law e (first k)
    change hub φ w k≤fibreField E φ w i (first k)+fibreField E φ w i (core k) at d
    change _≤wing φ w k at f
    have weak : height E w φ k j≤height E w φ k i := by
      simp only [height,u,v,lf,cf,cl,if_true,if_false]
      linarith only [d,f]
    exact weak.lt_or_eq.imp_right fun eq=>⟨eq,by rw [a.2.1 u,b.2.2 v];decide⟩
  · rw [a.2.2 u,b.1 v]
    refine ⟨by decide,Or.inl ?_⟩
    have f:=anti (δ:=φ) h.sy h.tf h.law e (side k true)
    rw [h.pair_mass] at f
    change fibreField E φ w i (last k)+fibreField E φ w j (last k)≤_ at f
    simp only [height,u,v,cf,cl,if_true,if_false]
    linarith only [h.head_low k u,fall _ u,f]

theorem core_sparse (k : Fin 3) (fall : ∀ z,φ z=core k→0<gap E φ w k z)
    (bmrs : Crown.OrdinaryAndrasfai) : OrdinaryCore (innerMatrix E φ k) := by
  apply via_order bmrs _ (tint k φ) (height E w φ k) (inner_bounds E φ k)
  intro i j positive
  obtain ⟨e,forward|back⟩:=h.inner_info _ positive
  · exact Or.inl (h.drops k fall e forward)
  · exact Or.inr (h.drops k fall (h.sy e) back)
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.winding
#print axioms SparseHalfSuite.Graphon.Third.Six.separate
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.inner_info
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.drops
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.core_sparse
