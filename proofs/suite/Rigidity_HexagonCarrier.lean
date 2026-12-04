import Rigidity_HexagonEdgeBudget
import Rigidity_HalfRegularCut
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def coreSet : Finset (Fin 9):={6,7,8}
def carrier (φ : I→Fin 9) :=univ.filter (fun i=>φ i∈coreSet)
theorem core_list : ∀ k,coreSet={core k,core (k+1),core (k+2)} ∧
  core k∉({core (k+1),core (k+2)}:Finset (Fin 9)) := by decide +kernel
theorem listed_core : ∀ j,j∈coreSet ↔ ∃ k,core k=j := by decide +kernel

omit [DecidableEq I] in
theorem carrier_mass (φ : I→Fin 9) (w : V I) : value w (carrier φ)=totalCore (push φ w) := by
  rw [show carrier φ=univ.filter (fun x=>φ x∈coreSet) from rfl,←integral_classes]
  simp (disch := decide) only [coreSet,value,sum_insert,sum_singleton,totalCore];ring

omit [DecidableEq I] in
theorem carrier_field {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I) (k : Fin 3) (z : Fibre φ (core k)) :
    (∑ i∈(carrier φ).filter (E z.val),w i)=coreDegree E φ w k z.val := by
  let f (i : I):=if E z.val i then w i else 0
  have move : (∑ i∈(carrier φ).filter (E z.val),w i)=value (push φ f) coreSet := by
    rw [integral_classes];simp only [value,carrier,sum_filter,f]
  have field (j : Fin 9) : push φ f j=fibreField E φ w z.val j := (fibre_total φ f j).symm
  have off : fibreField E φ w z.val (core k)=0 := by
    apply fibre_miss;intro y here edge;have dis:=m.edge _ _ edge;rw [z.property,here] at dis;exact distinct_patterns _ dis
  rw [move,(core_list k).1];unfold value
  rw [sum_insert (core_list k).2,sum_insert (by simpa using (core_parts k).1 : core (k+1)∉({core (k+2)}:Finset (Fin 9))),
    sum_singleton,field,field,field,off,zero_add];rfl

omit [DecidableEq I] [DecidableRel E] in
theorem core_cannot_be_bipartite {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (z : ∀ k,Fibre φ (core k))
    (pairs : ∀ k,∃ (i : Fibre φ (core (k+1))) (j : Fibre φ (core (k+2))),E i.val j.val)
    (P : I→Prop) (sides : ∀ x∈carrier φ,∀ y∈carrier φ,E x y ↔ ¬(P x ↔ P y)) : False := by
  have hit {j : Fin 3} (v : Fibre φ (core j)) : v.val∈carrier φ := by
    apply mem_filter.mpr;rw [v.property];exact ⟨mem_univ _,(listed_core _).mpr ⟨j,rfl⟩⟩
  have monochrome {k : Fin 3} (x : Fibre φ (core k)) : P x.val ↔ P (z k).val := by
    by_contra clash
    have d:=m.edge _ _ ((sides _ (hit x) _ (hit (z k))).mpr clash)
    rw [x.property,(z k).property] at d;exact distinct_patterns _ d
  have diff (k : Fin 3) : ¬(P (z (k+1)).val ↔ P (z (k+2)).val) := by
    intro same;obtain ⟨x,y,e⟩:=pairs k
    exact (sides _ (hit x) _ (hit y)).mp e ((monochrome x).trans (same.trans (monochrome y).symm))
  have p : ¬(P (z 1).val ↔ P (z 2).val):=diff 0
  have q : ¬(P (z 2).val ↔ P (z 0).val):=diff 1
  have r : ¬(P (z 0).val ↔ P (z 1).val):=diff 2
  by_cases a : P (z 0).val <;> by_cases b : P (z 1).val <;> by_cases c : P (z 2).val <;> simp_all
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.core_list
#print axioms SparseHalfSuite.Graphon.Hexagon.listed_core
#print axioms SparseHalfSuite.Graphon.Hexagon.carrier_mass
#print axioms SparseHalfSuite.Graphon.Hexagon.carrier_field
#print axioms SparseHalfSuite.Graphon.Hexagon.core_cannot_be_bipartite

