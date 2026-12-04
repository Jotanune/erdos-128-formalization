import Main_ColoredFeatureOrbit
import Main_HighPrice
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
abbrev MarkedSix:=ColourSix × (Fin 6→Bool)
def markedPull (a : MarkedSix) (v : Fin 6→Fin 6) : MarkedSix:=(pullLabels a.1 v,a.2 ∘ v)
def markedMean (F : MarkedSix→ℝ) (a : MarkedSix):=symmetrize (fun v=>F (markedPull a v)) id
def markObservation {I : Type} [DecidableEq I] (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (v : Fin 6→I) : MarkedSix:=
  (observation E S v,fun i=>decide (v i∈U))

theorem marked_rename (F : MarkedSix→ℝ) (a : MarkedSix) (s : Equiv.Perm (Fin 6)) :
    markedMean F (markedPull a s)=markedMean F a :=
  symmetrize_invariant (fun v=>F (markedPull a v)) s id

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem marked_feature_transfer (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (w : V I)
    (key : (Fin 6→I)→K) (rep : K→MarkedSix)
    (model : ∀ u,∃ s : Equiv.Perm (Fin 6),markObservation E S U u=markedPull (rep (key u)) s)
    (F : MarkedSix→ℝ) :
    average (typeMass (sample w 6) key) (fun k=>markedMean F (rep k))=
    average (sample w 6) (fun u=>F (markObservation E S U u)) := by
  rw [type_integral,←expectation_symmetrize w (fun u=>F (markObservation E S U u))]
  change (∑ u,sample w 6 u * _)=∑ u,sample w 6 u * _
  apply sum_congr rfl;intro u _
  obtain ⟨s,h⟩:=model u
  have observed : markedMean F (markObservation E S U u)=symmetrize (fun v=>F (markObservation E S U v)) u := rfl
  rw [←observed,h,marked_rename]

def majorityMark (A : M I) (w : V I) (S : Finset I):=Sᶜ.filter (fun i=>value w S/2<row A (shore w S) i)

theorem majority_independent (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S : Finset I) :
    ∀ i∈majorityMark A w S,∀ j∈majorityMark A w S,A i j=0 := by
  intro i hi j hj
  apply (tf.entries i j).resolve_right
  intro adj
  have bill := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_right (neighbors_disjoint A tf adj k) (shore_nonneg hw S k))
  simp only [add_mul,sum_add_distrib,one_mul] at bill
  change row A (shore w S) i+row A (shore w S) j≤∑ k,shore w S k at bill
  have inside i (mem : i∈majorityMark A w S):value w S/2<row A (shore w S) i:=(mem_filter.mp mem).2
  have mass : (∑ k,shore w S k)=value w S:=by simp [value,shore]
  rw [mass] at bill;linarith only [inside i hi,inside j hj,bill]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.marked_rename
#print axioms SparseHalfSuite.ColoredCuts.marked_feature_transfer
#print axioms SparseHalfSuite.ColoredCuts.majority_independent
