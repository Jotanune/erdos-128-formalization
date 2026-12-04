import Rigidity_OccurrenceColour
open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

/-- The finite three-colour estimate uses only a presentation by intervals.
Neither compactness of the cut metric nor a numerical certificate is required. -/
theorem finite_regular_colour (g : WindowGraph) (w : V g.Sites) (law : capacities w)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3)
    (high : ∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3)
    (c : g.Sites→Fin 3) (col : ∀ i j,c i=c j → ¬g.rel i j) :
    beta (matrixOf g.rel) w≤1/54 := by
  obtain ⟨P⟩:=finite_presentation g w law
  obtain ⟨adm,_,top,cost⟩:=finite_pattern_step P (fun i=>(reg i).ge) high
  let W:=g.step P.label
  let colour:=c∘P.label
  have stable (k : Fin 3) : stableSet levelMeasure W (block colour k) := by
    refine ⟨((measurable_of_countable c).comp P.meas) (measurableSet_singleton k),Eventually.of_forall ?_⟩
    intro p hl hr
    change c (P.label p.1)=k at hl;change c (P.label p.2)=k at hr
    simp [W,WindowGraph.step,matrixOf,col _ _ (hl.trans hr.symm)]
  have sum:=finite_label_integral levelMeasure colour (fun k=>(stable k).1) (fun _=>1)
  simp [Fin.sum_univ_three] at sum
  change 1=levelMeasure.real (block colour 0)+levelMeasure.real (block colour 1)+levelMeasure.real (block colour 2) at sum
  have alpha : kernelAlpha levelMeasure W=1/3 := le_antisymm top (by
    linarith only [sum,independent_le_alpha levelMeasure (stable 0),independent_le_alpha levelMeasure (stable 1),independent_le_alpha levelMeasure (stable 2)])
  have eq : W=ᵐ[levelMeasure.prod levelMeasure] (fun p=>matrixOf g.rel (P.label p.1) (P.label p.2)) := .rfl
  have deg:=(finite_model_moments levelMeasure P.label (fun i=>P.meas (measurableSet_singleton i)) (matrixOf g.rel) eq).1
  rw [P.masses] at deg
  rw [←cost]
  exact regular_three_colour_half levelMeasure adm.meas adm.range adm.sym adm.triangle colour stable alpha
    (deg.mono fun x hx=>hx.trans (reg _))
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_regular_colour

