import Main_ColoredCoverLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.MaskCode
open Minimum Cuts PentagonGluing DegreeReduction
noncomputable section

def chooseType (a:MarkedSix):Fin 5927:=by
  classical
  exact if ok:allowedIndependent a then Classical.choose (archived_cover a ok) else 0

theorem choose_spec (a:MarkedSix) (ok:allowedIndependent a):
    ∃ p:Equiv.Perm (Fin 6),a=markedPull (archive.marked (chooseType a)) p:=by
  classical
  simp only [chooseType,ok,dif_pos]
  exact Classical.choose_spec (archived_cover a ok)

variable {I:Type} [Fintype I] [DecidableEq I]
def drawType (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:V I) (v:Fin 6→I):Fin 5927:=
  chooseType (markObservation E S (majorityMark (matrixOf E) w S) v)

theorem chosen_models (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E) (ir:Irreflexive E)
    (tf:PathStructure.TriangleFree E) (S:Finset I) (w:V I) (hw:capacities w) (v:Fin 6→I):
    ∃ p:Equiv.Perm (Fin 6), markObservation E S (majorityMark (matrixOf E) w S) v=
      markedPull (archive.marked (drawType E S w v)) p ∧
      observation E S v=renameSix (archive.plain (archive.owner (drawType E S w v))) p:=by
  obtain ⟨p,h⟩:=choose_spec _ (admissible_marked_draw E sy ir tf S w hw v)
  exact ⟨p,h,congrArg Prod.fst h⟩

theorem chosen_prices (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E) (ir:Irreflexive E)
    (tf:PathStructure.TriangleFree E) (S:Finset I) (w:V I) (hw:capacities w):
    let key:=drawType E S w
    let π:=typeMass (sample w 6) (archive.owner ∘ key)
    let ν:=typeMass (sample w 6) key
    capacities π ∧ capacities ν ∧
    (∀ h:Fin 1031→ℝ,average π h=average ν (h ∘ archive.owner)) ∧
    (∀ f:ColourSix→ℝ,average π (fun k=>featureMean f (archive.plain k))=average (sample w 6) (fun u=>f (observation E S u))) ∧
    ∀ f:MarkedSix→ℝ,average ν (fun k=>markedMean f (archive.marked k))=
      average (sample w 6) (fun u=>f (markObservation E S (majorityMark (matrixOf E) w S) u)):=by
  intro key π ν
  have models:=chosen_models E sy ir tf S w hw
  refine ⟨type_law _ (sample_law w hw 6) _,type_law _ (sample_law w hw 6) _,?_,?_,?_⟩
  · intro h;rw [type_integral,type_integral];rfl
  · exact feature_transfer E S w _ _ (fun u=>by obtain ⟨p,_,h⟩:=models u;exact ⟨p,h⟩)
  · exact marked_feature_transfer E S _ w _ _ (fun u=>by obtain ⟨p,h,_⟩:=models u;exact ⟨p,h⟩)
end
end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.choose_spec
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.chosen_models
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.chosen_prices
