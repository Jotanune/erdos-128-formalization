import Main_ColoredProjectionPrices
import Main_ColoredMarkedLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

/-- A marked representative carries the unmarked representative of its owner.
Choosing representatives once makes all linear and quadratic observables use
the same random cut, also when the six vertices are drawn with repetition. -/
theorem simultaneous_tables {I K M : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (w : V I) (hw : capacities w)
    (plain : K→ColourSix) (marked : M→MarkedSix) (owner : M→K)
    (forget : ∀ m,(marked m).1=plain (owner m))
    (cover : ∀ u,∃ m,∃ perm : Equiv.Perm (Fin 6),markObservation E S U u=markedPull (marked m) perm) :
    ∃ assign : (Fin 6→I)→M,
      let key:=owner ∘ assign
      let π:=typeMass (sample w 6) key
      let ν:=typeMass (sample w 6) assign
      capacities π ∧ capacities ν ∧
      (∀ h : K→ℝ,average π h=average ν (h ∘ owner)) ∧
      (∀ h : ColourSix→ℝ,average π (fun k=>featureMean h (plain k))=average (sample w 6) (fun u=>h (observation E S u))) ∧
      (∀ h : MarkedSix→ℝ,average ν (fun m=>markedMean h (marked m))=average (sample w 6) (fun u=>h (markObservation E S U u))) ∧
      ∀ (f : PlainType 5→ℝ) (g : PlainType 4→ℝ),
        average π (fun k=>featureMean (fun a=>f (trimType a)) (plain k))=average (sample w 5) (fun u=>f (observation E S u)) ∧
        average π (fun k=>featureMean (fun a=>g (trimType (trimType a))) (plain k))=average (sample w 4) (fun u=>g (observation E S u)) := by
  classical
  choose assign perm iso using cover
  let key:=owner ∘ assign
  have model (u : Fin 6→I) : ∃ s,observation E S u=renameSix (plain (key u)) s:=by
    use perm u
    have e:=congrArg Prod.fst (iso u)
    change observation E S u=pullLabels (marked (assign u)).1 (perm u) at e
    simpa only [forget] using e
  refine ⟨assign,type_law _ (sample_law w hw 6) key,type_law _ (sample_law w hw 6) assign,?_,?_,?_,?_⟩
  · intro h;rw [type_integral,type_integral];rfl
  · exact feature_transfer E S w key plain model
  · exact marked_feature_transfer E S U w assign marked (fun u=>⟨perm u,iso u⟩)
  · exact smaller_type_payments E S w hw key plain model
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.simultaneous_tables
