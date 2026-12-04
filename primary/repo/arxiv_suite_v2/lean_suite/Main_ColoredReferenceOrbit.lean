import Main_ColoredResidualPull
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section

def referenceFeature (two edge center other : Bool) (T : ℝ) (a : ColourSix) : ℝ :=
  referenceDraw (fun i j=>a.2 i j=true) (univ.filter fun i=>a.1 i=true) two edge center other T id

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem observed_reference_feature (E : I→I→Prop) [DecidableRel E] (S : Finset I) (z : Fin 6→I)
    (two edge center other : Bool) (T : ℝ) :
    referenceFeature two edge center other T (observation E S z)=referenceDraw E S two edge center other T z := by
  let eo (i j : Fin 6):= (observation E S z).2 i j=true
  let so:=univ.filter fun i=>(observation E S z).1 i=true
  let v:=refPermutation two
  let p:=(v 0,v 1)
  have ss (i : Fin 6) : i∈so ↔ z i∈S:=by simp [so,observation]
  have ee (i j : Fin 6) : eo i j ↔ E (z i) (z j):=by simp [eo,observation]
  have dec (i j : Fin 6) : decide (eo i j)=decide (E (z i) (z j)):=by by_cases h : E (z i) (z j) <;> simp [eo,observation,h]
  have adj (i j : Fin 6) : matrixOf eo i j=matrixOf E (z i) (z j):=by simp only [matrixOf,ee]
  have anchor : referenceAnchor eo so two edge p=referenceAnchor E S two edge (pullPair z p):=by
    simp only [referenceAnchor,pullPair,ss,dec]
  have rest (i : Fin 6) : i∈soᶜ\commonMark eo so two p ↔ z i∈Sᶜ\commonMark E S two (pullPair z p):=by
    simp only [mem_sdiff,mem_compl,commonMark,mem_filter,ss,ee,pullPair]
  change referenceAnchor eo so two edge p *
      residualKernel (matrixOf eo) so (soᶜ\commonMark eo so two p) center other T ((v 2,v 3),(v 4,v 5))=
    referenceAnchor E S two edge (pullPair z p) *
      residualKernel (matrixOf E) S (Sᶜ\commonMark E S two (pullPair z p)) center other T
        (pullPair z (v 2,v 3),pullPair z (v 4,v 5))
  rw [anchor,kernel_pull z _ _ _ _ _ _ ss rest adj]

theorem anchored_orbit_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (tf : R4Sphere.TF (matrixOf E)) {T : ℝ} (tp : 0<T) (bad : T≤beta (matrixOf E) w) (xs : value w S≤1/2)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ z,∃ s,observation E S z=renameSix (rep (key z)) s)
    (two edge center other : Bool) :
    0≤average (typeMass (sample w 6) key) (fun d=>featureMean (referenceFeature two edge center other T) (rep d)) := by
  rw [feature_transfer E S w key rep model]
  simp_rw [observed_reference_feature]
  exact reference_draw_nonnegative E S w hw tf tp bad xs bi tri two edge center other
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.observed_reference_feature
#print axioms SparseHalfSuite.ColoredCuts.anchored_orbit_rows
