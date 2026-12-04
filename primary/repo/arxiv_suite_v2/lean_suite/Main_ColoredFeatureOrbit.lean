import Main_ColoredGeoTable
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def pullLabels (a : ColourSix) (v : Fin 6→Fin 6) : ColourSix :=
  (fun i=>a.1 (v i),fun i j=>a.2 (v i) (v j))
def featureMean (F : ColourSix→ℝ) (a : ColourSix) : ℝ :=
  symmetrize (fun v=>F (pullLabels a v)) id

theorem feature_rename (F : ColourSix→ℝ) (a : ColourSix) (s : Equiv.Perm (Fin 6)) :
    featureMean F (renameSix a s)=featureMean F a :=
  symmetrize_invariant (fun v=>F (pullLabels a v)) s id

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem feature_transfer (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I)
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (F : ColourSix→ℝ) :
    average (typeMass (sample w 6) key) (fun k=>featureMean F (rep k))=
    average (sample w 6) (fun u=>F (observation E S u)) := by
  rw [type_integral,←expectation_symmetrize w (fun u=>F (observation E S u))]
  change (∑ u,sample w 6 u * _)=∑ u,sample w 6 u * _
  apply sum_congr rfl
  intro u _
  obtain ⟨s,h⟩:=model u
  have observed : featureMean F (observation E S u)=symmetrize (fun v=>F (observation E S v)) u := rfl
  rw [←observed,h,feature_rename]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.feature_rename
#print axioms SparseHalfSuite.ColoredCuts.feature_transfer
