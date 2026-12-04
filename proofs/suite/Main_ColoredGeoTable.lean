import Main_ColoredGeoOrbit
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def AdmissibleSix (a : ColourSix) : Prop:= (∀ i,a.2 i i=false) ∧ (∀ i j,a.2 i j=a.2 j i) ∧
  ∀ i j k,a.2 i j=true → a.2 j k=true → a.2 k i=false

/-- Finite hypotheses about adjacency masks, colour bits and integer entries only. -/
structure GeometricTable (K : Type) where
  representative : K→ColourSix
  count : PairKind→PairKind→ℕ→K→ℕ
  covers : ∀ a,AdmissibleSix a → ∃ k s,a=renameSix (representative k) s
  exact_entry : ∀ k l c t, count k l c t=orbitNumerator k l c (representative t)

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (E : I→I→Prop) [DecidableRel E] (S : Finset I)
omit [Fintype I] in
theorem admissible_observation (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (u : Fin 6→I) :
    AdmissibleSix (observation E S u) := by
  refine ⟨fun i=>decide_eq_false (ir _),fun i j=>?_,fun i j k a b=>?_⟩
  · exact Bool.eq_iff_iff.mpr ⟨fun e=>decide_eq_true (sy (of_decide_eq_true e)),fun e=>decide_eq_true (sy (of_decide_eq_true e))⟩
  · exact decide_eq_false (tf _ _ _ (of_decide_eq_true a) (of_decide_eq_true b))

theorem physical_geometric_table (tbl : GeometricTable K) (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E)
    (w : V I) (hw : capacities w) :
    ∃ assign : (Fin 6→I)→K,
      (∀ u,∃ s,observation E S u=renameSix (tbl.representative (assign u)) s) ∧
      ∀ k l c,average (typeMass (sample w 6) assign) (fun key=>(tbl.count k l c key:ℝ)/2880)=
        geoValue (matrixOf E) w S k*geoValue (matrixOf E) w S l*average (productLaw w w) (pairClass E S c) := by
  classical
  have reps (u : Fin 6→I):=tbl.covers (observation E S u) (admissible_observation E S sy ir tf u)
  choose assign rename choice using reps
  refine ⟨assign,fun u=>⟨rename u,choice u⟩,?_⟩
  intro k l c
  rw [type_integral]
  have equality (u : Fin 6→I) : tbl.count k l c (assign u)=orbitNumerator k l c (observation E S u):=by
    rw [tbl.exact_entry,choice,orbit_invariant]
  simp_rw [equality]
  have sym : symm (matrixOf E):=by
    intro i j;by_cases eq : E i j
    · simp [matrixOf,eq,sy eq]
    · simp [matrixOf,eq,show ¬E j i from fun h=>eq (sy h)]
  exact geometric_orbit_average E S w hw sym k l c
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.admissible_observation
#print axioms SparseHalfSuite.ColoredCuts.physical_geometric_table
