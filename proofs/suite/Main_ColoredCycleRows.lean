import Main_ColoredFeatureOrbit
import Main_ColoredPentagon
import Main_BipartiteMask
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def cycleOnLarge (a : ColourSix) : Bool :=
  !(a.1 0 || a.1 1 || a.1 2 || a.1 3 || a.1 4) &&
    (a.2 0 1 && a.2 1 2 && a.2 2 3 && a.2 3 4 && a.2 4 0)
def outsideCount (a : ColourSix) : ℝ :=
  bit (a.2 0 5)+bit (a.2 1 5)+bit (a.2 2 5)+bit (a.2 3 5)+bit (a.2 4 5)
def cycleParity (a : ColourSix) : ℝ :=
  if cycleOnLarge a && a.1 5 then 2-outsideCount a else 0
def adjacentOverlap (a : ColourSix) : ℝ :=
  bit ((!a.1 0) && (!a.1 1) && a.1 2 && a.2 0 1 && a.2 0 2 && a.2 1 2)

theorem bits_disjoint (a : ColourSix) (ok : AdmissibleSix a) {u v t : Fin 6}
    (edge : a.2 u v=true) : bit (a.2 u t)*bit (a.2 v t)=0 := by
  by_cases e : a.2 v t=true
  · have miss := ok.2.2 u v t edge e
    rw [ok.2.1 u t,miss];simp [bit]
  · simp [Bool.eq_false_iff.mpr e,bit]

theorem cycle_row_signs (a : ColourSix) (ok : AdmissibleSix a) :
    0≤cycleParity a ∧ adjacentOverlap a=0 := by
  constructor
  · unfold cycleParity
    split
    · next yes =>
      simp only [Bool.and_eq_true,cycleOnLarge] at yes
      have ab : a.2 0 1=true := by tauto
      have bc : a.2 1 2=true := by tauto
      have cd : a.2 2 3=true := by tauto
      have de : a.2 3 4=true := by tauto
      have ea : a.2 4 0=true := by tauto
      have bin (i : Fin 6) : bit (a.2 i 5)=0 ∨ bit (a.2 i 5)=1 := by cases e : a.2 i 5 <;> simp [bit]
      apply sub_nonneg.mpr (pentagon_pointwise (bin 0) (bin 1) (bin 2) (bin 3) (bin 4) _)
      rw [bits_disjoint a ok ab,bits_disjoint a ok bc,bits_disjoint a ok cd,bits_disjoint a ok de,bits_disjoint a ok ea]
      norm_num
    · exact le_rfl
  · unfold adjacentOverlap
    by_cases h : a.2 0 1=true ∧ a.2 1 2=true
    · have zero:=ok.2.2 0 1 2 h.1 h.2
      rw [ok.2.1 0 2,zero];simp [bit]
    · cases e : a.2 0 1 <;> cases f : a.2 1 2 <;> simp_all [bit]

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem physical_cycle_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E)
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s) :
    0≤average (typeMass (sample w 6) key) (fun k=>featureMean cycleParity (rep k)) ∧
    average (typeMass (sample w 6) key) (fun k=>featureMean adjacentOverlap (rep k))=0 := by
  rw [feature_transfer E S w key rep model,feature_transfer E S w key rep model]
  have point (u : Fin 6→I):=cycle_row_signs _ (admissible_observation E S sy ir tf u)
  exact ⟨sum_nonneg fun u _=>mul_nonneg ((sample_law w hw 6).1 u) (point u).1,by
    change (∑ u,sample w 6 u*adjacentOverlap (observation E S u))=0
    simp only [fun u=>(point u).2,mul_zero,sum_const_zero]⟩

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.bits_disjoint
#print axioms SparseHalfSuite.ColoredCuts.cycle_row_signs
#print axioms SparseHalfSuite.ColoredCuts.physical_cycle_rows
