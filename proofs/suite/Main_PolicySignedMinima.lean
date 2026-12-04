import Main_PolicyWitnessGraphs
import Main_PolicyWitnessOnce00
import Main_PolicyWitnessOnce01
import Main_PolicyWitnessOnce10
import Main_PolicyWitnessOnce11
import Main_PolicyWitnessTwice00
import Main_PolicyWitnessTwice01
import Main_PolicyWitnessTwice02
import Main_PolicyWitnessTwice03
import Main_PolicyWitnessTwice10
import Main_PolicyWitnessTwice11
import Main_PolicyWitnessTwice12
import Main_PolicyWitnessTwice13
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def SignedCost (d : R2Replay.Data) (corrected : Bool) (signs : List Bool) (c : ℝ) : Prop :=
  ∃ (ps : List Proposal) (starts : List SpectralStart), starts.map SpectralStart.plus=signs ∧ HybridCost d starts corrected ps c

theorem single_corrected_minimum :
    MaximalWitness R4Hub.hub.graph ∧ (1/50:ℝ)<8983691891/436590375000 ∧
    (∀ s : Bool, ∃ c : ℝ, SignedCost R4Hub.hub true [s] c ∧ 8983691891/436590375000≤c) ∧
    (∃ s : Bool, SignedCost R4Hub.hub true [s] (8983691891/436590375000)) := by
  refine ⟨one_opening_graph,by norm_num,?_,?_⟩
  · intro s
    cases s
    · exact ⟨8983691891/436590375000,⟨R4Hub.ps00,Once00.openings,rfl,Once00.physical_cost.1⟩,by norm_num⟩
    · exact ⟨8983691891/436590375000,⟨R4Hub.ps01,Once01.openings,rfl,Once01.physical_cost.1⟩,by norm_num⟩
  · exact ⟨false,R4Hub.ps00,Once00.openings,rfl,Once00.physical_cost.1⟩

theorem single_raw_minimum :
    MaximalWitness R4Hub.hub.graph ∧ (1/50:ℝ)<1799061348869/87318075000000 ∧
    (∀ s : Bool, ∃ c : ℝ, SignedCost R4Hub.hub false [s] c ∧ 1799061348869/87318075000000≤c) ∧
    (∃ s : Bool, SignedCost R4Hub.hub false [s] (1799061348869/87318075000000)) := by
  refine ⟨one_opening_graph,by norm_num,?_,?_⟩
  · intro s
    cases s
    · exact ⟨1801934450309/87318075000000,⟨R4Hub.ps10,Once10.openings,rfl,Once10.physical_cost.1⟩,by norm_num⟩
    · exact ⟨1799061348869/87318075000000,⟨R4Hub.ps11,Once11.openings,rfl,Once11.physical_cost.1⟩,by norm_num⟩
  · exact ⟨true,R4Hub.ps11,Once11.openings,rfl,Once11.physical_cost.1⟩

theorem double_corrected_minimum :
    MaximalWitness R4Iter.g.graph ∧ (1/50:ℝ)<34467748631/1660489960000 ∧
    (∀ s t : Bool, ∃ c : ℝ, SignedCost R4Iter.g true [s,t] c ∧ 34467748631/1660489960000≤c) ∧
    (∃ s t : Bool, SignedCost R4Iter.g true [s,t] (34467748631/1660489960000)) := by
  refine ⟨two_opening_graph,by norm_num,?_,?_⟩
  · intro s t
    cases s <;> cases t
    · exact ⟨34467748631/1660489960000,⟨R4Iter.ps00,Twice00.openings,rfl,Twice00.physical_cost.1⟩,by norm_num⟩
    · exact ⟨6905708119/332097992000,⟨R4Iter.ps01,Twice01.openings,rfl,Twice01.physical_cost.1⟩,by norm_num⟩
    · exact ⟨6905708119/332097992000,⟨R4Iter.ps02,Twice02.openings,rfl,Twice02.physical_cost.1⟩,by norm_num⟩
    · exact ⟨34467748631/1660489960000,⟨R4Iter.ps03,Twice03.openings,rfl,Twice03.physical_cost.1⟩,by norm_num⟩
  · exact ⟨false,false,R4Iter.ps00,Twice00.openings,rfl,Twice00.physical_cost.1⟩

theorem double_raw_minimum :
    MaximalWitness R4Iter.g.graph ∧ (1/50:ℝ)<34232677671/1660489960000 ∧
    (∀ s t : Bool, ∃ c : ℝ, SignedCost R4Iter.g false [s,t] c ∧ 34232677671/1660489960000≤c) ∧
    (∃ s t : Bool, SignedCost R4Iter.g false [s,t] (34232677671/1660489960000)) := by
  refine ⟨two_opening_graph,by norm_num,?_,?_⟩
  · intro s t
    cases s <;> cases t
    · exact ⟨34577518007/1660489960000,⟨R4Iter.ps10,Twice10.openings,rfl,Twice10.physical_cost.1⟩,by norm_num⟩
    · exact ⟨2019066537/97675880000,⟨R4Iter.ps11,Twice11.openings,rfl,Twice11.physical_cost.1⟩,by norm_num⟩
    · exact ⟨1725321771/83024498000,⟨R4Iter.ps12,Twice12.openings,rfl,Twice12.physical_cost.1⟩,by norm_num⟩
    · exact ⟨34232677671/1660489960000,⟨R4Iter.ps13,Twice13.openings,rfl,Twice13.physical_cost.1⟩,by norm_num⟩
  · exact ⟨true,true,R4Iter.ps13,Twice13.openings,rfl,Twice13.physical_cost.1⟩

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.single_corrected_minimum
#print axioms SparseHalfSuite.ReplayBounds.single_raw_minimum
#print axioms SparseHalfSuite.ReplayBounds.double_corrected_minimum
#print axioms SparseHalfSuite.ReplayBounds.double_raw_minimum
