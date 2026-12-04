import Main_PolicyPhysicalWalk
import GreedyM1
import GreedyM2
import GreedyM3
import GreedyM4
open SpectralReplay R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def RealWalkCost (g : Graph) (m : ℕ) (ps : List Proposal) (num den : ℕ) : Prop :=
  ∃ (s : State) (x : ℕ→ℝ),walk g m ps (initial g)=some s ∧ FaceState g s x ∧
    SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)=(num:ℝ)/den ∧ 1/50<(num:ℝ)/den

theorem first_actual_cost : RealWalkCost GreedyM1.graph 1 GreedyM1.proposals 5749 287282 :=
  checked_physical_cost _ _ _ _ _ GreedyM1.trajectory

theorem second_actual_cost : RealWalkCost GreedyM2.graph 2 GreedyM2.proposals 102573094978031 5000000000000000 :=
  checked_physical_cost _ _ _ _ _ GreedyM2.trajectory

theorem third_actual_cost : RealWalkCost GreedyM3.graph 3 GreedyM3.proposals 5749 287282 :=
  checked_physical_cost _ _ _ _ _ GreedyM3.trajectory

theorem fourth_actual_cost : RealWalkCost GreedyM4.graph 4 GreedyM4.proposals 5749 287282 :=
  checked_physical_cost _ _ _ _ _ GreedyM4.trajectory
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.first_actual_cost
#print axioms SparseHalfSuite.ReplayBounds.second_actual_cost
#print axioms SparseHalfSuite.ReplayBounds.third_actual_cost
#print axioms SparseHalfSuite.ReplayBounds.fourth_actual_cost

