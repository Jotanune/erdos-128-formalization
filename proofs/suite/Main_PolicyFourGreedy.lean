import Main_PolicyGreedyWalk
import GreedyM1
import GreedyM2
import GreedyM3
import GreedyM4
open SpectralReplay R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem first_greedy_cost : PhysicalPolicyCost GreedyM1.graph 1 GreedyM1.proposals 5749 287282 :=
  accepted_policy_cost _ _ _ _ _ GreedyM1.trajectory

theorem second_greedy_cost : PhysicalPolicyCost GreedyM2.graph 2 GreedyM2.proposals 102573094978031 5000000000000000 :=
  accepted_policy_cost _ _ _ _ _ GreedyM2.trajectory

theorem third_greedy_cost : PhysicalPolicyCost GreedyM3.graph 3 GreedyM3.proposals 5749 287282 :=
  accepted_policy_cost _ _ _ _ _ GreedyM3.trajectory

theorem fourth_greedy_cost : PhysicalPolicyCost GreedyM4.graph 4 GreedyM4.proposals 5749 287282 :=
  accepted_policy_cost _ _ _ _ _ GreedyM4.trajectory
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.first_greedy_cost
#print axioms SparseHalfSuite.ReplayBounds.second_greedy_cost
#print axioms SparseHalfSuite.ReplayBounds.third_greedy_cost
#print axioms SparseHalfSuite.ReplayBounds.fourth_greedy_cost
