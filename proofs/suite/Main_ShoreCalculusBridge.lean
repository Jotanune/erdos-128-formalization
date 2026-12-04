import Main_ShoreCalculusDefinitions
import Main_ForestGlobalReader
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows Forest
noncomputable section
variable {I : Type} [Fintype I]

theorem graph_energy_eq (G : SimpleGraph I) [DecidableRel G.Adj] (f : V I) :
    ShoreCalculus.energy G f=energy (matrixOf G.Adj) f := by
  classical
  unfold ShoreCalculus.energy energy R4Rounding.cost form row
  congr 1;apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _
  by_cases h : G.Adj i j <;> simp [matrixOf,h]

theorem cheap_half_iff (G : SimpleGraph I) [DecidableRel G.Adj] {w : V I} (hw : capacities w) {T : ℝ} :
    ShoreCalculus.HasCheapHalf G w T ↔ beta (matrixOf G.Adj) w<T := by
  constructor
  · rintro ⟨f,half,bound⟩
    rw [graph_energy_eq] at bound
    exact (beta_le (A:=matrixOf G.Adj) hw (show f∈halves w from half)).trans_lt bound
  · intro bound
    obtain ⟨f,hf,eq,_⟩:=optimum (matrixOf G.Adj) hw
    refine ⟨f,hf,?_⟩;rw [graph_energy_eq,eq];exact bound

theorem finite_graph_from_joint_cover (G : SimpleGraph I) [DecidableRel G.Adj]
    (tf : ShoreCalculus.TriangleFree G) {w : V I} (hw : ShoreCalculus.Normalized w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℝ} (floor : 4899/200000≤T) {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>JointBox T box) (forestRoot b) (trees b)) :
    ShoreCalculus.HasCheapHalf G w T := by
  classical
  apply (cheap_half_iff G (show capacities w from hw)).mpr
  exact joint_forest_closed_simplex (E:=G.Adj) (fun {_ _} h=>G.symm h) (fun i=>G.loopless i)
    tf hw bcl low high floor trees checked
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.graph_energy_eq
#print axioms SparseHalfSuite.Cuts.cheap_half_iff
#print axioms SparseHalfSuite.Cuts.finite_graph_from_joint_cover
