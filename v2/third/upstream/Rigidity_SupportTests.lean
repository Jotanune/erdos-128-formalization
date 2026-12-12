import Rigidity_SupportEncoding
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

def viable : Finset ℕ := {0,5,9,13,18,27,36,37,40,41,44,45,54,80,82,130,146,192,194,201,208,210,228}
def Realizes (S : Finset (Fin 20)) : Prop :=
  ∃ w : V (Fin 20),capacities w ∧ (∀ i,i∈S ↔ 0<w i) ∧ ∀ i∈S,1/3≤row (massMatrix graph) w i

theorem primal_iff {m : ℕ} {z : Fin 20→ℕ} (h : StrictFeasible graph (active m) z) (v : m∈viable) :
    Realizes (active m) ↔ m∈viable := ⟨fun _=>v,fun _=>positive_primal_realizes graph _ z h⟩

theorem dual_iff {m : ℕ} {z : Fin 20→ℕ} (h : StrictDeficit graph (active m) z) (v : m∉viable) :
    Realizes (active m) ↔ m∈viable := by
  constructor
  · rintro ⟨w,law,support,low⟩
    exact (strict_deficit_excludes graph graph_symmetry _ z h w law support low).elim
  · exact fun a=>(v a).elim

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.primal_iff
#print axioms SparseHalfSuite.ChvatalModel.Supports.dual_iff
