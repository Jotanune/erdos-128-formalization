import Main_RegionalGuards
import Main_CompletionEnvelope
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

theorem exclude_without_degree_cap (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (positive : ∀ i,0<w i) (region : strictWedge E w)
    (published : DiscreteCompletion)
    (guard :
      (∃ X,orientedMinimum E w X ∧ connectedTest E w X (27/1000)) ∨
      ((∀ X,orientedMinimum E w X → ¬connectedTest E w X (27/1000)) ∧
        ∃ X,orientedMinimum E w X ∧ twoTest E w X)) :
    beta (matrixOf E) w≤152779/6250000 ∧ beta (matrixOf E) w<489/20000 := by
  suffices bound : beta (matrixOf E) w≤152779/6250000 from ⟨bound,bound.trans_lt (by norm_num)⟩
  by_cases capped : ∀ i,row (matrixOf E) w i≤919/2500
  · have cases := regional_bounds sy ir tf hw positive region capped
    rcases guard with one|two
    · exact (cases.1 one).trans (by norm_num)
    · exact (cases.2.2 two).trans (by norm_num)
  · push_neg at capped
    obtain ⟨v,hv⟩ := capped
    exact Completion.high_degree sy ir tf hw published hv.le

theorem sufficient_budgets {x z h δ : ℝ} (low : 3/8≤x) (high : x≤4339/10000)
    (z0 : 0≤z) (h0 : 0≤h) (δx : δ≤x/17) (mass : z≤1-x) :
    let F := (1-x-z)*(x+5*δ)/16+(919/2500)*(z+h+δ)/4
    (δ≤11/500 ∧ z+h≤17/500 → F≤39024419/1600000000) ∧
    (z+5*h/3≤19/500 → F≤331451097/13600000000) := by
  let b : ℝ := 4339/10000
  have bigger : 0≤b-x := sub_nonneg.mpr high
  have positive : 0≤1-x-z := by linarith
  constructor
  · rintro ⟨small,sum⟩
    have m := mul_le_mul_of_nonneg_left (show x+5*δ≤x+11/100 by linarith) positive
    have remove := mul_nonneg z0 (show 0≤x+11/100 by linarith)
    have turn := mul_nonneg bigger (show 0≤89/100-b-x by dsimp [b];linarith)
    dsimp [b] at *
    nlinarith only [m,remove,turn,sum,small]
  · intro sum
    have m := mul_le_mul_of_nonneg_left (show x+5*δ≤22*x/17 by linarith) positive
    have rise := mul_nonneg bigger (show 0≤1-b-x-z by dsimp [b];linarith)
    have slack := mul_le_mul_of_nonneg_left sum (show 0≤919/10000-11*b/136 by norm_num [b])
    dsimp [b] at *
    nlinarith only [rise,m,slack,bigger,δx,h0]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.exclude_without_degree_cap
#print axioms SparseHalfSuite.TraceCut.sufficient_budgets

