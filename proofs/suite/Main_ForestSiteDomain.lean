import Main_ForestRoots
import Main_ForestPriceCap
import Main_DiscreteCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- Every neighbourhood has weight below the rational threshold at which
the independent-set completion envelope falls strictly below the target. -/
theorem forest_degree_cap (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) {T α : ℝ} (t0 : 0<T) (a0 : 1/3≤α) (cut : cutEnvelope α<T)
    (bad : T≤beta (matrixOf E) w) (i : I) : row (matrixOf E) w i<α := by
  let S := traceRow E univ i
  have indep : Independent E S := by
    intro u hu v hv e
    exact tf i u v (mem_filter.mp hu).2 e (sy (mem_filter.mp hv).2)
  have sw : shore w univ=w := by funext j;simp [shore]
  have mass : row (matrixOf E) w i=value w S := by rw [←row_on_set,sw]
  rw [mass];by_contra! lower
  by_cases large : 1/2≤value w S
  · have zero := large_independent hw S indep large;linarith only [bad,zero,t0]
  · have price := independence_envelope sy ir tf hw Completion.discrete_completion_proved S indep rfl
        (a0.trans lower) (le_of_not_ge large)
    linarith only [bad,price,envelope_decreasing a0 lower,cut]

/-- Bounds for both coordinates of a positive-mass site in the forest
reader. In particular the degree cap is halved by the minimum-cut move. -/
theorem forest_site_domain (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (S : Finset I) (minimum : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {x y T α : ℝ} (xp : 0<x) (yp : 0<y) (mx : ∑ i,shore w S i=x)
    (t0 : 0<T) (a0 : 1/3≤α) (cut : cutEnvelope α<T) (bad : T≤beta (matrixOf E) w) :
    let A := matrixOf E
    let ν i := shore w Sᶜ i/y
    let d := row A ν
    let W i := row A (shore w S) i/x
    ∀ i,0<ν i → 0≤W i ∧ W i≤1 ∧ 0≤d i ∧ d i≤(x/y)*W i ∧
       d i+(x/y)*W i<α/y ∧ d i<(α/2)/y := by
  intro A ν d W i pos
  have base := Deletion.matrix_triangle E sy ir tf
  have non i j : 0≤A i j := by rcases base.entries i j with h|h <;> simp [A,h]
  have ub i j : A i j≤1 := by rcases base.entries i j with h|h <;> simp [A,h]
  let X := shore w S
  let Y := shore w Sᶜ
  have dc : d i=row A Y i/y := by
    unfold d row ν;rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro j _;ring
  have wc : (x/y)*W i=row A X i/y := by dsimp [W,X];field_simp;ring
  have flip := minimum_support_price A base w S minimum xp yp i pos
  have split : row A X i+row A Y i=row A w i := by
    change (∑ j,A i j*X j)+(∑ j,A i j*Y j)=∑ j,A i j*w j
    rw [←sum_add_distrib];apply sum_congr rfl;intro j _;rw [←mul_add,congrFun (shore_decomposition w S) j]
  have upper := forest_degree_cap sy ir tf hw t0 a0 cut bad i
  have bound : d i+(x/y)*W i<α/y := by rw [dc,wc,←add_div,add_comm,split];exact div_lt_div_of_pos_right upper yp
  have order : d i≤(x/y)*W i := by rw [wc];exact flip
  refine ⟨div_nonneg (sum_nonneg (fun j _=>mul_nonneg (non i j) (shore_nonneg hw S j))) xp.le,?_,
    sum_nonneg (fun j _=>mul_nonneg (non i j) (div_nonneg (shore_nonneg hw _ j) yp.le)),order,bound,?_⟩
  · apply (div_le_one xp).mpr
    exact (sum_le_sum (s:=univ) (fun j _=>mul_le_of_le_one_left (shore_nonneg hw S j) (ub i j))).trans_eq mx
  · rw [show (α/2)/y=(α/y)/2 by ring];linarith only [order,bound]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.forest_degree_cap
#print axioms SparseHalfSuite.Cuts.forest_site_domain
