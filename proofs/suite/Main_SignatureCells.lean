import Main_SignatureSelectors
open Finset R3Spectral
namespace SparseHalfSuite.Signatures
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def interactions (A : M I) (w : V I) (label : I→J) (s t : J) : ℝ:=
  ∑ i,∑ j,if label i=s ∧ label j=t then A i j*w i*w j else 0

/-- Summing over ordered pairs gives the factor one half for an undirected edge. -/
theorem cell_cost (A : M I) (w : V I) (label : I→J) (p : V J) :
    energy A (fun i=>w i*p (label i))=(∑ s,∑ t,interactions A w label s t*p s*p t)/2 := by
  let pay (ij : I×I):=A ij.1 ij.2*w ij.1*w ij.2
  let key (ij : I×I):=(label ij.1,label ij.2)
  let score (st : J×J):=p st.1*p st.2
  have aggregate (s t : J) : push key pay (s,t)=interactions A w label s t:=by
    simp only [push,Fintype.sum_prod_type,interactions,key,pay,Prod.mk.injEq]
  have equal:=push_test key pay score
  change (∑ st:J×J,push key pay st * score st)=∑ ij:I×I,pay ij*score (key ij) at equal
  simp only [Fintype.sum_prod_type,aggregate,score,key,pay] at equal
  unfold energy R4Rounding.cost form row
  congr 1
  calc
    _ = ∑ i,∑ j,(A i j*w i*w j)*(p (label i)*p (label j)):=by
      simp only [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
    _ = ∑ s,∑ t,interactions A w label s t*(p s*p t):=equal.symm
    _ = _:=by simp only [mul_assoc]

omit [Fintype I] in
theorem positive_bit_independent (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (tf : PathStructure.TriangleFree E) {n : ℕ} (a : Fin n→I) (r : Fin n) (i j : I)
    (left : signature (fun u v=>decide (E u v)) a i r=true)
    (right : signature (fun u v=>decide (E u v)) a j r=true) : ¬E i j:=by
  intro edge
  exact tf (a r) i j (of_decide_eq_true left) edge (sy (of_decide_eq_true right))
end
end SparseHalfSuite.Signatures
#print axioms SparseHalfSuite.Signatures.cell_cost
#print axioms SparseHalfSuite.Signatures.positive_bit_independent
