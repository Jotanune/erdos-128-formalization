import Inertia_MinimumMixture
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C]
def activeChoices (p : V C):=univ.filter (fun c=>0<p c)

theorem active_relation (a : C→V I) (p : V C) (h : Fintype.card I < (activeChoices p).card) :
    ∃ z : V C,(∀ c,c∉activeChoices p → z c=0) ∧ (∀ i,(∑ c,z c*a c i)=0) ∧ ∃ c,0<z c := by
  classical
  let S:=activeChoices p
  let v (k : S):=a k.val
  have dep : ¬ LinearIndependent ℝ v := by
    intro independent
    have order:=independent.fintype_card_le_finrank
    change Fintype.card S ≤ Module.finrank ℝ (I→ℝ) at order
    rw [Module.finrank_fintype_fun_eq_card] at order
    exact (not_lt_of_ge (show (activeChoices p).card≤Fintype.card I by simpa [S] using order)) h
  obtain ⟨d,sum0,k,non⟩:=Fintype.not_linearIndependent_iff.mp dep
  let sgn : ℝ:=if 0<d k then 1 else -1
  let z (c : C):=if hc : c∈S then sgn*d ⟨c,hc⟩ else 0
  refine ⟨z,fun c h'=>dif_neg h',?_,k.val,?_⟩
  · intro i
    have scalar := congrFun sum0 i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at scalar
    have restrict : (∑ c,z c*a c i)=∑ c∈S,z c*a c i := by
      exact (sum_subset (subset_univ S) (fun c _ hc=>by simp [z,hc])).symm
    rw [restrict,←sum_attach];change (∑ j : S,z j.val*a j.val i)=0
    have term (j : S) : z j.val*a j.val i=sgn*(d j*v j i):=by simp [z,j.property,v,mul_assoc]
    simp_rw [term,←mul_sum]
    change sgn*(∑ j : S,d j*v j i)=0;rw [scalar,mul_zero]
  · simp only [z,dif_pos k.property]
    dsimp only [sgn];split_ifs with hp
    · simpa using hp
    · rw [neg_one_mul];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) non)

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.active_relation
