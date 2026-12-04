import Inertia_OptimalSlackLaw
import Inertia_SparseMixture
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype C]

theorem thin_common_law (l : C→V I) {p : V C} (hp : capacities p) {k : ℝ} (equal : ∀ i,mixture l p i=k) :
    ∃ (q : V C) (k' : ℝ),capacities q ∧ (activeChoices q).card≤Fintype.card I ∧ ∀ i,mixture l q i=k' := by
  let root : I:=Classical.arbitrary I
  let a (c : C) (i : I):=if i=root then 1 else l c i-l c root
  obtain ⟨q,hq,same,size⟩:=sparse_preserving a root (by simp [a]) hp
  refine ⟨q,mixture l q root,hq,size,?_⟩
  intro i
  by_cases e : i=root
  · rw [e]
  · have coordinate :=congrFun same i
    have reduce (r : V C) : mixture a r i=mixture l r i-mixture l r root:=by simp [mixture,a,e,mul_sub,sum_sub_distrib]
    rw [reduce,reduce,equal i,equal root,sub_self] at coordinate
    exact sub_eq_zero.mp coordinate

theorem sparse_optimal_slack {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) :
    ∃ (p : V {c // PriceCandidate A w c}) (κ : ℝ),capacities p ∧ (activeChoices p).card≤Fintype.card I ∧
      ∀ i,mixture (fun c=>slackField A (labelHalf w c.val) (labelPrice A w c.val)) p i=κ := by
  obtain ⟨p,κ,hp,equal⟩:=optimal_slack_law sy diag nn hw positive maximum
  exact thin_common_law _ hp equal

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.thin_common_law
#print axioms SparseHalfSuite.Balance.sparse_optimal_slack
