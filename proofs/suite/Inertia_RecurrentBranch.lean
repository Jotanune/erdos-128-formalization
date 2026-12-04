import Inertia_FeasibleStep
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev BranchLabel (I : Type):=Finset I × I × Bool

structure BranchVisit (A : M I) (w v : V I) (l : BranchLabel I) (t : ℝ) : Prop where
  free : l.2.1∉l.1
  law : capacities (perturbed w v t)
  half : fillBranch (perturbed w v t) l.1 l.2.1 ∈ halves (perturbed w v t)
  optimal : energy A (fillBranch (perturbed w v t) l.1 l.2.1)=beta A (perturbed w v t)
  localBound : beta A (perturbed w v t)≤beta A w
  full : l.1=saturatedSites (perturbed w v t) (fillBranch (perturbed w v t) l.1 l.2.1)
  occupied : decide (0<fillBranch (perturbed w v t) l.1 l.2.1 l.2.1)=l.2.2

theorem recurrent_branch [Nonempty I] {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (v : V I) (tangent : ∑ i,v i=0) :
    ∃ l : BranchLabel I,ArbitrarilySmall (BranchVisit A w v l) := by
  apply finite_small_choice
  apply small_mono (interior_steps hw positive maximum v tangent)
  intro t step
  obtain ⟨f,hf,paid,ext⟩:=extreme_optimum sy diag nn step.1
  obtain ⟨S,r,full,free,eq,_⟩:=extreme_branch_label step.1 hf ext
  refine ⟨(S,r,decide (0<f r)),free,step.1,eq ▸ hf,eq ▸ paid,step.2.2,eq ▸ full,?_⟩
  rw [eq]

theorem branch_limit_optimal {A : M I} (sy : symm A) {w v : V I} (hw : capacities w)
    (l : BranchLabel I) (visits : ArbitrarilySmall (BranchVisit A w v l)) :
    let f:=fillBranch w l.1 l.2.1
    f∈halves w ∧ energy A f=beta A w ∧
      (∑ i,shore v l.1 i*(row A f i-row A f l.2.1))≤0 := by
  intro f
  let d:=branchDirection v l.1 l.2.1
  let L:=∑ i,shore v l.1 i*(row A f i-row A f l.2.1)
  let c:=energy A d
  have affine t i : fillBranch (perturbed w v t) l.1 l.2.1 i=f i+t*d i :=
    congrFun (affine_branch w v l.1 l.2.1 t) i
  have step t : energy A (fillBranch (perturbed w v t) l.1 l.2.1)=energy A f+t*L+t^2*c :=
    branch_energy_polynomial A sy w v l.1 l.2.1 t
  have feasible : f∈halves w := by
    constructor
    · intro i
      have low := small_linear_limit (a:= -f i) (b:= -d i) (small_mono visits (by
        intro t h;have price:=(h.half.1 i).1;rw [affine] at price;linarith))
      have hi := small_linear_limit (a:= f i-w i) (b:=d i-v i) (small_mono visits (by
        intro t h;have price:=(h.half.1 i).2;rw [affine] at price;unfold perturbed at price;nlinarith only [price]))
      exact ⟨by linarith only [low],by linarith only [hi]⟩
    · simp [f,fillBranch,sum_add_distrib,←mul_sum,atom]
  have opt : energy A f≤beta A w := by
    have q:=small_quadratic_limit (a:=energy A f-beta A w) (b:=L) (c:=c) (small_mono visits (by
      intro t h;have pay:=h.optimal.trans_le h.localBound;rw [step] at pay;linarith only [pay]))
    linarith only [q]
  have eq:=le_antisymm opt (beta_le hw feasible)
  refine ⟨feasible,eq,?_⟩
  apply small_slope_limit (c:=c)
  apply small_mono visits;intro t h
  have bill:=h.optimal.trans_le h.localBound
  rw [step,eq] at bill;linarith only [bill]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.recurrent_branch
#print axioms SparseHalfSuite.Balance.branch_limit_optimal
