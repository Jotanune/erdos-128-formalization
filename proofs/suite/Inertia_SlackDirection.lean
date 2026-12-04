import Inertia_LimitThreshold
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem empty_branch_motion {A : M I} {w v : V I} (l : BranchLabel I) (empty : l.2.2=false)
    (visits : ArbitrarilySmall (BranchVisit A w v l)) :
    fillBranch w l.1 l.2.1 l.2.1=0 ∧ (∑ i,shore v l.1 i)=0 := by
  let f:=fillBranch w l.1 l.2.1 l.2.1
  let d:=branchDirection v l.1 l.2.1 l.2.1
  have vanish t (h : BranchVisit A w v l t):f+t*d=0 := by
    have zero := le_of_not_gt (of_decide_eq_false (h.occupied.trans empty))
    have value:=le_antisymm zero (h.half.1 _).1
    rwa [show fillBranch (perturbed w v t) l.1 l.2.1=_ from affine_branch w v l.1 l.2.1 t] at value
  have low := small_linear_limit (a:=-f) (b:=-d) (small_mono visits (by intro t h;nlinarith only [vanish t h]))
  have high := small_linear_limit (a:=f) (b:=d) (small_mono visits (fun t h=>(vanish t h).le))
  have fe : f=0:=by linarith only [high,low]
  obtain ⟨t,tp,_,h⟩:=visits 1 one_pos
  have atStep:=vanish t h;rw [fe,zero_add] at atStep
  have still: d=0 := (mul_eq_zero.mp atStep).resolve_left tp.ne'
  exact ⟨fe,by simpa [d,branchDirection,shore,atom,h.free] using still⟩

theorem extreme_slack_direction [Nonempty I] {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (v : V I) (tangent : ∑ i,v i=0) :
    ∃ f∈halves w,energy A f=beta A w ∧ (partialSites w f).card≤1 ∧
      ∃ θ,LegalThreshold A w f θ ∧ 0≤∑ i,v i*slackField A f θ i := by
  obtain ⟨l,visits⟩:=recurrent_branch sy diag nn hw positive maximum v tangent
  let f:=fillBranch w l.1 l.2.1
  obtain ⟨half,opt,slope⟩:=branch_limit_optimal sy hw l visits
  change f∈halves w at half
  change energy A f=beta A w at opt
  obtain ⟨_,_,_,one⟩:=visits 1 one_pos
  have full i (h : i∈l.1) : f i=w i := by
    have ne : i≠l.2.1:=fun e=>one.free (e ▸ h)
    simp [f,fillBranch,shore,h,atom,ne]
  have zero i (h : i∉l.1) (ne : i≠l.2.1) : f i=0 := by simp [f,fillBranch,shore,h,atom,ne]
  have only : partialSites w f⊆{l.2.1} := by
    intro i hi;have bounds := (mem_filter.mp hi).2
    by_contra outside
    have ne : i≠l.2.1:=by simpa using outside
    by_cases h : i∈l.1
    · exact bounds.2.ne (full i h)
    · exact bounds.1.ne' (zero i h ne)
  refine ⟨f,half,opt,(card_le_card only).trans (by simp),?_⟩
  have choice : ∃ θ,LegalThreshold A w f θ ∧
      (θ=row A f l.2.1 ∨ (f l.2.1=0 ∧ (∑ i,shore v l.1 i)=0)) := by
    cases live : l.2.2 with
    | true => exact ⟨_,partial_branch_price sy diag nn l live visits,Or.inl rfl⟩
    | false =>
      obtain ⟨θ,legal⟩:=legal_threshold_exists sy diag nn half (fun g hg=>opt.trans_le (beta_le hw hg))
      exact ⟨θ,legal,Or.inr (empty_branch_motion l live visits)⟩
  obtain ⟨θ,legal,atRoot⟩:=choice
  refine ⟨θ,legal,?_⟩
  have pay i : v i*slackField A f θ i=shore v l.1 i*(θ-row A f i) := by
    by_cases h : i∈l.1
    · have used : 0<f i := by rw [full i h];exact positive i
      rw [slackField,max_eq_right (sub_nonneg.mpr (legal.1 i used))];simp [shore,h]
    · have free (no : f i=0): slackField A f θ i=0 := by
        apply max_eq_left;apply sub_nonpos.mpr (legal.2 i _);rw [no];exact positive i
      have z : slackField A f θ i=0 := by
        by_cases e : i=l.2.1
        · subst i;rcases atRoot with exactPrice|empty
          · simp [slackField,exactPrice]
          · exact free empty.1
        · exact free (zero i h e)
      simp [shore,h,z]
  simp_rw [pay,mul_sub,sum_sub_distrib,←sum_mul]
  change (∑ i,shore v l.1 i*(row A f i-row A f l.2.1))≤0 at slope
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at slope
  rcases atRoot with eq|empty
  · rw [eq];linarith only [slope]
  · simp only [empty.2,zero_mul] at slope ⊢;linarith only [slope]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.empty_branch_motion
#print axioms SparseHalfSuite.Balance.extreme_slack_direction
