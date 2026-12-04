import Inertia_UpperPrice
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem saturated_root_motion {A : M I} {w v : V I} (l : BranchLabel I)
    (visits : ArbitrarilySmall (BranchVisit A w v l))
    (sat : fillBranch w l.1 l.2.1 l.2.1=w l.2.1) :
    0≤(∑ i,shore v l.1 i)+v l.2.1 := by
  obtain ⟨t,tp,_,h⟩:=visits 1 one_pos
  have cap:=(h.half.1 l.2.1).2
  rw [show fillBranch (perturbed w v t) l.1 l.2.1=_ from affine_branch w v l.1 l.2.1 t] at cap
  have direction : branchDirection v l.1 l.2.1 l.2.1= -(∑ i,shore v l.1 i):=by simp [branchDirection,shore,atom,h.free]
  change fillBranch w l.1 l.2.1 l.2.1 + t*branchDirection v l.1 l.2.1 l.2.1≤perturbed w v t l.2.1 at cap
  rw [sat,direction] at cap
  change w l.2.1+t* -(∑ i,shore v l.1 i)≤w l.2.1+t*v l.2.1 at cap
  by_contra neg
  have product:=mul_neg_of_pos_of_neg tp (lt_of_not_ge neg)
  nlinarith only [cap,product]

theorem upper_direction [Nonempty I] {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (v : V I) (tangent : ∑ i,v i=0) :
    ∃ f∈halves w,energy A f=beta A w ∧ (partialSites w f).card≤1 ∧
      ∃ j,f j<w j ∧ LegalThreshold A w f (row A f j) ∧
        0≤∑ i,v i*slackField A f (row A f j) i := by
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
  obtain ⟨θ,legal⟩:=legal_threshold_exists sy diag nn half (fun g hg=>opt.trans_le (beta_le hw hg))
  obtain ⟨j,room,upper⟩:=upper_price_exists hw half legal
  refine ⟨f,half,opt,(card_le_card only).trans (by simp),j,room,upper,?_⟩
  let u:=row A f j
  let a:=row A f l.2.1
  let m:=∑ i,shore v l.1 i
  have spread : (∑ i,v i*slackField A f u i)=
      (∑ i,shore v l.1 i*(u-row A f i))+v l.2.1*slackField A f u l.2.1 := by
    have point i : v i*slackField A f u i=shore v l.1 i*(u-row A f i)+
        (if i=l.2.1 then v i*slackField A f u i else 0) := by
      by_cases h : i∈l.1
      · have ne : i≠l.2.1:=fun eq=>one.free (eq ▸ h)
        have used:0<f i:=by rw [full i h];exact positive i
        simp [shore,h,ne,slackField,max_eq_right (sub_nonneg.mpr (upper.1 i used)),u]
      · by_cases eq : i=l.2.1
        · simp [eq,shore,one.free]
        · have empty : f i<w i:=by rw [zero i h eq];exact positive i
          simp [shore,h,eq,slackField,max_eq_left (sub_nonpos.mpr (upper.2 i empty)),u]
    rw [sum_congr rfl (fun i _=>point i),sum_add_distrib]
    simp
  change (∑ i,shore v l.1 i*(row A f i-a))≤0 at slope
  change 0≤∑ i,v i*slackField A f u i
  rw [spread];simp only [mul_sub,sum_sub_distrib,←sum_mul] at slope ⊢
  change (∑ i,shore v l.1 i*row A f i)-m*a≤0 at slope
  change 0≤m*u-(∑ i,shore v l.1 i*row A f i)+v l.2.1*max 0 (u-a)
  cases live : l.2.2 with
  | false =>
    obtain ⟨empty,rest⟩:=empty_branch_motion l live visits
    have space:f l.2.1<w l.2.1:=by change fillBranch w l.1 l.2.1 l.2.1<_;rw [empty];exact positive _
    have price:u≤a:=upper.2 _ space
    have still : m=0:=rest
    rw [still,zero_mul,sub_zero] at slope
    rw [still,zero_mul,max_eq_left (sub_nonpos.mpr price),mul_zero,add_zero]
    linarith only [slope]
  | true =>
    have rootLegal:=partial_branch_price sy diag nn l live visits
    have au:a≤u:=rootLegal.2 j room
    rw [max_eq_right (sub_nonneg.mpr au)]
    rcases eq_or_lt_of_le au with equal|strict
    · rw [←equal,sub_self,mul_zero,add_zero];linarith only [slope]
    · have sat:f l.2.1=w l.2.1:=le_antisymm (half.1 _).2 (le_of_not_gt fun h=>strict.not_ge (upper.2 _ h))
      have motion:=saturated_root_motion l visits sat
      change 0≤m+v l.2.1 at motion
      nlinarith only [slope,mul_nonneg motion (sub_nonneg.mpr au)]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.saturated_root_motion
#print axioms SparseHalfSuite.Balance.upper_direction
