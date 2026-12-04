import Inertia_UpperBranch
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def UpperCandidate (A : M I) (w : V I) (c : PriceLabel I) : Prop:=
  PriceCandidate A w c ∧ labelHalf w c c.2.2<w c.2.2

noncomputable instance upperFintype (A : M I) (w : V I) : Fintype {c // UpperCandidate A w c}:=
  Fintype.ofFinite _

theorem upper_price_law {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (bp : 0<beta A w) :
    ∃ (p : V {c // UpperCandidate A w c}) (κ : ℝ),capacities p ∧ (activeChoices p).card≤Fintype.card I ∧
      0<κ ∧ κ=average p (fun c=>labelPrice A w c.val)/2-2*beta A w ∧
      ∀ i,mixture (fun c=>slackField A (labelHalf w c.val) (labelPrice A w c.val)) p i=κ := by
  let C:={c // UpperCandidate A w c}
  let l (c : C):=slackField A (labelHalf w c.val) (labelPrice A w c.val)
  have tangent (v : V I) (tan : ∑ i,v i=0):∃ c : C,0≤∑ i,v i*l c i := by
    obtain ⟨f,hf,paid,ext,j,space,legal,direction⟩:=upper_direction sy diag nn hw positive maximum v tan
    obtain ⟨S,r,_,_,eq,_⟩:=extreme_branch_label hw hf ext
    let c : PriceLabel I:=(S,r,j)
    have fEq : labelHalf w c=f:=eq.symm
    have tEq : labelPrice A w c=row A f j:=by change row A (labelHalf w c) j=_;rw [fEq]
    have ok : UpperCandidate A w c:=by
      unfold UpperCandidate PriceCandidate;rw [fEq,tEq];exact ⟨⟨hf,paid,ext,legal⟩,space⟩
    refine ⟨⟨c,ok⟩,?_⟩
    change 0≤∑ i,v i*slackField A (labelHalf w c) (labelPrice A w c) i
    rwa [fEq,tEq]
  obtain ⟨q,k,hq,eq⟩:=tangent_alternative l tangent
  obtain ⟨p,κ,hp,size,equal⟩:=thin_common_law l hq eq
  have identity:=balanced_field_identity w hw p hp (fun c=>labelHalf w c.val) (fun c=>labelPrice A w c.val)
      (fun c=>c.property.1.1) (fun c=>c.property.1.2.2.2) (fun c=>c.property.1.2.1) equal
  have pos (c : C) : 0<labelPrice A w c.val/2-2*beta A w:=
    upper_slack_positive sy diag nn hw positive c.property.1.1 c.property.1.2.1 bp c.property.2 c.property.1.2.2.2
  obtain ⟨c,pc⟩ : ∃ c : C,0<p c:=by
    by_contra no;push_neg at no
    have h:=(sum_nonpos (s:=univ) (fun i _=>no i));rw [hp.2] at h;norm_num at h
  have meanPos : 0<∑ c,p c*(labelPrice A w c.val/2-2*beta A w):=
    sum_pos' (fun c _=>mul_nonneg (hp.1 c) (pos c).le) ⟨c,mem_univ _,mul_pos pc (pos c)⟩
  have expand (c : C):p c*(labelPrice A w c.val/2-2*beta A w)=
      (p c*labelPrice A w c.val)*(1/2)-p c*(2*beta A w):=by ring
  simp only [expand,sum_sub_distrib,←sum_mul,hp.2,one_mul] at meanPos
  have formula:=identity.1
  change κ=(∑ c,p c*labelPrice A w c.val)/2-2*beta A w at formula
  exact ⟨p,κ,hp,size,by linarith only [formula,meanPos],identity.1,equal⟩

theorem covers_all_sites {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (bp : 0<beta A w) :
    ∀ i,∃ f∈halves w,energy A f=beta A w ∧ (partialSites w f).card≤1 ∧ f i=w i ∧
      ∃ j,f j<w j ∧ LegalThreshold A w f (row A f j) ∧ row A f i<row A f j := by
  obtain ⟨p,κ,hp,_,kp,_,equal⟩:=upper_price_law sy diag nn hw positive maximum bp
  intro i
  have used : ∃ c : {c // UpperCandidate A w c},
      0<p c*slackField A (labelHalf w c.val) (labelPrice A w c.val) i := by
    by_contra no;push_neg at no
    have total:=sum_nonpos (s:=univ) (fun c _=>no c)
    exact kp.not_ge ((equal i).symm.trans_le total)
  obtain ⟨c,cpos⟩:=used
  have slack : 0<slackField A (labelHalf w c.val) (labelPrice A w c.val) i := by
    by_contra h;exact cpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (hp.1 c) (le_of_not_gt h))
  have gap:row A (labelHalf w c.val) i<labelPrice A w c.val:=by
    by_contra no;rw [slackField,max_eq_left (sub_nonpos.mpr (le_of_not_gt no))] at slack;exact (lt_irrefl _ slack)
  have cand:=c.property.1
  have full : labelHalf w c.val i=w i:=le_antisymm (cand.1.1 i).2
    (le_of_not_gt (fun h=>gap.not_ge (cand.2.2.2.2 _ h)))
  exact ⟨_,cand.1,cand.2.1,cand.2.2.1,full,c.val.2.2,c.property.2,cand.2.2.2,gap⟩
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.upper_price_law
#print axioms SparseHalfSuite.Balance.covers_all_sites
