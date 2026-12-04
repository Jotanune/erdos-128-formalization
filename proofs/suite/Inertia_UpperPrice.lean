import Inertia_BalancedOptima
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem upper_price_exists {A : M I} {w f : V I} (hw : capacities w) (hf : f∈halves w)
    {t : ℝ} (legal : LegalThreshold A w f t) :
    ∃ r,f r<w r ∧ LegalThreshold A w f (row A f r) := by
  let room:=univ.filter (fun i=>f i<w i)
  have nonempty : room.Nonempty := by
    by_contra no
    have eq (i : I):f i=w i:=le_antisymm (hf.1 i).2 (le_of_not_gt fun h=>no ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have mass:=hf.2;simp_rw [eq] at mass;rw [hw.2] at mass;norm_num at mass
  obtain ⟨r,hr,small⟩:=room.exists_min_image (row A f) nonempty
  have space:f r<w r:=(mem_filter.mp hr).2
  exact ⟨r,space,fun i hi=>(legal.1 i hi).trans (legal.2 r space),
    fun i hi=>small i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

/-- At positive minimum energy the upper legal price has strictly positive
weighted slack. Equality would allow a cost-decreasing exchange across an edge. -/
theorem upper_slack_positive {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w f : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (hf : f∈halves w) (paid : energy A f=beta A w) (bp : 0<beta A w)
    {r : I} (space : f r<w r) (legal : LegalThreshold A w f (row A f r)) :
    0<row A f r/2-2*beta A w := by
  let θ:=row A f r
  let l (i : I):=slackField A f θ i
  have nonneg i : 0≤w i*l i:=mul_nonneg (positive i).le (le_max_left _ _)
  have tot:(∑ i,w i*l i)=θ/2-2*beta A w:=by rw [←paid];exact slack_payment hf legal
  by_contra no
  have flat:(∑ i,w i*l i)=0:=le_antisymm (tot.trans_le (le_of_not_gt no)) (sum_nonneg fun i _=>nonneg i)
  have price : 0<θ:=by linarith only [tot,flat,bp]
  have source : ∃ i,0<A r i*f i := by
    by_contra h;push_neg at h
    exact price.not_ge (sum_nonpos fun i _=>h i)
  obtain ⟨i,hi⟩:=source
  have values : 0<A r i ∧ 0<f i:=⟨lt_of_le_of_ne (nn r i) (fun h=>by rw [←h,zero_mul] at hi;exact (lt_irrefl _ hi)),
    lt_of_le_of_ne (hf.1 i).1 (fun h=>by rw [←h,mul_zero] at hi;exact (lt_irrefl _ hi))⟩
  have off : i≠r:=by intro e;subst i;rw [diag,zero_mul] at hi;exact (lt_irrefl _ hi)
  have li : l i=0:=by
    have eq:=le_antisymm ((single_le_sum (f:=fun i=>w i*l i) (fun j _=>nonneg j) (mem_univ i)).trans flat.le) (nonneg i)
    exact (mul_eq_zero.mp eq).resolve_left (positive i).ne'
  have cheap : row A f i=θ:=by
    have one : θ-row A f i≤l i:=le_max_right _ _
    linarith only [li,one,legal.1 i values.2]
  let d:=min (f i) (w r-f r)
  have dp:0<d:=lt_min values.2 (sub_pos.mpr space)
  have hf':=move_feasible hf off dp.le (min_le_left _ _) (min_le_right _ _)
  have e:=paid.trans_le (beta_le hw hf')
  rw [move_energy sy diag] at e
  have edge : 0<A i r:=by rw [sy i r];exact values.1
  change energy A f≤energy A f+d*(θ-row A f i)-d^2*A i r at e
  rw [cheap,sub_self,mul_zero,add_zero] at e
  linarith only [e,mul_pos (sq_pos_of_pos dp) edge]

omit [DecidableEq I] in
theorem covering_pair_complements {w f g : V I} (hw : capacities w) (hf : f∈halves w)
    (hg : g∈halves w) (cover : ∀ i,f i=w i ∨ g i=w i) :
    ∀ i,(f i=w i ∧ g i=0) ∨ (f i=0 ∧ g i=w i) := by
  have nn i:0≤f i+g i-w i:=by rcases cover i with h|h <;> rw [h] <;> linarith only [(hf.1 i).1,(hg.1 i).1]
  have allZero:(∑ i,(f i+g i-w i))=0:=by rw [sum_sub_distrib,sum_add_distrib,hf.2,hg.2,hw.2];norm_num
  intro i
  have atMost:=(single_le_sum (f:=fun i=>f i+g i-w i) (fun j _=>nn j) (mem_univ i)).trans allZero.le
  rcases cover i with h|h
  · exact Or.inl ⟨h,by linarith only [atMost,h,(hg.1 i).1]⟩
  · exact Or.inr ⟨by linarith only [atMost,h,(hf.1 i).1],h⟩
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.upper_price_exists
#print axioms SparseHalfSuite.Balance.upper_slack_positive
#print axioms SparseHalfSuite.Balance.covering_pair_complements
