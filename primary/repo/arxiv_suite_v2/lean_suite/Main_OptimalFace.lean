import Main_QuotaExtreme
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def exchangeLength (w f : V I) (i j : I) := min (f i) (w j-f j)
def exchangeEnd (w f : V I) (i j : I) := move f i j (exchangeLength w f i j)

theorem boundary_optimum (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    (w f : V I) (hf : f∈halves w) (optimal : ∀ g∈halves w,energy A f≤energy A g)
    {i j : I} (ne : i≠j) (hi : i∈partialSites w f) (hj : j∈partialSites w f) :
    let k:=exchangeEnd w f i j
    0<exchangeLength w f i j ∧ k∈halves w ∧ energy A k=energy A f ∧
    (partialSites w k).card<(partialSites w f).card ∧ row A f i=row A f j ∧ A i j=0 := by
  let t:=exchangeLength w f i j
  let k:=exchangeEnd w f i j
  have pos : 0<t := lt_min (mem_filter.mp hi).2.1 (sub_pos.mpr (mem_filter.mp hj).2.2)
  have hk : k∈halves w := move_feasible hf ne pos.le (min_le_left _ _) (min_le_right _ _)
  have price := le_antisymm (first_order_half sy diag nn hf optimal ne (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.2)
    (first_order_half sy diag nn hf optimal ne.symm (mem_filter.mp hj).2.1 (mem_filter.mp hi).2.2)
  have eq : energy A k=energy A f-t^2*A i j := by
    change energy A (move f i j t)=_
    rw [move_energy sy diag,price,sub_self,mul_zero,add_zero]
  have paid:=optimal k hk
  have cost : t^2*A i j=0 := le_antisymm (by linarith only [paid,eq]) (mul_nonneg (sq_nonneg t) (nn i j))
  have no:= (mul_eq_zero.mp cost).resolve_left (pow_ne_zero _ pos.ne')
  have sub : partialSites w k⊆partialSites w f := by
    intro l inc;by_cases il : l=i
    · exact il ▸ hi
    · by_cases jl : l=j
      · exact jl ▸ hj
      · simpa [partialSites,k,exchangeEnd,move,atom,il,jl] using inc
  have strict : partialSites w k⊂partialSites w f := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro same
    by_cases wall : f i≤w j-f j
    · have h:=(mem_filter.mp (same ▸ hi : i∈partialSites w k)).2.1
      simp [k,exchangeEnd,exchangeLength,move,atom,ne,min_eq_left wall] at h
    · have h:=(mem_filter.mp (same ▸ hj : j∈partialSites w k)).2.2
      simp [k,exchangeEnd,exchangeLength,move,atom,ne.symm,min_eq_right (le_of_not_ge wall)] at h
  exact ⟨pos,hk,by rw [eq,cost,sub_zero],card_lt_card strict,price,no⟩

def extremeHalves (A : M I) (w : V I) :=
  {f : V I | f∈halves w ∧ energy A f=beta A w ∧ (partialSites w f).card≤1}

theorem optimal_half_convex_hull (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    (w : V I) (hw : capacities w) (f : V I) (hf : f∈halves w) (opt : energy A f=beta A w) :
    f∈convexHull ℝ (extremeHalves A w) := by
  classical
  suffices all : ∀ n : ℕ,∀ g : V I,(partialSites w g).card=n → g∈halves w → energy A g=beta A w →
      g∈convexHull ℝ (extremeHalves A w) by exact all _ f rfl hf opt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro g count hg best
    by_cases small : (partialSites w g).card≤1
    · exact subset_convexHull ℝ _ ⟨hg,best,small⟩
    obtain ⟨i,hi,j,hj,ne⟩:=Finset.one_lt_card.mp (lt_of_not_ge small)
    have optimal : ∀ u∈halves w,energy A g≤energy A u := fun u hu=>best ▸ beta_le hw hu
    obtain ⟨pt,left,lc,ln,_,_⟩:=boundary_optimum A sy diag nn w g hg optimal ne hi hj
    obtain ⟨ps,right,rc,rn,_,_⟩:=boundary_optimum A sy diag nn w g hg optimal ne.symm hj hi
    let τ:=exchangeLength w g i j
    let σ:=exchangeLength w g j i
    have non : 0<τ+σ := add_pos pt ps
    have mass : σ/(τ+σ)+τ/(τ+σ)=1 := by rw [←add_div,add_comm σ τ,div_self non.ne']
    have mixed:=(convex_convexHull ℝ (extremeHalves A w)) (ih _ (count ▸ ln) _ rfl left (lc.trans best))
      (ih _ (count ▸ rn) _ rfl right (rc.trans best)) (div_nonneg ps.le non.le) (div_nonneg pt.le non.le) mass
    have exactPlan : (σ/(τ+σ)) • exchangeEnd w g i j + (τ/(τ+σ)) • exchangeEnd w g j i=g := by
      funext a
      change σ/(τ+σ)*(g a+τ*(atom j a-atom i a))+τ/(τ+σ)*(g a+σ*(atom i a-atom j a))=g a
      field_simp;ring
    exact exactPlan ▸ mixed
end
end SparseHalfSuite
#print axioms SparseHalfSuite.boundary_optimum
#print axioms SparseHalfSuite.optimal_half_convex_hull
