import Inertia_RecurrentBranch
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section

theorem small_positive {P : ℝ→Prop} (h : ArbitrarilySmall P) {a b : ℝ} (pos : 0<a) :
    ArbitrarilySmall (fun t=>P t ∧ 0<a+t*b) := by
  intro ε eps
  have den : 0<1+|b|:=by positivity
  obtain ⟨t,tp,small,p⟩:=h (min ε (a/(1+|b|))) (lt_min eps (div_pos pos den))
  have bound:=(lt_div_iff₀ den).mp (small.trans_le (min_le_right _ _))
  exact ⟨t,tp,small.trans_le (min_le_left _ _),p,by nlinarith only [bound,tp,mul_le_mul_of_nonneg_left (neg_abs_le b) tp.le]⟩

variable {I : Type} [Fintype I] [DecidableEq I]
theorem branch_field_affine (A : M I) (w v : V I) (l : BranchLabel I) (t : ℝ) (i : I) :
    row A (fillBranch (perturbed w v t) l.1 l.2.1) i =
    row A (fillBranch w l.1 l.2.1) i+t*row A (branchDirection v l.1 l.2.1) i := by
  rw [show fillBranch (perturbed w v t) l.1 l.2.1=_ from affine_branch w v l.1 l.2.1 t]
  unfold row;simp_rw [mul_add,sum_add_distrib,←mul_assoc]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro j _;ring

theorem partial_branch_price {A : M I} (sy : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    {w v : V I} (l : BranchLabel I) (live : l.2.2=true) (visits : ArbitrarilySmall (BranchVisit A w v l)) :
    let f:=fillBranch w l.1 l.2.1
    LegalThreshold A w f (row A f l.2.1) := by
  intro f
  let d:=branchDirection v l.1 l.2.1
  let g t:=fillBranch (perturbed w v t) l.1 l.2.1
  have affine t i : g t i=f i+t*d i:=congrFun (affine_branch w v l.1 l.2.1 t) i
  have order (t : ℝ) (h : BranchVisit A w v l t) (i j : I) (p : 0<g t i) (q : g t j<perturbed w v t j) :
      row A (g t) i≤row A (g t) j := by
    by_cases eq : i=j
    · rw [eq]
    · apply first_order_half sy diag nn h.half (fun f hf=>h.optimal.trans_le (beta_le h.law hf)) eq p q
  have visit t (h : BranchVisit A w v l t):0<g t l.2.1 ∧ g t l.2.1<perturbed w v t l.2.1 := by
    refine ⟨of_decide_eq_true (h.occupied.trans live),lt_of_le_of_ne (h.half.1 _).2 ?_⟩
    intro q;apply h.free;rw [h.full];exact mem_filter.mpr ⟨mem_univ _,q⟩
  have limit (i j : I) (h : ArbitrarilySmall (fun t=>row A (g t) i≤row A (g t) j)) : row A f i≤row A f j := by
    have q:=small_linear_limit (a:=row A f i-row A f j) (b:=row A d i-row A d j)
      (small_mono h (by intro t px;dsimp only [g] at px;rw [branch_field_affine,branch_field_affine] at px
                        ;change row A f i+t*row A d i≤row A f j+t*row A d j at px
                        ;nlinarith only [px]))
    linarith only [q]
  constructor
  · intro i used;apply limit;apply small_mono (small_positive (b:=d i) visits used)
    intro t h;apply order t h.1 i l.2.1 (affine t i ▸ h.2) (visit t h.1).2
  · intro i room;apply limit
    apply small_mono (small_positive (a:=w i-f i) (b:=v i-d i) visits (sub_pos.mpr room))
    intro t h;apply order t h.1 _ _ (visit t h.1).1
    rw [affine];change _<w i+t*v i;nlinarith only [h.2]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.small_positive
#print axioms SparseHalfSuite.Balance.branch_field_affine
#print axioms SparseHalfSuite.Balance.partial_branch_price
