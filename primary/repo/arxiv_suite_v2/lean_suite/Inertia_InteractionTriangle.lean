import Inertia_InteractionFlat
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]

def interaction (A : M I) (f : C→V I) (b : ℝ) (c k : C):=form A (f k) (f c)-2*b
def tiltedWeight (A : M I) (w : V I) (f : C→V I) (θ p : V C) (κ : ℝ) (c : C):=
  p c*(∑ i,w i*slackField A (f c) (θ c) i)/κ

theorem positive_interaction_triangle {A : M I} (sy : symm A) {w : V I} (hw : capacities w) (wp : ∀ i,0<w i)
    (f : C→V I) (θ p : V C) (prob : capacities p) (pp : ∀ c,0<p c) (b κ : ℝ)
    (half : ∀ c,f c∈halves w) (paid : ∀ c,energy A (f c)=b)
    (legal : ∀ c,LegalThreshold A w (f c) (θ c))
    (noFlat : ∀ c t,LegalThreshold A w (f c) t → ¬∀ i,slackField A (f c) t i=0)
    (common : ∀ i,mixture (fun c=>slackField A (f c) (θ c)) p i=κ) :
    let r:=tiltedWeight A w f θ p κ
    let edge:=fun c k=>0 < interaction A f b c k
    capacities r ∧ (∀ k,1/2≤∑ c∈univ.filter (fun c=>edge c k),r c) ∧
      (∀ J : Finset C,(∀ c∈J,∀ k∈J,¬edge c k) → (∑ c∈J,r c)<1/2) ∧
      ∃ c k j,c≠k ∧ k≠j ∧ j≠c ∧ edge c k ∧ edge k j ∧ edge j c := by
  intro r edge
  classical
  obtain ⟨root⟩ : Nonempty C:=by
    by_contra no
    have empty : (univ : Finset C)=∅:=eq_empty_iff_forall_notMem.mpr (fun c _=>no ⟨c⟩)
    have one:=prob.2;rw [empty,sum_empty] at one;norm_num at one
  let l c:=slackField A (f c) (θ c)
  obtain ⟨i,active⟩ : ∃ i,0<l root i:=by
    by_contra no;push_neg at no
    exact noFlat root _ (legal root) (fun i=>le_antisymm (no i) (le_max_left _ _))
  have kp : 0<κ:=by
    have bound:=single_le_sum (f:=fun c=>p c*l c i)
      (fun c _=>mul_nonneg (pp c).le (le_max_left _ _)) (mem_univ root)
    exact (mul_pos (pp root) active).trans_le (bound.trans (common i).le)
  let m:=slackMass w p l κ
  have nn c i : 0≤m c i:=div_nonneg (mul_nonneg (wp i).le (mul_nonneg (pp c).le (le_max_left _ _))) kp.le
  have cols i : (∑ c,m c i)=w i:=slack_marginal l kp common i
  have norm c:columnMass m c=r c:=by
    change (∑ i,w i*(p c*l c i)/κ)=p c*(∑ i,w i*l c i)/κ
    rw [mul_sum];simp only [div_eq_mul_inv,←sum_mul]
    congr 1;apply sum_congr rfl;intro j _;ring
  have sym c k : edge c k ↔ edge k c:=by
    change 0<form A _ _-2*b ↔ 0<form A _ _-2*b
    rw [form_symm sy (f k) (f c)]
  have irref c : ¬edge c c:=by
    change ¬0<form A (f c) (f c)-2*b
    have bill:=paid c
    change (form A (f c) (f c))/2=b at bill;linarith
  have fills c k (free : ¬edge c k) j (hit : 0<m c j):f k j=w j:=by
    have lp:0<l c j:=by
      by_contra no
      exact hit.not_ge (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (wp j).le (mul_nonpos_of_nonneg_of_nonpos (pp c).le (le_of_not_gt no))) kp.le)
    apply (interaction_fills A (half c) (half k) (legal c)).2 _ j lp
    rw [paid];exact le_of_not_gt free
  let nbr (k : C):=univ.filter (fun c=>edge c k)
  have degree k : 1/2≤∑ c∈nbr k,r c:=by
    simp_rw [←norm]
    apply interaction_degree hw (half k) nn cols
    intro c notMem;apply fills _ _ (by simpa [nbr] using notMem)
  have strict (J : Finset C) (ind : ∀ c∈J,∀ k∈J,¬edge c k) : (∑ c∈J,r c)<1/2:=by
    by_contra no
    have big:1/2≤∑ c∈J,columnMass m c:=by simpa only [norm] using le_of_not_gt no
    have live:J.Nonempty:=by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at big;norm_num at big
    obtain ⟨k,hk⟩:=live
    let g:=incomingMass m J
    have same c (hc : c∈J):f c=g:=half_mass_equality (half c)
      (sublaw_dominated nn cols J (half c) (fun a ha=>fills a c (ind a ha c hc))) big
    have legalG c (hc : c∈J):LegalThreshold A w g (θ c):=same c hc ▸ legal c
    have marginal_eq j:g j=∑ c∈J,w j*(p c*slackField A g (θ c) j)/κ:=by
      apply sum_congr rfl;intro c hc
      change w j*(p c*slackField A (f c) (θ c) j)/κ=_
      rw [same c hc]
    obtain ⟨t,kt,flat⟩:=flat_threshold A wp (same k hk ▸ half k) J ⟨k,hk⟩ p θ (fun c _=>pp c) kp legalG marginal_eq
    rw [←same k hk] at kt flat
    exact noFlat k t kt flat
  refine ⟨⟨fun c=>(norm c) ▸ sum_nonneg (fun i _=>nn c i),?_⟩,degree,strict,?_⟩
  · simp_rw [←norm];rw [←bill_total];simpa [incomingMass,cols] using hw.2
  · have existsPair : ∃ c∈nbr root,∃ k∈nbr root,edge c k:=by
      by_contra no;push_neg at no
      exact (strict (nbr root) no).not_ge (degree root)
    obtain ⟨c,hc,k,hk,e⟩:=existsPair
    have cr:edge c root:=(mem_filter.mp hc).2
    have kr:edge k root:=(mem_filter.mp hk).2
    exact ⟨c,k,root,fun eq=>irref k (eq ▸ e),fun eq=>irref root (eq ▸ kr),
      fun eq=>irref c (eq ▸ cr),e,kr,(sym _ _).mp cr⟩
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.positive_interaction_triangle
