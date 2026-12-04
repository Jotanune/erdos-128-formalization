import Inertia_InteractionMass
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C]

omit [Fintype C] in
/-- Equality in the half-mass bound forces a single price on all occupied
sites, even when the same half occurs with several legal thresholds. -/
theorem flat_threshold (A : M I) {w f : V I} (positive : ∀ i,0<w i) (hf : f∈halves w)
    (J : Finset C) (live : J.Nonempty) (p θ : V C) (pp : ∀ c∈J,0<p c) {κ : ℝ} (kp : 0<κ)
    (legal : ∀ c∈J,LegalThreshold A w f (θ c))
    (marginal_eq : ∀ i,f i=∑ c∈J,w i*(p c*slackField A f (θ c) i)/κ) :
    ∃ price,LegalThreshold A w f price ∧ ∀ i,slackField A f price i=0 := by
  let q:=∑ c∈J,p c
  let b:=∑ c∈J,p c*θ c
  let t:=(b-κ)/q
  have qp:0<q:=sum_pos' (fun c h=>(pp c h).le) (by obtain ⟨c,h⟩:=live;exact ⟨c,h,pp c h⟩)
  have prices i (used : 0<f i):row A f i=t:=by
    have full : f i=w i:=by
      apply le_antisymm (hf.1 i).2
      apply le_of_not_gt;intro room
      have vanish : ∀ c∈J,w i*(p c*slackField A f (θ c) i)/κ=0:=by
        intro c hc;simp [slackField,max_eq_left (sub_nonpos.mpr ((legal c hc).2 i room))]
      have z:=(marginal_eq i).trans (sum_eq_zero vanish)
      exact used.ne' z
    have point c (hc : c∈J):w i*(p c*slackField A f (θ c) i)/κ=
        (w i/κ)*(p c*θ c-p c*row A f i):=by
      rw [slackField,max_eq_right (sub_nonneg.mpr ((legal c hc).1 i used))];ring
    have equality:=marginal_eq i
    rw [full,sum_congr rfl point,←mul_sum,sum_sub_distrib,←sum_mul] at equality
    change w i=(w i/κ)*(b-q*row A f i) at equality
    field_simp [kp.ne'] at equality
    have cancel:=equality.resolve_right (positive i).ne'
    apply (eq_div_iff qp.ne').mpr
    linarith only [cancel,mul_comm (row A f i) q]
  obtain ⟨c,hc⟩:=live
  have usedSome : ∃ i,0<f i:=by
    by_contra no;push_neg at no
    have total:=sum_nonpos (s:=univ) (fun j _=>no j)
    rw [hf.2] at total;norm_num at total
  obtain ⟨i,hi⟩:=usedSome
  have low : t≤θ c:=(prices i hi) ▸ (legal c hc).1 i hi
  have outside j (room : f j<w j):t≤row A f j:=low.trans ((legal c hc).2 _ room)
  refine ⟨t,⟨fun j used=>(prices j used).le,outside⟩,?_⟩
  intro j
  apply max_eq_left
  apply sub_nonpos.mpr
  by_cases used : 0<f j
  · exact (prices j used).ge
  · apply outside;exact (le_of_not_gt used).trans_lt (positive j)
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.flat_threshold
