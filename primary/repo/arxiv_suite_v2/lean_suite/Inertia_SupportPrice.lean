import Inertia_UpperPrice
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def usedNeighbours (A : M I) (f : V I) (i : I):Finset I:=univ.filter (fun j=>A i j=1 ∧ 0<f j)

theorem selected_degree_price {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (simple : ∀ i j,A i j=0 ∨ A i j=1) {w f : V I} (hw : capacities w) {σ : ℝ} (sp : 0<σ)
    (floor : ∀ i,σ<w i) (hf : f∈halves w) (paid : energy A f=beta A w)
    (bp : 0<beta A w) (ext : (partialSites w f).card≤1) {θ : ℝ} (legal : LegalThreshold A w f θ)
    (i : I) (used : 0<f i) : σ*(usedNeighbours A f i).card<θ := by
  let S:=usedNeighbours A f i
  have member j : j∈S ↔ A i j=1 ∧ 0<f j:=by simp [S,usedNeighbours]
  have bySite : row A f i=∑ j∈S,f j:=by
    unfold row
    rw [show (∑ j∈S,f j)=∑ j,if j∈S then f j else 0 by rw [←sum_filter];simp]
    apply sum_congr rfl;intro j _
    by_cases h : j∈S
    · simp [h,(member j).mp h |>.1]
    · rw [if_neg h];rcases simple i j with no|edge
      · simp [no]
      · have z:=le_antisymm (le_of_not_gt fun p=>h ((member j).mpr ⟨edge,p⟩)) (hf.1 j).1
        simp [z]
  have thetaPos : 0<θ:=by
    have bill:=slack_payment hf legal
    have nonneg : 0≤∑ j,w j*slackField A f θ j:=sum_nonneg (fun j _=>mul_nonneg (sp.trans (floor j)).le (le_max_left _ _))
    linarith only [bill,paid,bp,nonneg]
  by_cases ne : S.Nonempty
  · have amount (g : V I) (gt : ∀ j∈S,σ<g j) : σ*S.card<∑ j∈S,g j:=by
      have total:=sum_lt_sum_of_nonempty ne gt
      simpa [mul_comm] using total
    by_cases missing : ∃ r∈S,f r<w r
    · obtain ⟨r,hr,room⟩:=missing
      have adj:=(member r).mp hr
      have off:i≠r:=by intro eq;subst r;have h:=adj.1;rw [diag] at h;norm_num at h
      have rp : r∈partialSites w f:=mem_filter.mpr ⟨mem_univ _,adj.2,room⟩
      have full j (pos : 0<f j) (diff : j≠r) : f j=w j:=
        le_antisymm (hf.1 j).2 (le_of_not_gt (fun h=>diff ((card_le_one.mp ext) j (mem_filter.mpr ⟨mem_univ _,pos,h⟩) r rp)))
      let d:=min (f i) (w r-f r)
      have dp:0<d:=lt_min used (sub_pos.mpr room)
      have world:=move_feasible hf off dp.le (min_le_left _ _) (min_le_right _ _)
      have bill:=paid.trans_le (beta_le hw world)
      rw [move_energy sy diag,adj.1,mul_one] at bill
      have pr:row A f r=θ:=le_antisymm (legal.1 r adj.2) (legal.2 r room)
      rw [pr] at bill
      have gap:d≤θ-row A f i:=by
        by_contra neg
        nlinarith only [bill,mul_pos dp (sub_pos.mpr (lt_of_not_ge neg))]
      let g (j : I) :=f j+(if j=r then d else 0)
      have gain : σ<f r+d:=by
        rcases le_total (f i) (w r-f r) with small|large
        · rw [show d=f i from min_eq_left small,full i used off];linarith only [adj.2,floor i]
        · rw [show d=w r-f r from min_eq_right large];linarith only [floor r]
      have cost:(∑ j∈S,g j)=(∑ j∈S,f j)+d:=by simp [g,sum_add_distrib,hr]
      have amt:=amount g (by
        intro j hj;by_cases eq : j=r
        · simpa [g,eq] using gain
        · simpa [g,eq,full j ((member j).mp hj).2 eq] using floor j)
      change σ*S.card<θ
      linarith only [amt,cost,gap,bySite]
    · have h:=amount f (by
        intro j hj;have eq:=le_antisymm (hf.1 j).2 (le_of_not_gt (fun p=>missing ⟨j,hj,p⟩))
        rw [eq];exact floor j)
      change σ*S.card<θ
      linarith only [h,bySite,legal.1 i used]
  · have empty : S=∅:=not_nonempty_iff_eq_empty.mp ne
    change σ*S.card<θ
    simpa [empty] using thetaPos
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.selected_degree_price
