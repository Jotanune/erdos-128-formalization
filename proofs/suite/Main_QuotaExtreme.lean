import HalfExtremes
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def quotaSlice (w : V I) (q : ℝ) : Set (V I) :=
  Set.Icc (0 : V I) w ∩ {g : V I | ∑ i,g i=q}

theorem quota_move {w f : V I} {q : ℝ} (hf : f∈quotaSlice w q) {u v : I} (uv : u≠v)
    {t : ℝ} (t0 : 0≤t) (source : t≤f u) (target : t≤w v-f v) : move f u v t∈quotaSlice w q := by
  refine ⟨⟨fun i=>?_,fun i=>?_⟩,?_⟩
  case refine_3 =>
    change (∑ i, move f u v t i)=q
    simpa [move,sum_add_distrib,←mul_sum,sum_sub_distrib,atom] using hf.2
  all_goals
    have fi : 0≤f i := hf.1.1 i
    have wi : f i≤w i := hf.1.2 i
    by_cases h : i=u
    · subst i;simp [move,atom,uv];linarith only [fi,wi,source,t0]
    · by_cases s : i=v
      · subst i;simp [move,atom,uv.symm];linarith only [fi,wi,target,t0]
      · first | simpa [move,atom,h,s] using hf.1.1 i | simpa [move,atom,h,s] using hf.1.2 i

/-- Rounding uses only nonnegative off-diagonal entries and a zero diagonal;
the original quota and the total size of the box can be arbitrary. -/
theorem quota_extreme (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    (w : V I) (q : ℝ) (existsPlan : (quotaSlice w q).Nonempty) :
    ∃ f∈quotaSlice w q,(∀ g∈quotaSlice w q,energy A f≤energy A g) ∧ (partialSites w f).card≤1 := by
  classical
  have compact : IsCompact (quotaSlice w q) := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const)
  obtain ⟨g,hg,opt⟩:=compact.exists_isMinOn existsPlan (energy_cont A).continuousOn
  let P (n : ℕ):=∃ f∈quotaSlice w q,energy A f=energy A g ∧ (partialSites w f).card=n
  have found : ∃ n,P n := ⟨_,g,hg,rfl,rfl⟩
  obtain ⟨f,hf,eq,sz⟩:=Nat.find_spec found
  have best : ∀ h∈quotaSlice w q,energy A f≤energy A h := fun h hh=>eq ▸ (isMinOn_iff.mp opt h hh)
  refine ⟨f,hf,best,?_⟩
  by_contra! h
  obtain ⟨u,hu,v,hv,uv⟩:=Finset.one_lt_card.mp h
  have step (i j : I) (hi : i∈partialSites w f) (hj : j∈partialSites w f) (ne : i≠j) (down : row A f j≤row A f i) : False := by
    let t:=min (f i) (w j-f j)
    let k:=move f i j t
    have tp : 0<t := lt_min (mem_filter.mp hi).2.1 (sub_pos.mpr (mem_filter.mp hj).2.2)
    have hk : k∈quotaSlice w q := quota_move hf ne tp.le (min_le_left _ _) (min_le_right _ _)
    have ke : energy A k=energy A f := by
      apply le_antisymm _ (best _ hk)
      rw [show energy A k=_ from move_energy sy diag f i j t]
      linarith only [mul_nonpos_of_nonneg_of_nonpos tp.le (sub_nonpos.mpr down),mul_nonneg (sq_nonneg t) (nn i j)]
    have sub : partialSites w k⊆partialSites w f := by
      intro l inc;by_cases il : l=i
      · exact il ▸ hi
      · by_cases jl : l=j
        · exact jl ▸ hj
        · simpa [partialSites,k,move,atom,il,jl] using inc
    have strict : partialSites w k⊂partialSites w f := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro same
      by_cases endpt : f i≤w j-f j
      · have p:=(mem_filter.mp (same ▸ hi : i∈partialSites w k)).2.1
        simp [k,move,atom,ne,t,min_eq_left endpt] at p
      · have p:=(mem_filter.mp (same ▸ hj : j∈partialSites w k)).2.2
        simp [k,move,atom,ne.symm,t,min_eq_right (le_of_not_ge endpt)] at p
    have lower:=Finset.card_lt_card strict
    have least:=Nat.find_min' found (show P (partialSites w k).card from ⟨k,hk,ke.trans eq,rfl⟩)
    omega
  rcases le_total (row A f v) (row A f u) with a|a
  · exact step u v hu hv uv a
  · exact step v u hv hu uv.symm a
end
end SparseHalfSuite
#print axioms SparseHalfSuite.quota_move
#print axioms SparseHalfSuite.quota_extreme

