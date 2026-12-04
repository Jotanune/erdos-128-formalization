import Inertia_SlackDirection
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem finite_slack_endpoints {A : M I} {w f : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (hf : f∈halves w) (v : V I) {θ : ℝ} (legal : LegalThreshold A w f θ)
    (dir : 0≤∑ i,v i*slackField A f θ i) :
    ∃ j,LegalThreshold A w f (row A f j) ∧ 0≤∑ i,v i*slackField A f (row A f j) i := by
  classical
  let used:=univ.filter (fun i=>0<f i)
  let room:=univ.filter (fun i=>f i<w i)
  have nonempty : used.Nonempty := by
    by_contra no
    have zero (i : I):f i=0:=le_antisymm (le_of_not_gt fun h=>no ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (hf.1 i).1
    have h:=hf.2;simp only [zero,sum_const_zero] at h;norm_num at h
  have space : room.Nonempty := by
    by_contra no
    have all (i : I):f i=w i:=le_antisymm (hf.1 i).2 (le_of_not_gt fun h=>no ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have h:=hf.2;simp_rw [all] at h;rw [hw.2] at h;norm_num at h
  obtain ⟨u,hu,low⟩:=used.exists_max_image (row A f) nonempty
  obtain ⟨r,hr,high⟩:=room.exists_min_image (row A f) space
  have span:=And.intro (legal.1 u (mem_filter.mp hu).2) (legal.2 r (mem_filter.mp hr).2)
  have atPrice (k : ℝ) (l : row A f u≤k) (h : k≤row A f r):LegalThreshold A w f k:=
    ⟨fun i p=>(low i (mem_filter.mpr ⟨mem_univ _,p⟩)).trans l,fun i q=>h.trans (high i (mem_filter.mpr ⟨mem_univ _,q⟩))⟩
  let S:=saturatedSites w f
  have cost (k : ℝ) (ad : LegalThreshold A w f k) :
      (∑ i,v i*slackField A f k i)=k*(∑ i,shore v S i)-∑ i,shore v S i*row A f i := by
    have pay i : v i*slackField A f k i=shore v S i*(k-row A f i):=by
      by_cases h : f i=w i
      · have p:0<f i:=h ▸ positive i
        simp [S,saturatedSites,shore,h,slackField,max_eq_right (sub_nonneg.mpr (ad.1 i p))]
      · have room:=lt_of_le_of_ne (hf.1 i).2 h
        simp [S,saturatedSites,shore,h,slackField,max_eq_left (sub_nonpos.mpr (ad.2 i room))]
    simp_rw [pay,mul_sub,sum_sub_distrib,←sum_mul,mul_comm (∑ i,shore v S i) k]
  rw [cost θ legal] at dir
  by_cases sg : 0≤∑ i,shore v S i
  · have ad:=atPrice _ (span.1.trans span.2) le_rfl
    refine ⟨r,ad,?_⟩;rw [cost _ ad];linarith only [dir,mul_le_mul_of_nonneg_right span.2 sg]
  · have ad:=atPrice _ le_rfl (span.1.trans span.2)
    refine ⟨u,ad,?_⟩;rw [cost _ ad];linarith only [dir,mul_le_mul_of_nonpos_right span.1 (le_of_not_ge sg)]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.finite_slack_endpoints
