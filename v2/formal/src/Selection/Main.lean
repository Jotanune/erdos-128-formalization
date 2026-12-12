import Selection.Small

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset

theorem no_large_site (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v,H v=M) (ha : 0 < a) (hu : a ≤ M)
    (hd : 2*a ≤ M → ∀ v,weightedDegree G H v ≤ a) :
    Model G H a (a/M) (8*a^3/(27*M)) := by
  have hp := ha.trans_le hu
  rcases le_total M (2*a) with hl|hl
  · have hs := (majority bcl tf (unit_normalized hn hm hp)
      ((le_div_iff₀ hp).mpr (by linarith only [hl] : 1/2*M ≤ a))
      ((div_le_one hp).mpr hu)).scale hp.le
    have hc : M^2*(8*(a/M)^3/27)=8*a^3/(27*M) := by
      field_simp
      ring
    simpa only [recover H hp,mul_div_cancel₀ _ hp.ne',hc] using hs
  · have hpos : 0 < M/a := div_pos hp ha
    have hh : ∑ v,unit H a v=M/a := by
      unfold unit
      rw [←mul_sum,hm,one_div,inv_mul_eq_div]
    have hc (v : V) : weightedDegree G (unit H a) v ≤ 1 := by
      unfold unit
      rw [weightedDegree_scale,one_div,inv_mul_eq_div]
      exact (div_le_one ha).mpr (hd hl v)
    obtain ⟨s,h⟩ := with_mean (fun v=>mul_nonneg (one_div_nonneg.mpr ha.le) (hn v)) hh hpos hc
    have hk : 2 ≤ M/a := (le_div_iff₀ ha).mpr hl
    have hs : Model G (unit H a) 1 (1/(M/a)) (8/(27*(M/a))) := by
      rcases le_total (M/a) 3 with hl'|hl'
      · exact middle h bcl tf hk hl'
      · exact small h tf hl'
    have hprice : a^2*(8/(27*(M/a)))=8*a^3/(27*M) := by
      field_simp
      ring
    simpa only [recover H ha,mul_one,one_div_div,hprice] using hs.scale ha.le

theorem remove_sites (bcl : Partitions.{u}) (tf : TriangleFree G) (ha : 0 < a) (n : ℕ)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v,H v=M) (hu : a ≤ M) (hsize : M ≤ n*a) :
    Model G H a (a/M) (8*a^3/(27*M)) := by
  induction n generalizing H M with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hsize
    linarith only [ha,hsize,hu]
  | succ n ih =>
    by_cases h : 2*a ≤ M ∧ ∃ v, a ≤ weightedDegree G H v
    · obtain ⟨h₂,v,hv⟩ := h
      obtain ⟨P,hP,hE⟩ := piece tf hn ha hv
      have hh : a < M := by linarith only [ha,h₂]
      have hR : Model G (fun x=>H x-P x) a (a/(M-a)) (8*a^3/(27*(M-a))) := by
        apply ih
        · exact fun x=>sub_nonneg.mpr (hP.1 x).2
        · rw [sum_sub_distrib,hm,hP.2]
        · linarith only [h₂]
        · push_cast at hsize
          linarith only [hsize]
      have hc := combine hP ha hh (fun x=>show P x+(H x-P x)=H x by ring) hR
      rw [hE] at hc
      apply hc.weaken
      apply le_of_eq
      have hd := sub_pos.mpr hh
      have hp := ha.trans hh
      field_simp
      ring
    · apply no_large_site bcl tf hn hm ha hu
      intro h₂ v
      exact le_of_not_ge (fun hv=>h ⟨h₂,v,hv⟩)

/-- Proportional finite sampling at a prescribed real quota, with the
sharp expected unordered edge cost. Only the two unweighted partition
bounds, stated in Partitions, are imported as mathematical hypotheses. -/
theorem selection (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v,H v=M) (_hp : 0<M) (ha : 0≤a) (hu : a≤M) :
    Model G H a (a/M) (8*a^3/(27*M)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa only [zero_div,zero_pow (by decide : 3 ≠ 0),mul_zero] using Model.zero G hn
  obtain ⟨n,hs⟩ := exists_nat_gt (M/a)
  exact remove_sites bcl tf h n hn hm hu ((div_lt_iff₀ h).mp hs).le

end
end L128.Selection
#print axioms L128.Selection.no_large_site
#print axioms L128.Selection.remove_sites
#print axioms L128.Selection.selection
