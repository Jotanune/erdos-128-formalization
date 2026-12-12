import Region.RazHalves
import Region.Pair440
import Region.Cycles

/-! Weighted sparse case of Razborov's Theorem 3.4, adapted directly to
nonnegative real capacities. No rational approximation, degree rounding
or appeal to an external extremal theorem is required. -/
namespace L128
open Erdos128 Universal Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem StrictCE.density_lower (ce : StrictCE G w) (hw : Normalized w) :
    4/25 < density G w := by
  have ht := ce _ (proportionalHalf_feasible hw)
  rw [energy_proportionalHalf] at ht
  unfold density
  linarith only [ht]

namespace Raz

theorem single (tf : TriangleFree G) (hw : Normalized w) (ce : StrictCE G w)
    (v : V) (hv : 1/4 ≤ weightedDegree G w v) : 9/50 < density G w := by
  have hh : restricted w Set.univ = w := by funext x; simp [restricted]
  have hu : setMass w Set.univ = 1 := by simpa [setMass] using hw.2
  have hp := Pair440.profile tf hw ce Set.univ v
  rw [hu,hh] at hp
  exact large_degree hv (by linarith only [ce.degree_lt tf hw v]) hp

def reserve (G : SimpleGraph V) (w : V → ℝ) (r s v : V) :=
  w v - Cycles.N G w r v - Cycles.N G w s v

theorem parts (tf : TriangleFree G) (hw : Normalized w)
    {r s : V} (he : G.Adj r s) (hr : weightedDegree G w r ≤ 1/4)
    (hs : weightedDegree G w s ≤ 1/4) :
    Parts G w (Cycles.N G w r) (Cycles.N G w s) (reserve G w r s)
      (weightedDegree G w r) (weightedDegree G w s) := by
  refine ⟨side_nonneg hw _,side_nonneg hw _,?_,?_,hr,hs,rfl,rfl,?_,?_,?_⟩
  · intro v
    have hh : G.Adj r v → ¬G.Adj s v := fun h k => tf r s v he k (G.symm h)
    by_cases h : G.Adj r v
    · simp [reserve,Cycles.N,restricted,neighborSites,h,hh h]
    · by_cases k : G.Adj s v <;> simp [reserve,Cycles.N,restricted,neighborSites,h,k,hw.1 v]
  · intro v
    unfold reserve
    ring
  · simp only [reserve,Finset.sum_sub_distrib,hw.2]
    rfl
  · exact energy_restricted_independent G w _ (neighborhood_independent G tf r)
  · exact energy_restricted_independent G w _ (neighborhood_independent G tf s)

theorem incident_bound (hw : Normalized w) {r s : V}
    (hs : ∀ v, G.Adj r v → weightedDegree G w v ≤ weightedDegree G w s) :
    interaction G (Cycles.N G w r) w ≤ weightedDegree G w r * weightedDegree G w s := by
  rw [interaction_symm,interaction_eq_degree_sum]
  change _ ≤ (∑ v, Cycles.N G w r v)*weightedDegree G w s
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h : G.Adj r v
  · exact mul_le_mul_of_nonneg_left (hs v h) (side_nonneg hw _ v)
  · simp [Cycles.N,restricted,neighborSites,h]

theorem extreme_edge (tf : TriangleFree G) (hw : Normalized w) (ce : StrictCE G w)
    {r s : V} (he : G.Adj r s) (hr : weightedDegree G w r ≤ 1/4)
    (hrmax : ∀ v, weightedDegree G w v ≤ weightedDegree G w r)
    (hsmax : ∀ v, G.Adj r v → weightedDegree G w v ≤ weightedDegree G w s) :
    threshold < density G w := by
  have p := parts tf hw he hr ((hrmax s).trans hr)
  have hc := incident_bound hw hsmax
  rw [← p.incident] at hc
  exact small_degree (ce.density_lower hw).le (density_le hw hrmax) hr
    (degree_nonneg G hw s) (hrmax s) p.total hc (p.union_half ce) (p.left_half ce)
    (p.swap.left_half ce)

end Raz

theorem StrictCE.razborov (ce : StrictCE G w) (tf : TriangleFree G) (hw : Normalized w) :
    Raz.threshold < density G w := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra ht
    have hh := hw.2
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty] at hh
    norm_num at hh
  obtain ⟨r,_,hmax⟩ := Finset.exists_max_image _ (weightedDegree G w) hne
  have hr (v : V) : weightedDegree G w v ≤ weightedDegree G w r := hmax v (Finset.mem_univ _)
  rcases le_total (1/4) (weightedDegree G w r) with h | h
  · linarith only [Raz.root_data.2.2,Raz.single tf hw ce r h]
  let T := Finset.univ.filter (G.Adj r)
  have hT : T.Nonempty := by
    by_contra hn
    have hd : weightedDegree G w r = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      exact if_neg fun he => hn ⟨v,Finset.mem_filter.mpr ⟨hv,he⟩⟩
    linarith only [hd,ce.density_lower hw,density_le hw hr]
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image T (weightedDegree G w) hT
  exact Raz.extreme_edge tf hw ce (Finset.mem_filter.mp hs).2 h hr
    (fun v hv => hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))

theorem StrictCE.raz_safe (ce : StrictCE G w) (tf : TriangleFree G) (hw : Normalized w) :
    87549/500000 < 2*energy G w := Raz.root_data.2.1.trans (ce.razborov tf hw)

theorem sparse_halves (tf : TriangleFree G) (hw : Normalized w)
    (hl : 2*energy G w ≤ (33-Real.sqrt 161)/116) : HasHalfAtMost G w (1/50) := by
  by_contra hn
  unfold HasHalfAtMost at hn
  push_neg at hn
  exact (StrictCE.razborov hn tf hw).not_ge hl

theorem MaxCut.R2B (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : Normalized w) (ce : StrictCE G w) : 343/52800 < surplus G w S :=
  Cycles.total_R2B tf hw mc ((by norm_num : (7/40 : ℝ) < 87549/500000).trans (ce.raz_safe tf hw))

end
end L128
#print axioms L128.StrictCE.razborov
#print axioms L128.sparse_halves
#print axioms L128.MaxCut.R2B
