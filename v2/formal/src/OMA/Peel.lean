import OMA.Potential
import Region.IntegratedSign

/-! A finite induction for general deletion profiles. A strictly positive
root degree lets us reduce support. Fractional deletion goes straight to
the target half, so there is no compactness or rational-weight assumption. -/
namespace L128.OMA.Potential
open Erdos128 Universal Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H w : V → ℝ}
variable {M p t b c E : ℝ} {φ : ℝ → ℝ}

structure Profile (φ : ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  start : φ 0 = b
  step : ∀ t, 0 < t → t ≤ 1/2 → ∃ p > 0, ∀ E d S, 0 < d → E ≤ φ t →
    2*p*E ≤ (1/2+t)*(S-d^2+p*d) →
    (d ≤ t → Preserves E (φ t) (E-S) (φ (t-d))) ∧
    (t ≤ d → Preserves E (φ t) (E-t/d*S) b)

theorem Range.profile (h : Range b c) : Profile (F b c) b := by
  refine ⟨h.pos,by simp [F],?_⟩
  intro t ht _
  refine ⟨price b c t,h.slope ht.le,?_⟩
  intro E d S _ he hv
  exact ⟨fun _ => h.small_step ht.le rfl he hv,h.large_step ht rfl he hv⟩

def support (H : V → ℝ) := Finset.univ.filter fun v => 0 < H v

theorem remove_support (G : SimpleGraph V) (H : V → ℝ) (v : V)
    (hd : 0 < weightedDegree G H v) :
    (support (restricted H (neighborSites G v)ᶜ)).card < (support H).card := by
  apply Finset.card_lt_card
  have he (u : V) : u ∈ support (restricted H (neighborSites G v)ᶜ) ↔
      ¬G.Adj v u ∧ 0 < H u := by
    by_cases h : G.Adj v u <;> simp [support,restricted,neighborSites,h]
  constructor
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he u |>.mp hu).2⟩
  · intro h
    apply hd.not_ge
    apply Finset.sum_nonpos
    intro u _
    split_ifs with ha
    · by_contra! hpos
      exact ((he u).mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩))).1 ha
    · exact le_rfl

theorem root (G : SimpleGraph V) (hn : ∀ v, 0 ≤ H v)
    (hm : ∑ v, H v = M) (hM : 0 < M) (hp : 0 < p) (hE : 0 < energy G H) :
    ∃ v, 0 < weightedDegree G H v ∧
      2*p*energy G H ≤ M*(neighborSecondDegree G H v -
        weightedDegree G H v ^ 2 + p*weightedDegree G H v) := by
  let d := weightedDegree G H
  let S := neighborSecondDegree G H
  have h₀ (v : V) (hz : d v = 0) : S v ≤ 0 := by
    have hu (u : V) : weightedDegree G H u ≤ M := by
      rw [← hm]
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · exact hn _
    apply le_trans _ (show d v*M ≤ 0 by rw [hz,zero_mul])
    unfold d weightedDegree
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : G.Adj v u
    · simp only [h,if_true]
      exact mul_le_mul_of_nonneg_left (hu u) (hn u)
    · simp [h]
  by_contra! hh
  have hl (v : V) : 0 < 2*p*energy G H - M*(S v - d v^2+p*d v) := by
    apply sub_pos.mpr
    have hg : 0 ≤ d v := by
      apply Finset.sum_nonneg
      intro u _
      split_ifs
      · exact hn _
      · exact le_rfl
    rcases hg.eq_or_lt with h|h
    · change 0 = d v at h
      rw [← h]
      have hnp := mul_nonpos_of_nonneg_of_nonpos hM.le (h₀ v h.symm)
      have hep : 0 < 2*p*energy G H := by positivity
      linarith only [hnp,hep]
    · exact hh v h
  have ht := positive_product H _ hn (hM.trans_eq hm.symm) hl
  have hu : lawMean H S = lawMean H (fun v => d v^2) := by
    simpa only [S,d,sq] using U_swap G H H
  change 0 < lawMean H (fun v => 2*p*energy G H - M*(S v - d v^2+p*d v)) at ht
  have hc (z : ℝ) : lawMean H (fun _ => z) = z*M := by
    unfold lawMean
    rw [← Finset.sum_mul,hm,mul_comm]
  rw [lawMean_sub,hc,lawMean_smul,lawMean_add,lawMean_sub,hu,
    lawMean_smul,show lawMean H d = 2*energy G H from weighted_degree_average G H] at ht
  linarith only [ht]

theorem remove_all (tf : TriangleFree G) (hn : ∀ v, 0 ≤ H v)
    (hm : ∑ v, H v = 1/2+t) (v : V) :
    let T := restricted H (neighborSites G v)ᶜ
    Subweight H T ∧ (∑ u, T u) = 1/2+(t-weightedDegree G H v) ∧
    energy G T = energy G H - neighborSecondDegree G H v := by
  refine ⟨?_,?_,neighborhood_complement_energy G tf H v⟩
  · intro u
    by_cases h : G.Adj v u <;> simp [restricted,neighborSites,h,hn u]
  · have hs (u : V) : restricted H (neighborSites G v)ᶜ u +
        restricted H (neighborSites G v) u = H u := by
      by_cases h : G.Adj v u <;> simp [restricted,neighborSites,h]
    have ha := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => hs u)
    rw [Finset.sum_add_distrib,hm] at ha
    change (∑ u, restricted H (neighborSites G v)ᶜ u) + weightedDegree G H v = 1/2+t at ha
    linarith only [ha]

theorem remove_part (tf : TriangleFree G) (hn : ∀ v, 0 ≤ H v)
    (hm : ∑ v, H v = 1/2+t) (ht : 0 < t) (v : V) (hd : t ≤ weightedDegree G H v) :
    ∃ z, PhysicalHalf H z ∧ energy G z = energy G H - t/weightedDegree G H v*neighborSecondDegree G H v := by
  let N := restricted H (neighborSites G v)
  let a := t/weightedDegree G H v
  have hp := ht.trans_le hd
  have ha : 0 ≤ a := div_nonneg ht.le hp.le
  have hu : a ≤ 1 := (div_le_one hp).mpr hd
  refine ⟨fun u => H u + (-a)*N u,⟨?_,?_⟩,?_⟩
  · intro u
    dsimp only
    by_cases h : G.Adj v u
    · have he : N u = H u := if_pos h
      rw [he]
      constructor <;> linarith only [mul_nonneg ha (hn u),mul_le_of_le_one_left (hn u) hu]
    · have he : N u = 0 := if_neg h
      simp [he,hn u]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,hm,
      show (∑ u, N u) = weightedDegree G H v by rfl,neg_mul,
      show a*weightedDegree G H v = t from div_mul_cancel₀ _ hp.ne']
    ring
  · rw [energy_affine,show energy G N = 0 from energy_restricted_independent G H _
      (neighborhood_independent G tf v),show interaction G H N = neighborSecondDegree G H v
        from interaction_neighborhood G H v]
    unfold a
    ring

end
end L128.OMA.Potential
#print axioms L128.OMA.Potential.root
#print axioms L128.OMA.Potential.remove_part
