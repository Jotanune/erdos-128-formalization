import Universal.Quota
import Erdos128.EdgeVariance
import Mathlib.Data.Real.Archimedean

/-! S130, S136 and S138 §3. Induction on an upper bound for M/a.
The removal is allowed at any vertex, including one of weight zero. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}

theorem piece (tf : TriangleFree G) (hn : ∀ v, 0 ≤ H v)
    (ha : 0 < a) {v : V} (hd : a ≤ weightedDegree G H v) :
    ∃ P, PhysicalPortion H a P ∧ energy G P = 0 := by
  let c := a / weightedDegree G H v
  have hp := ha.trans_le hd
  have hc : 0 ≤ c := div_nonneg ha.le hp.le
  have hu : c ≤ 1 := (div_le_one hp).mpr hd
  refine ⟨fun x => c*restricted H (neighborSites G v) x,⟨?_,?_⟩,?_⟩
  · intro x
    simp only [restricted]
    split_ifs
    · exact ⟨mul_nonneg hc (hn x),mul_le_of_le_one_left (hn x) hu⟩
    · simpa only [mul_zero,le_refl,true_and] using hn x
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hp.ne'
  · rw [energy_scale,energy_restricted_independent G H _ (neighborhood_independent G tf v),mul_zero]

theorem residual (tf : TriangleFree G) (hn : ∀ v, 0 ≤ H v) (hm : ∑ v, H v = M)
    (ha : 0 < a) (hu : a ≤ M) (hd : 2*a ≤ M → ∀ v, weightedDegree G H v ≤ a) :
    Model G H a (a/M) (3*a^3/(8*M)) := by
  have hp := ha.trans_le hu
  have hz : a/M ≤ 1 := (div_le_one hp).mpr hu
  have hsmall (h : a/M ≤ 1/2) (v : V) : weightedDegree G (unit H M) v ≤ a/M := by
    have hc := (div_le_iff₀ hp).mp h
    have hbound := hd (by linarith only [hc]) v
    unfold unit
    rw [weightedDegree_scale,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hbound hp.le
  have hs := quota tf (unit_normalized hn hm hp) (div_nonneg ha.le hp.le) hz hsmall
  have hr := hs.scale hp.le
  have he : M^2 * (3*(a/M)^3/8) = 3*a^3/(8*M) := by
    field_simp
    ring
  simpa only [recover H hp,mul_div_cancel₀ _ hp.ne',he] using hr

theorem quota_induction (tf : TriangleFree G) (ha : 0 < a) (n : ℕ)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v, H v = M) (hu : a ≤ M) (hsize : M ≤ n*a) :
    Model G H a (a/M) (3*a^3/(8*M)) := by
  induction n generalizing H M with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hsize
    linarith only [ha,hsize,hu]
  | succ n ih =>
    by_cases h : 2*a ≤ M ∧ ∃ v, a ≤ weightedDegree G H v
    · obtain ⟨h₂,v,hv⟩ := h
      obtain ⟨P,hP,hE⟩ := piece tf hn ha hv
      apply insert_piece P ha (by linarith only [ha,h₂]) hP hE
      apply ih
      · exact fun x => sub_nonneg.mpr (hP.1 x).2
      · rw [Finset.sum_sub_distrib,hm,hP.2]
      · linarith only [h₂]
      · push_cast at hsize
        linarith only [hsize]
    · apply residual tf hn hm ha hu
      intro h₂ v
      exact le_of_not_ge (fun hv => h ⟨h₂,v,hv⟩)

/-- Exact filling lemma for arbitrary nonnegative capacities and real quotas. -/
theorem filling (tf : TriangleFree G) (hn : ∀ v, 0 ≤ H v)
    (hm : ∑ v, H v = M) (_hp : 0 < M) (ha : 0 ≤ a) (hu : a ≤ M) :
    Model G H a (a/M) (3*a^3/(8*M)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa only [zero_div,zero_pow (by decide : 3 ≠ 0),mul_zero] using Model.zero G hn
  obtain ⟨n,hs⟩ := exists_nat_gt (M/a)
  exact quota_induction tf h n hn hm hu ((div_lt_iff₀ h).mp hs).le

/-- Linear costs may be priced against the exact mean, with no minimizer
or support restriction. -/
theorem completion_cost {w P : V → ℝ} {b : ℝ} (tf : TriangleFree G)
    (ce : NoCheapHalf G w b) (hP : Subweight w P)
    (hpw : ∀ v, P v + H v = w v) (hn : ∀ v, 0 ≤ H v)
    (hm : ∑ v, H v = M) (hp : 0 < M) (ha : 0 ≤ a) (hu : a ≤ M)
    (ht : (∑ v, P v) + a = 1/2) :
    b ≤ energy G P + (a/M)*interaction G P H + 3*a^3/(8*M) := by
  obtain ⟨I,fi,π,F,hπ,hf,havg,hcost⟩ := filling tf hn hm hp ha hu
  have hh (i : I) : PhysicalHalf w (fun v => P v + 1*F i v) := by
    simp only [one_mul]
    constructor
    · intro v
      exact ⟨add_nonneg (hP v).1 ((hf i).1 v).1,
        (add_le_add_left ((hf i).1 v).2 _).trans_eq (hpw v)⟩
    · rw [Finset.sum_add_distrib,(hf i).2,ht]
  have hl := mean_mono hπ.1 (fun i => ce _ (hh i))
  have hi : lawMean π (fun i => interaction G P (F i)) = a/M * interaction G P H := by
    rw [mean_interaction]
    simp only [havg,interaction_scale]
  simp only [energy_affine,lawMean_add,lawMean_smul,lawMean_const hπ,hi] at hl
  simp only [one_pow,one_mul] at hl
  linarith only [hl,hcost]

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.filling
#print axioms L128.Universal.Fill.completion_cost
