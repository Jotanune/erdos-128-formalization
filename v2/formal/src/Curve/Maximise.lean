import Curve.Discount
import Erdos128.BCLWeightedTransfer
import Erdos128.IndependentCompletion
import Erdos128.EdgeVariance
import Mathlib.Analysis.Convex.Topology

/- The discount is the maximum of a quadratic over an auxiliary compact
interval. This form avoids any division or extension at zero mass. -/
namespace L128.Curve.Reserve
open Erdos128 Universal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U X : V → ℝ} {M q z : ℝ}

theorem attain_score (G : SimpleGraph V) (hw : Normalized U) (q : ℝ) :
    ∃ z, z ∈ Set.Icc (0:ℝ) 1 ∧ ∃ X : V → ℝ, Subweight U X ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ Y : V → ℝ, Subweight U Y →
        score q y (∑ i,Y i) (density G Y) ≤ score q z (∑ i,X i) (density G X) := by
  let val : ℝ × (V → ℝ) → ℝ := fun x => score q x.1 (∑ i,x.2 i) (density G x.2)
  have he : Continuous (fun x : ℝ × (V → ℝ) => energy G x.2) :=
    (energy_continuous G).comp continuous_snd
  have hc : Continuous val := by unfold val score density; fun_prop
  have hk : IsCompact ((Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (0:V → ℝ) U) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨z,X⟩,⟨hz,hx⟩,hmax⟩ := hk.exists_isMaxOn
    ⟨(0,U),⟨le_rfl,zero_le_one⟩,hw.1,le_rfl⟩ hc.continuousOn
  refine ⟨z,hz,X,fun i => ⟨hx.1 i,hx.2 i⟩,?_⟩
  intro y hy Y hY
  have hh : (y,Y) ∈ (Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (0:V → ℝ) U :=
    ⟨hy,fun i => (hY i).1,fun i => (hY i).2⟩
  exact hmax hh

theorem at_site (hx : Subweight U X) (hm : ∑ i,X i = M)
    (hmax : ∀ Y : V → ℝ, Subweight U Y →
      score q z (∑ i,Y i) (density G Y) ≤ score q z M (density G X))
    (i : V) (hi : 0 < X i) :
    4*variance q*z^2*M ≤ (2*z*variance q-z^2)*weightedDegree G X i := by
  have f : 2*(4*variance q*z^2*M-(2*z*variance q-z^2)*weightedDegree G X i) ≤ 0 := by
    apply first_order (t:=4*variance q*z^2) hi
    intro x h₀ h₁
    have hh : Subweight U (addAt X i (-x)) := by
      intro j
      by_cases hj : j=i
      · subst j
        simp only [addAt,singleMass,if_true]
        exact ⟨by linarith only [h₁],by linarith only [h₀,(hx i).2]⟩
      · simp only [addAt,singleMass,if_neg hj,add_zero]
        exact hx j
    have ht := hmax _ hh
    unfold score density at ht
    rw [sum_addAt,hm,energy_addAt] at ht
    linarith only [ht]
  linarith only [f]

theorem sublaw (hw : Normalized U) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < density G U) :
    ∃ (X : V → ℝ) (M : ℝ), Subweight U X ∧ (∑ i,X i) = M ∧ 0 < M ∧
      0 < density G (unit X M) ∧
      discount q (density G U) ≤ M^2*discount q (density G (unit X M)) ∧
      ∀ i, 0 < unit X M i →
        4*variance q*density G (unit X M) ≤
          (8*variance q+density G (unit X M))*weightedDegree G (unit X M) i := by
  have hv : 0 < variance q := mul_pos hq (sub_pos.mpr hq')
  obtain ⟨z,_,X,hX,hm⟩ := attain_score G hw q
  let M := ∑ i,X i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (hX i).1
  have hh : discount q (density G U) ≤ score q z M (density G X) := by
    have hl := hm _ (tangent_bounds hq.le hq'.le hr) U (fun i => ⟨hw.1 i,le_rfl⟩)
    rw [hw.2] at hl
    have he := attained hv.le hr (M:=1)
    simp only [one_pow,one_mul] at he
    exact he.symm.trans_le hl
  have hpos := (discount_pos hv hr).trans_le hh
  have hp : 0 < density G X := by
    have hn : 0 ≤ density G X := mul_nonneg (by norm_num) (energy_nonneg _ fun i => (hX i).1)
    rcases hn.eq_or_lt with he|h
    · rw [← he,score,mul_zero] at hpos
      linarith only [hpos,show 0 ≤ 4*variance q*z^2*M^2 by positivity]
    · exact h
  have hm' : 0 < M := by
    rcases hM.eq_or_lt with he|h
    · have hzero := nonnegative_mass_zero (fun i => (hX i).1) he.symm
      simp [density,energy,hzero] at hp
    · exact h
  let r := density G (unit X M)
  have hd : density G X = M^2*r := by
    unfold r density
    linarith only [unit_energy G X hm']
  have hR : 0 < r := pos_of_mul_pos_right (hd ▸ hp) (sq_nonneg _)
  have hdom : score q z M (density G X) ≤ M^2*discount q r := by
    rw [hd];exact dominates hv.le hR.le z
  refine ⟨X,M,hX,rfl,hm',hR,hh.trans hdom,?_⟩
  intro i hi
  have hi' : 0 < X i := pos_of_mul_pos_right hi (by positivity)
  have hmax : ∀ Y : V → ℝ, Subweight U Y →
      score q (tangent q r) (∑ i,Y i) (density G Y) ≤
      score q (tangent q r) M (density G X) := by
    intro Y hY
    rw [hd,attained hv.le hR]
    exact (hm _ (tangent_bounds hq.le hq'.le hR) Y hY).trans hdom
  have hs := at_site hX (show ∑ i,X i = M from rfl) hmax i hi'
  apply site_algebra hv hR
  apply le_of_mul_le_mul_right _ hm'
  rw [mul_assoc _ (weightedDegree G (unit X M) i) M]
  have hw' : weightedDegree G (unit X M) i*M = weightedDegree G X i := by
    unfold unit
    rw [weightedDegree_scale]
    field_simp
  rw [hw']
  exact hs

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.sublaw

