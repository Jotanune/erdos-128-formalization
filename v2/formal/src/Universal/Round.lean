import Erdos128.BCLWeightedTransfer
import Erdos128.OriginalDomain

/-! F14. Transportation to a vertex of the fixed-mass box. The direction
from the larger current weighted degree to the smaller one is always
non-increasing for energy, even when the two coordinates are adjacent. -/
namespace L128.Round
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w f : V → ℝ} {a b : V}

def inside (w f : V → ℝ) : Finset V :=
  Finset.univ.filter fun v => 0 < f v ∧ f v < w v

theorem mem {v : V} : v ∈ inside w f ↔ 0 < f v ∧ f v < w v := by
  simp [inside]

theorem sum_update (f : V → ℝ) (a : V) (x : ℝ) :
    ∑ v, Function.update f a x v = (∑ v, f v) + (x-f a) := by
  have he (v : V) : Function.update f a x v = f v + if a=v then x-f a else 0 := by
    by_cases h : a = v
    · subst v; simp
    · simp [Function.update_of_ne (Ne.symm h),h]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem degree_mono (G : SimpleGraph V) {g : V → ℝ} (h : ∀ v, f v ≤ g v) (b : V) :
    weightedDegree G f b ≤ weightedDegree G g b := by
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs
  · exact h v
  · exact le_rfl

theorem move (hf : ∀ v, 0 ≤ f v ∧ f v ≤ w v)
    (ha : a ∈ inside w f) (hb : b ∈ inside w f) (hne : a ≠ b)
    (hd : weightedDegree G f a ≤ weightedDegree G f b) :
    ∃ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) ∧ (∑ v, g v) = ∑ v, f v ∧
      energy G g ≤ energy G f ∧ (inside w g).card < (inside w f).card := by
  let t := min (w a-f a) (f b)
  have ht : 0 < t := lt_min (sub_pos.mpr (mem.mp ha).2) (mem.mp hb).1
  have ta : t ≤ w a-f a := min_le_left _ _
  have tb : t ≤ f b := min_le_right _ _
  let u := Function.update f a (f a+t)
  let g := Function.update u b (f b-t)
  have ub : u b = f b := Function.update_of_ne hne.symm _ _
  have ga : g a = f a+t := by simp [g,u,hne]
  have gb : g b = f b-t := by simp [g]
  have go {v : V} (h : v ≠ a) (k : v ≠ b) : g v = f v := by simp [g,u,h,k]
  refine ⟨g,?_,?_,?_,?_⟩
  · intro v
    by_cases he : v = a
    · subst v; rw [ga]; constructor <;> linarith only [ta,ht,(hf a).1]
    by_cases he' : v = b
    · subst v; rw [gb]; constructor <;> linarith only [tb,ht,(hf b).2]
    rw [go he he']
    exact hf v
  · unfold g
    rw [sum_update,ub]
    unfold u
    rw [sum_update]
    ring
  · have hm : weightedDegree G f a ≤ weightedDegree G u b := by
      apply hd.trans
      apply degree_mono
      intro v
      by_cases h : v=a
      · subst v; simp [u,ht.le]
      · simp [u,h]
    have h₁ : energy G u = energy G f + t*weightedDegree G f a := by
      unfold u
      rw [energy_update_coordinate]
      ring
    unfold g
    rw [energy_update_coordinate,ub,h₁]
    linarith only [mul_le_mul_of_nonneg_left hm ht.le]
  · apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro v hv
      by_cases he : v=a
      · exact he.symm ▸ ha
      by_cases he' : v=b
      · exact he'.symm ▸ hb
      rw [mem,go he he'] at hv
      exact mem.mpr hv
    · intro h
      rcases le_total (w a-f a) (f b) with h₁ | h₂
      · have het : t = w a-f a := min_eq_left h₁
        have h₃ := (mem.mp (h ha)).2
        linarith only [ga,het,h₃]
      · have het : t = f b := min_eq_right h₂
        have h₃ := (mem.mp (h hb)).1
        linarith only [gb,het,h₃]

theorem round (G : SimpleGraph V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ w v) :
    ∃ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) ∧ (∑ v, g v) = ∑ v, f v ∧
      energy G g ≤ energy G f ∧ (inside w g).card ≤ 1 := by
  by_cases hc : (inside w f).card ≤ 1
  · exact ⟨f,hf,rfl,le_rfl,hc⟩
  rw [Finset.card_le_one] at hc
  push_neg at hc
  obtain ⟨a,ha,b,hb,hne⟩ := hc
  have hh : ∃ g, (∀ v, 0 ≤ g v ∧ g v ≤ w v) ∧ (∑ v, g v) = ∑ v, f v ∧
      energy G g ≤ energy G f ∧ (inside w g).card < (inside w f).card := by
    rcases le_total (weightedDegree G f a) (weightedDegree G f b) with ht|ht
    · exact move hf ha hb hne ht
    · exact move hf hb ha hne.symm ht
  obtain ⟨g,hg,hmg,heg,hlt⟩ := hh
  obtain ⟨z,hz,hmz,hez,hnz⟩ := round G hg
  exact ⟨z,hz,hmz.trans hmg,hez.trans heg,hnz⟩
termination_by (inside w f).card
decreasing_by exact hlt

theorem physical (G : SimpleGraph V) (hf : PhysicalHalf w f) :
    ∃ g, PhysicalHalf w g ∧ energy G g ≤ energy G f ∧ (inside w g).card ≤ 1 := by
  obtain ⟨g,hg,hm,he,hn⟩ := round G hf.1
  exact ⟨g,⟨hg,hm.trans hf.2⟩,he,hn⟩

end
end L128.Round
#print axioms L128.Round.round
#print axioms L128.Round.physical
