import Bound23.Minimum
import Erdos128.OuterReduction
import Erdos128.DeletedCutCompletion
import Selection.Cut
import Mathlib.Data.Real.Sqrt

/- The original finite optimization problems. All capacities are real
and may vanish. beta is the minimum over physical halves. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def budget (r : ℝ) : ℝ := (1-r)*(1/2-r)/2
def height (r : ℝ) : ℝ := r*(1/2-r)/2
def start : ℝ := (Real.sqrt 17-1)/8
def profile (I : ℝ) : ℝ := (Real.sqrt (1+32*I)-1)/8-I
def point (I : ℝ) : ℝ := 1/2-(Real.sqrt (1+32*I)-1)/4

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {T : ℝ}
def cut (G : SimpleGraph V) (w : V → ℝ) := sInf (Set.range (cutInternalEnergy G w))

theorem ordered (G : SimpleGraph V) (w : V → ℝ) :
    ∃ S, cutInternalEnergy G w S = cut G w ∧ setMass w S ≤ setMass w Sᶜ := by
  obtain ⟨S,hS,h⟩ := ordered_minimum_internal_cut_exists G w
  have hb : ∀ b ∈ Set.range (cutInternalEnergy G w), cutInternalEnergy G w S ≤ b := by
    rintro _ ⟨U,rfl⟩
    exact hS U
  exact ⟨S,le_antisymm (le_csInf ⟨_,S,rfl⟩ hb) (csInf_le ⟨_,hb⟩ ⟨S,rfl⟩),h⟩

theorem cut_le (G : SimpleGraph V) (w : V → ℝ) (S : Set V) :
    cut G w ≤ cutInternalEnergy G w S := by
  obtain ⟨U,h⟩ := minimum_internal_cut_exists G w
  unfold cut
  refine csInf_le ?_ ⟨S,rfl⟩
  refine ⟨cutInternalEnergy G w U,?_⟩
  rintro _ ⟨Z,rfl⟩
  exact h Z

theorem restricted_nn (hw : Normalized w) (S : Set V) (i : V) :
    0 ≤ restricted w S i := by
  unfold restricted
  split_ifs
  · exact hw.1 i
  · exact le_rfl

theorem cut_nn (G : SimpleGraph V) (hw : Normalized w) : 0 ≤ cut G w := by
  obtain ⟨S,h,-⟩ := ordered G w
  rw [← h]
  exact add_nonneg (energy_nonneg _ (restricted_nn hw _)) (energy_nonneg _ (restricted_nn hw _))

theorem lower (hw : Normalized w) (h : T ≤ beta G w) : NoCheapHalf G w T := by
  obtain ⟨f,-,hf,hm⟩ := minimum G hw
  exact fun g hg => h.trans (hf.symm.le.trans (hm g hg))

theorem lower_beta (hw : Normalized w) (h : NoCheapHalf G w T) : T ≤ beta G w := by
  obtain ⟨f,hf,he,-⟩ := minimum G hw
  exact (h f hf).trans he.le

theorem cap (G : SimpleGraph V) (hw : Normalized w) {f : V → ℝ}
    (hf : PhysicalHalf w f) : beta G w ≤ energy G f :=
  lower hw le_rfl _ hf

theorem completion_cost {x : ℝ} (hx : 3/8 < x) (hu : x ≤ 1/2) :
    completionPsi x = height x := by
  rw [completionPsi,if_neg (not_le.mpr hx),if_pos hu]
  rfl

/-- Two disjoint subweights are not needed. It suffices that they fit
    together in the original capacity. Denominators in the cost inequality
    have been cleared by the square of the available mass. -/
theorem fill {A B : V → ℝ} {b u : ℝ} (h : NoCheapHalf G w T)
    (hA : ∀ v, 0 ≤ A v) (hB : ∀ v, 0 ≤ B v) (hc : ∀ v, A v + B v ≤ w v)
    (hb : ∑ v,B v = b) (hu : 0 ≤ u) (hv : u ≤ b) (hp : 0 < b)
    (hm : (∑ v,A v)+u=1/2) :
    b^2*T ≤ b^2*energy G A + b*u*interaction G A B + u^2*energy G B := by
  have ha : PhysicalHalf w (fun v => A v + (u/b)*B v) := by
    refine ⟨fun v => ⟨add_nonneg (hA v) (mul_nonneg (div_nonneg hu hp.le) (hB v)),?_⟩,?_⟩
    · exact (add_le_add le_rfl (mul_le_of_le_one_left (hB v) ((div_le_one hp).mpr hv))).trans (hc v)
    · rw [sum_add_distrib,←mul_sum,hb,div_mul_cancel₀ _ hp.ne',hm]
  have e := h _ ha
  rw [energy_affine] at e
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg b)).trans_eq
  field_simp
  ring

theorem scale {Y : V → ℝ} {y : ℝ} (h : NoCheapHalf G w T)
    (hY : ∀ v, 0 ≤ Y v) (hc : ∀ v, Y v ≤ w v)
    (hy : ∑ v,Y v=y) (hu : 1/2 ≤ y) : 4*y^2*T ≤ energy G Y := by
  have hh : PhysicalHalf w (fun v => (1/2/y)*Y v) := by
    have hp : 0 < y := by linarith
    constructor
    · intro v
      exact ⟨mul_nonneg (by positivity) (hY v),
        (mul_le_of_le_one_left (hY v) ((div_le_one hp).mpr hu)).trans (hc v)⟩
    · rw [←mul_sum,hy,div_mul_cancel₀ _ hp.ne']
  have he := h _ hh
  rw [energy_scale] at he
  have hp : 0<y := by linarith
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*y^2 by positivity)).trans_eq
  field_simp
  ring

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.ordered
#print axioms L128.PetersenCurve.lower
#print axioms L128.PetersenCurve.fill
#print axioms L128.PetersenCurve.scale

