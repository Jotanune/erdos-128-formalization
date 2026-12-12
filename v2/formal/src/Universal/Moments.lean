import Universal.Deletion
import Verify.Flags

/-! Spectral estimates of the filling lemma by finite sums.
The inequality for T follows by summing (g u + g v)^2 over edges. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V Ω : Type*} [Fintype V] [Fintype Ω] {G : SimpleGraph V} {μ : V → ℝ}

theorem mean_mono {π : Ω → ℝ} (h : ∀ i, 0 ≤ π i) {f g : Ω → ℝ}
    (hh : ∀ i, f i ≤ g i) : lawMean π f ≤ lawMean π g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (h i)

theorem mean_right (π : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    lawMean π (fun i => f i * a) = lawMean π f * a := by
  simp only [lawMean,Finset.sum_mul,mul_assoc]

theorem mean_div (π : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    lawMean π (fun i => f i / a) = lawMean π f / a := by
  simp only [div_eq_mul_inv,mean_right]

theorem mean_interaction (G : SimpleGraph V) (π : Ω → ℝ) (f : V → ℝ) (g : Ω → V → ℝ) :
    lawMean π (fun i => interaction G f (g i)) =
      interaction G f (fun v => lawMean π (fun i => g i v)) := by
  simp only [interaction_eq_degree_sum,lawMean,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem interaction_symm (G : SimpleGraph V) (f g : V → ℝ) :
    interaction G f g = interaction G g f := by
  simp only [interaction,add_comm]

theorem interaction_self (G : SimpleGraph V) (f : V → ℝ) :
    interaction G f f = 2 * energy G f := by
  rw [interaction_eq_degree_sum,weighted_degree_average]

theorem interaction_scale (G : SimpleGraph V) (f g : V → ℝ) (c : ℝ) :
    interaction G f (fun v => c * g v) = c * interaction G f g := by
  simp only [interaction_eq_degree_sum,Finset.mul_sum,mul_assoc]

theorem interaction_zero (G : SimpleGraph V) (f : V → ℝ) :
    interaction G f (fun _ => 0) = 0 := by
  simp [interaction_eq_degree_sum]

theorem interaction_shift (G : SimpleGraph V) (f g h : V → ℝ) (c : ℝ) :
    interaction G f (fun v => g v + c*h v) =
      interaction G f g + c*interaction G f h := by
  simp only [interaction_eq_degree_sum,Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib]

theorem energy_sub (G : SimpleGraph V) (f g : V → ℝ) :
    energy G (fun v => f v - g v) = energy G f - interaction G f g + energy G g := by
  simpa only [neg_one_mul,neg_sq,one_pow,one_mul,sub_eq_add_neg] using energy_affine G f g (-1)

theorem degree_nonneg (G : SimpleGraph V) (hμ : Normalized μ) (v : V) :
    0 ≤ weightedDegree G μ v := by
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact hμ.1 _
  · exact le_rfl

theorem degree_le (G : SimpleGraph V) (hμ : Normalized μ) (v : V) :
    weightedDegree G μ v ≤ 1 := by
  apply le_trans _ hμ.2.le
  apply Finset.sum_le_sum
  intro u _
  split_ifs
  · exact le_rfl
  · exact hμ.1 _

def tilted (G : SimpleGraph V) (μ : V → ℝ) : V → ℝ :=
  fun v => μ v * weightedDegree G μ v
def second (G : SimpleGraph V) (μ : V → ℝ) :=
  lawMean μ (fun v => weightedDegree G μ v ^ 2)
def variance (G : SimpleGraph V) (μ : V → ℝ) := second G μ - (density G μ)^2
def bias (G : SimpleGraph V) (μ : V → ℝ) : V → ℝ :=
  fun v => μ v * (weightedDegree G μ v - density G μ)

theorem avg_degree (G : SimpleGraph V) (μ : V → ℝ) :
    lawMean μ (weightedDegree G μ) = density G μ := weighted_degree_average G μ

theorem variance_eq (G : SimpleGraph V) (hμ : Normalized μ) :
    lawMean μ (fun v => (weightedDegree G μ v - density G μ)^2) = variance G μ := by
  simp only [sub_sq, mul_assoc, lawMean_add,lawMean_sub, lawMean_smul,mean_right,
    lawMean_const hμ,avg_degree]
  unfold variance second
  ring

theorem variance_nonneg (G : SimpleGraph V) (hμ : Normalized μ) : 0 ≤ variance G μ :=
  sub_nonneg.mpr (degree_mean_square_le_second G hμ)

theorem variance_bound (tf : TriangleFree G) (hμ : Normalized μ) :
    variance G μ ≤ density G μ*(1/2-density G μ) := by
  have hh : second G μ ≤ energy G μ := degree_second_moment_le_energy G tf hμ
  unfold variance density
  linarith only [hh]

theorem density_le {D : ℝ} (hμ : Normalized μ) (hh : ∀ v, weightedDegree G μ v ≤ D) :
    density G μ ≤ D := by
  rw [← avg_degree]
  exact lawMean_le_on_support hμ _ D (fun v _ => hh v)

theorem variance_cap {D : ℝ} (hμ : Normalized μ) (hh : ∀ v, weightedDegree G μ v ≤ D) :
    variance G μ ≤ density G μ*(D-density G μ) := by
  have ht : second G μ ≤ lawMean μ (fun v => weightedDegree G μ v * D) := by
    apply mean_mono hμ.1
    intro i
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hh i) (degree_nonneg G hμ i)
  rw [mean_right,avg_degree] at ht
  unfold variance
  linarith only [ht]

theorem lower_form (G : SimpleGraph V) (hμ : Normalized μ) (g : V → ℝ) :
    0 ≤ interaction G μ (fun v => μ v * g v ^2) +
      2*energy G (fun v => μ v * g v) := by
  unfold interaction energy
  rw [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro u _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · linarith only [mul_nonneg (mul_nonneg (hμ.1 u) (hμ.1 v)) (sq_nonneg (g u + g v))]
  · norm_num

theorem bias_energy (G : SimpleGraph V) (μ : V → ℝ) :
    energy G (bias G μ) = energy G (tilted G μ) -
      density G μ * second G μ + (density G μ)^3/2 := by
  have hb : bias G μ = fun v => tilted G μ v + (-density G μ) * μ v := by
    funext v
    unfold bias tilted
    ring
  have hi : interaction G μ (tilted G μ) = second G μ := by
    simp only [interaction_eq_degree_sum,tilted,second,lawMean,sq,mul_assoc]
  rw [hb,energy_affine,interaction_symm,hi]
  unfold density
  ring

theorem tilted_bound {D : ℝ} (hμ : Normalized μ) (hh : ∀ v, weightedDegree G μ v ≤ D) :
    density G μ ^ 3 + (2*density G μ-D)*variance G μ ≤ 2*energy G (tilted G μ) := by
  let g := fun v => weightedDegree G μ v - density G μ
  have ht : interaction G μ (fun v => μ v*g v^2) ≤ lawMean μ (fun v => g v^2) * D := by
    rw [interaction_eq_degree_sum,← mean_right]
    apply Finset.sum_le_sum
    intro v _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh v) (mul_nonneg (hμ.1 v) (sq_nonneg _))
  have hl := lower_form G hμ g
  have he : lawMean μ (fun v => g v ^ 2) = variance G μ := variance_eq G hμ
  rw [he] at ht
  change 0 ≤ _ + 2*energy G (bias G μ) at hl
  rw [bias_energy] at hl
  unfold variance at *
  linarith only [ht,hl]

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.tilted_bound
