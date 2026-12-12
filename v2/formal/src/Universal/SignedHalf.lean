import Universal.Sampling

/-! A finite two-sign law with vertex selection proportional to μᵥ hᵥ².
The normalising constant is strictly positive even with zero capacities. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {μ : V → ℝ}

def amp (p : ℝ) := max p (1-p)
def excess (p : ℝ) := max (2*p-1) 0
def J (G : SimpleGraph V) (μ : V → ℝ) := lawMean μ (fun v => excess (weightedDegree G μ v))
def Z (G : SimpleGraph V) (μ : V → ℝ) := lawMean μ (fun v => amp (weightedDegree G μ v)^2)

theorem amp_lower (p : ℝ) : 1/2 ≤ amp p := by
  unfold amp
  rcases le_total (1/2) p with h|h
  · exact h.trans (le_max_left _ _)
  · exact (show 1/2 ≤ 1-p by linarith).trans (le_max_right _ _)

theorem amp_pos (p : ℝ) : 0 < amp p := lt_of_lt_of_le (by norm_num) (amp_lower p)

theorem amp_sq (p : ℝ) : amp p ^ 2 = 1 - 2*p + p^2 + excess p := by
  unfold amp excess
  rcases le_or_gt p (1/2) with h|h
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

theorem Z_pos (G : SimpleGraph V) (hμ : Normalized μ) : 0 < Z G μ := by
  have ht : lawMean μ (fun _ => 1/4) ≤ Z G μ := by
    apply mean_mono hμ.1
    intro v
    nlinarith only [amp_lower (weightedDegree G μ v)]
  rw [lawMean_const hμ] at ht
  linarith

theorem Z_eq (G : SimpleGraph V) (hμ : Normalized μ) :
    Z G μ = (1-density G μ)^2 + variance G μ + J G μ := by
  simp only [Z,amp_sq,lawMean_add,lawMean_sub,lawMean_const hμ,lawMean_smul,avg_degree]
  unfold variance second J
  ring

theorem excess_bound (p : ℝ) : excess p ≤ 2*p^2-p+1/8 := by
  exact max_le (by linarith only [sq_nonneg (p-3/4)]) (by linarith only [sq_nonneg (p-1/4)])

theorem J_bound (tf : TriangleFree G) (hμ : Normalized μ) : J G μ ≤ 1/8 := by
  have hi : J G μ ≤ lawMean μ (fun v => 2*weightedDegree G μ v ^ 2 - weightedDegree G μ v + 1/8) :=
    mean_mono hμ.1 (fun _ => excess_bound _)
  rw [lawMean_add,lawMean_sub,lawMean_smul,lawMean_const hμ,avg_degree] at hi
  have ht : lawMean μ (fun v => weightedDegree G μ v ^ 2) ≤ energy G μ :=
    degree_second_moment_le_energy G tf hμ
  unfold density at hi
  linarith only [hi,ht]

theorem J_zero (h : ∀ v, weightedDegree G μ v ≤ 1/2) : J G μ = 0 := by
  have hz (v : V) : excess (weightedDegree G μ v) = 0 := max_eq_right (by linarith [h v])
  simp [J,lawMean,hz]

def πsign (G : SimpleGraph V) (μ : V → ℝ) (i : V × Bool) :=
  μ i.1 * amp (weightedDegree G μ i.1)^2 / (2 * Z G μ)

def signCoeff (p : ℝ) (b : Bool) : ℝ := if b then 1/(2*amp p) else -(1/(2*amp p))
def Fsign (G : SimpleGraph V) (μ : V → ℝ) (i : V × Bool) (x : V) :=
  (1/2) * μ x + signCoeff (weightedDegree G μ i.1) i.2 * row G μ i.1 x

theorem sign_mean (G : SimpleGraph V) (μ : V → ℝ) (f : V × Bool → ℝ) :
    lawMean (πsign G μ) f =
      lawMean μ (fun v => amp (weightedDegree G μ v)^2 *
        (f (v,true) + f (v,false))) / (2 * Z G μ) := by
  unfold lawMean
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  simp only [πsign]
  ring

theorem sign_normalized (G : SimpleGraph V) (hμ : Normalized μ) : Normalized (πsign G μ) := by
  have hz := Z_pos G hμ
  constructor
  · intro i
    unfold πsign
    have hu := hμ.1 i.1
    positivity
  · have hs := sign_mean G μ (fun _ => 1)
    simp only [lawMean,mul_one] at hs
    rw [hs]
    change lawMean μ (fun v => amp (weightedDegree G μ v)^2 * (1+1)) / (2*Z G μ) = 1
    rw [mean_right]
    change Z G μ * (1+1) / (2*Z G μ) = 1
    field_simp
    ring

theorem sign_feasible (G : SimpleGraph V) (hμ : Normalized μ) (i : V × Bool) :
    PhysicalPortion μ (1/2) (Fsign G μ i) := by
  constructor
  · intro x
    let e : ℝ := if G.Adj i.1 x then 1 else 0
    let p := weightedDegree G μ i.1
    have he : 0 ≤ e ∧ e ≤ 1 := by unfold e; split_ifs <;> norm_num
    have ha : -amp p ≤ e-p := by unfold amp; linarith only [le_max_left p (1-p),he.1]
    have hb : e-p ≤ amp p := by unfold amp; linarith only [le_max_right p (1-p),he.2]
    have hp := amp_pos p
    have hr : -(1/2) ≤ (e-p)/(2*amp p) ∧ (e-p)/(2*amp p) ≤ 1/2 := by
      exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [ha]),
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hb])⟩
    let t := 1/2 + signCoeff p i.2 * (e-p)
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      unfold t signCoeff
      have hq : (1/(2*amp p))*(e-p) = (e-p)/(2*amp p) := by ring
      split_ifs <;> simp only [neg_mul,hq] <;> constructor <;> linarith only [hr.1,hr.2]
    have hu : Fsign G μ i x = t * μ x := by
      unfold t p e Fsign row restricted neighborSites
      simp only [Set.mem_setOf_eq]
      split_ifs <;> ring
    rw [hu]
    exact ⟨mul_nonneg ht.1 (hμ.1 x),mul_le_of_le_one_left (hμ.1 x) ht.2⟩
  · simp only [Fsign,Finset.sum_add_distrib,← Finset.mul_sum,hμ.2,
      row_mass G hμ,mul_one,mul_zero,add_zero]

theorem sign_marginal (G : SimpleGraph V) (hμ : Normalized μ) (x : V) :
    lawMean (πsign G μ) (fun i => Fsign G μ i x) = 1/2 * μ x := by
  have he (v : V) : Fsign G μ (v,true) x + Fsign G μ (v,false) x = μ x := by
    simp [Fsign,signCoeff]
    ring
  rw [sign_mean]
  simp only [he,mean_right]
  change Z G μ * μ x / (2*Z G μ) = _
  have hz := Z_pos G hμ
  field_simp
  ring

theorem sign_pair (G : SimpleGraph V) (μ : V → ℝ) (v : V) :
    amp (weightedDegree G μ v)^2 * (energy G (Fsign G μ (v,true)) +
      energy G (Fsign G μ (v,false))) =
    (amp (weightedDegree G μ v)^2 * energy G μ + energy G (row G μ v))/2 := by
  have hh := amp_pos (weightedDegree G μ v)
  unfold Fsign
  simp only [signCoeff,↓reduceIte,Bool.false_eq_true,energy_affine,energy_scale]
  field_simp
  ring

theorem sign_cost (tf : TriangleFree G) (hμ : Normalized μ) :
    (4*Z G μ) * lawMean (πsign G μ) (fun i => energy G (Fsign G μ i)) =
      (Z G μ + second G μ)*energy G μ - 2*energy G (tilted G μ) := by
  have hz := Z_pos G hμ
  rw [sign_mean]
  simp only [sign_pair,mean_div,lawMean_add,mean_right,row_cost tf]
  change (4*Z G μ) * ((Z G μ * energy G μ + _)/2/(2*Z G μ)) = _
  field_simp
  ring

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.sign_cost
