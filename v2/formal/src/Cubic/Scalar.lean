import Bound23.Sweep

/- Common analytic rule for the original and the transported cubic
   completions. All data are evaluated at the same physical subweight.
   There is no division by the mass error or by the linear functional. -/
namespace L128.Bound23.Cubic
noncomputable section
set_option maxHeartbeats 1500000
abbrev b : ℝ := 23/1000

def Y (s c d q : ℝ) := (s-4*b+c*d)*q^2

structure Sides (r p d q T c : ℝ) : Prop where
  heavy : 0 ≤ d → d*T ≤ q^2*(p-2*b)
  light : d ≤ 0 → 2*b+(r-4*b)*d+c*d^2 ≤ p

abbrev Vector := ℕ → ℝ
def dot (n : ℕ) (u v : Vector) := ∑ i ∈ Finset.range n, u i * v i
def norm (n : ℕ) (u : Vector) := dot n u u
def mix (t : ℝ) (u v : Vector) : Vector := fun i => linear t (u i) (v i)

def full (n : ℕ) (p d q T c s a e : ℝ) (N U : Vector) :=
  q^2*(p-2*b)-d*(Y s c d q+T)/2+(d^2*norm n N+norm n U)/4+a*e/2

variable {n : ℕ} {p d q T c s a e r l h t : ℝ} {N U W Δ : Vector}

theorem Sides.completion (hs : Sides r p d q T c) (hr : r ≤ s) :
    0 ≤ q^2*(p-2*b)-d*(Y s c d q+T)/2+|d| * (Y s c d q-T)/2 := by
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd]
    exact (sub_nonneg.mpr (hs.heavy hd)).trans_eq (by ring)
  · rw [abs_of_nonpos hd]
    have h₀ : 0 ≤ p-2*b-(s-4*b+c*d)*d := by
      linarith only [hs.light hd,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hd]
    unfold Y
    exact (mul_nonneg (sq_nonneg q) h₀).trans_eq (by ring)

theorem square_bound (n : ℕ) (d : ℝ) (N U : Vector) :
    2*|d| * dot n N U ≤ d^2*norm n N + norm n U := by
  unfold norm dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hx := sq_nonneg (|d| * N i-U i)
  rw [sub_sq,mul_pow,sq_abs] at hx
  linarith only [hx]

theorem dominate (hs : Sides r p d q T c) (hr : r ≤ s)
    (hd : |d| ≤ a) (he : |Y s c d q - T - dot n N U| ≤ e) :
    0 ≤ full n p d q T c s a e N U := by
  have hh : |d| * (Y s c d q - T - dot n N U) ≤ a*e :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg d)).trans
      (mul_le_mul hd he (abs_nonneg _) ((abs_nonneg d).trans hd))
  unfold full
  linarith only [hs.completion hr,hh,square_bound n d N U]

theorem mix_dot (n : ℕ) (t : ℝ) (N U W : Vector) :
    dot n N (mix t U W) = linear t (dot n N U) (dot n N W) := by
  simp only [dot,linear,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold mix linear;ring

theorem mix_norm (hΔ : ∀ i < n, W i - U i = Δ i) (t : ℝ) :
    linear t (norm n U) (norm n W) = norm n (mix t U W) + t*(1-t)*norm n Δ := by
  simp only [norm,dot,linear,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hΔ i (Finset.mem_range.mp hi)]
  unfold mix linear;ring

theorem mix_error {f : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hr : r = linear t l h)
    (he : |Y l c d q - T - dot n N U| ≤ e)
    (hf : |Y h c d q - T - dot n N W| ≤ f) :
    |Y r c d q - T - dot n N (mix t U W)| ≤ linear t e f := by
  rw [mix_dot,hr,show Y (linear t l h) c d q - T - linear t (dot n N U) (dot n N W) =
    (1-t)*(Y l c d q-T-dot n N U) + t*(Y h c d q-T-dot n N W) by unfold Y linear;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg ht]
  exact add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left hf ht)

theorem interpolate {f : ℝ} (hΔ : ∀ i < n, W i - U i = Δ i)
    (hl : l < h) (hr : r = linear t l h) :
    linear t (full n p d q T c l a e N U)
      (full n p d q T c h a f N W + (r-h)/(h-l)*norm n Δ/4) =
      full n p d q T c r a (linear t e f) N (mix t U W) := by
  have hc : (r-h)/(h-l) = t-1 := by
    rw [hr,div_eq_iff (sub_pos.mpr hl).ne']
    unfold linear;ring
  have hv := mix_norm hΔ t
  rw [hc,hr]
  unfold full linear Y
  unfold linear at hv
  linarith only [hv]

theorem both {f : ℝ} (hs : Sides r p d q T c) (hd : |d| ≤ a)
    (he : |Y l c d q - T - dot n N U| ≤ e)
    (hf : |Y h c d q - T - dot n N W| ≤ f)
    (hΔ : ∀ i < n, W i - U i = Δ i)
    (hl : l < h) (ht : 0 ≤ t) (hu : t ≤ 1) (hr : r = linear t l h) :
    0 ≤ linear t (full n p d q T c l a e N U)
      (full n p d q T c h a f N W + (r-h)/(h-l)*norm n Δ/4) := by
  rw [interpolate hΔ hl hr]
  exact dominate hs le_rfl hd (mix_error ht hu hr he hf)

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.both
#print axioms L128.Bound23.Cubic.dominate
