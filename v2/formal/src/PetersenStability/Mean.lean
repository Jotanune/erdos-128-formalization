import PetersenStability.Side

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def av {ι : Type*} [Fintype ι] (f z : ι → ℝ) : ℝ := ∑ i,f i*z i

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f g h : ι → ℝ} {a : ℝ}
theorem av_const (hf : ∑ i,f i=a) (c : ℝ) : av f (fun _=>c)=a*c := by
  unfold av
  rw [←sum_mul,hf]

theorem av_add (f g h : ι → ℝ) :
    av f (fun i=>g i+h i) = av f g+av f h := by simp [av,mul_add,sum_add_distrib]
theorem av_sub (f g h : ι → ℝ) :
    av f (fun i=>g i-h i) = av f g-av f h := by simp [av,mul_sub,sum_sub_distrib]
theorem av_mul (f : ι → ℝ) (c : ℝ) (g : ι → ℝ) :
    av f (fun i=>c*g i) = c*av f g := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun i _=>mul_left_comm _ _ _

theorem av_scale (f g : ι → ℝ) (c : ℝ) :
    av f (fun i=>g i*c) = av f g*c := by
  simp only [av,sum_mul,mul_assoc]

theorem av_mono (hf : ∀ i, 0≤f i) (hl : ∀ i,g i≤h i) : av f g≤av f h :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hl i) (hf i)

theorem av_nn (hf : ∀ i, 0≤f i) (hl : ∀ i,0≤g i) : 0≤av f g :=
  sum_nonneg fun i _=>mul_nonneg (hf i) (hl i)

theorem av_comm (f : ι → ℝ) (g : κ → ℝ) (h : ι → κ → ℝ) :
    av f (fun i=>av g (h i))=av g (fun j=>av f (fun i=>h i j)) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _=>sum_congr rfl fun i _=>mul_left_comm _ _ _
end

def loss (G : SimpleGraph V) (Y : V → ℝ) (i : V) := energy G (outside G Y i)

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem low_m : x*(y/2-110*ε)≤ interaction G X Y := by
  have H := p.bounds.low_d
  have E := mul_le_mul_of_nonneg_left H p.xp.le
  rw [mul_sub,mul_div_cancel₀ _ p.xp.ne'] at E
  linarith only [E]

theorem trace_bound (i : V) : weightedDegree G Y i ≤ y/2+520*ε := by
  have hh := (tangent p.hw p.H p.tp p.d p.xp p.domain.2
    (neigh_split p.tf p.d.right p.d.second i)).1
  linarith only [p.bounds.high_d (line_price p.xp hh)]

theorem high_m : interaction G X Y≤x*(y/2+520*ε) := by
  have hh:=p.bounds.high_d p.bounds.price
  have E := mul_le_mul_of_nonneg_left hh p.xp.le
  rw [mul_sub,mul_div_cancel₀ _ p.xp.ne'] at E
  linarith only [E]

omit p in
theorem mean (G : SimpleGraph V) (X Y : V → ℝ) : av X (weightedDegree G Y)=interaction G X Y := by
  rw [interaction_symm]
  exact (interaction_eq_degree_sum _ _ _).symm

theorem trace_error :
    av X (fun i=>|weightedDegree G Y i-y/2|) ≤ x*(1150*ε) := by
  have H : ∀ i,|weightedDegree G Y i-y/2|≤1040*ε-(weightedDegree G Y i-y/2) := by
    intro i
    rw [abs_le]
    constructor <;> linarith only [p.trace_bound i,p.ep]
  have F := av_mono p.d.left H
  rw [av_sub,av_const p.d.first,av_sub,mean,av_const p.d.first] at F
  linarith only [F,p.low_m]

theorem loss_nn (i : V) : 0≤loss G Y i :=
  energy_nonneg _ (neigh_split p.tf p.d.right p.d.second i).right

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.trace_bound
#print axioms L128.PetersenStability.Near.trace_error

