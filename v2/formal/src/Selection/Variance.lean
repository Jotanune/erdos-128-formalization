import Selection.Center

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ}

def sig (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) :=
  lawMean (unit H k) (fun v=>delta G H s v^2)

def penalty (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) :=
  lawMean (unit H k) (fun v=>delta G H s v^2/(k-weightedDegree G H v))

def corrector (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v : V) :=
  weightedDegree G H v*delta G H s v/(k-weightedDegree G H v)

def selfCross (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) :=
  interaction G (eta G H s) (drift G H k s)

def crossTilt (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) :=
  interaction G (eta G H s) (fun v=>unit H k v*corrector G H k s v)

def quadratic (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) :=
  -s^3-s*(k^2/(k-s)*penalty G H k s+2*sig G H k s)-
    3*selfCross G H k s-2*crossTilt G H k s

theorem Small.moment_formula (h : Small G H k s) :
    moment G H k s = s^2+k^2/(k-s)*penalty G H k s := by
  have he (v : V) : weightedDegree G H v^2/tilt G H k s v =
      (s^2+s*(2*k-s)/(k-s)*delta G H s v) +
      k^2/(k-s)*(delta G H s v^2/(k-weightedDegree G H v)) := by
    have hg := h.pos v
    have hh := h.margin
    unfold delta tilt
    field_simp
    ring
  unfold moment penalty
  simp only [he,lawMean_add,lawMean_smul,lawMean_const h.norm,h.delta_avg,mul_zero,add_zero]

theorem Small.drift_scaled (h : Small G H k s) :
    eta G H s = fun v=>k*drift G H k s v := by
  funext v
  unfold eta drift
  rw [←mul_assoc,recover H h.hp]

theorem Small.drift_cross (h : Small G H k s) :
    selfCross G H k s = 2*k*energy G (drift G H k s) := by
  unfold selfCross
  rw [h.drift_scaled,interaction_symm,interaction_scale,interaction_self]
  ring

theorem Small.signal (h : Small G H k s) :
    interaction G H (drift G H k s) = sig G H k s := by
  rw [interaction_eq_degree_sum]
  have hi : ∑ v,drift G H k s v=0 := h.delta_avg
  calc
    _ = ∑ v, (unit H k v * delta G H s v^2 + s * drift G H k s v) := by
      apply sum_congr rfl
      intro v _
      unfold drift delta
      ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,hi,mul_zero,add_zero];rfl

theorem Small.shift (h : Small G H k s) :
    interaction G (eta G H s) (unit H k)=sig G H k s := by
  rw [h.drift_scaled,interaction_symm,interaction_scale]
  change k*interaction G (fun v=>1/k*H v) (drift G H k s)=_
  rw [interaction_symm,interaction_scale,interaction_symm,h.signal]
  have hp := h.hp
  field_simp

theorem Small.gamma_cross (h : Small G H k s) :
    interaction G (eta G H s) (gamma G H k s) =
      s*sig G H k s+selfCross G H k s+crossTilt G H k s := by
  have he : gamma G H k s = fun v=>(drift G H k s v+s*unit H k v) +
      1*(unit H k v*corrector G H k s v) := by
    funext v
    unfold gamma drift tilt corrector delta
    have hd := h.pos v
    have hs := h.margin
    field_simp
    ring
  rw [he,interaction_shift,interaction_shift,h.shift]
  unfold selfCross crossTilt
  ring

theorem Small.variance_identity (h : Small G H k s) (tf : TriangleFree G) :
    2*k*lawMean (prob G H k s) (fun v=>energy G (atom G H k s v)) =
      s + strength s^2*quadratic G H k s := by
  rw [h.center_energy,h.row_energy tf,h.moment_formula,h.gamma_cross,←h.drift_cross]
  unfold quadratic
  ring

end
end L128.Selection
#print axioms L128.Selection.Small.moment_formula
#print axioms L128.Selection.Small.drift_scaled
#print axioms L128.Selection.Small.drift_cross
#print axioms L128.Selection.Small.signal
#print axioms L128.Selection.Small.shift
#print axioms L128.Selection.Small.gamma_cross
#print axioms L128.Selection.Small.variance_identity
