import Curve.Squares

/- Direct interfaces for the reserve factors. The cubic quota uses a
separate finite-partition theorem, made explicit in the argument sel. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Price Universal.Fill
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I D Z U : V → ℝ}
variable {u m B H γ : ℝ}

theorem tilted_square {T J : ℝ} (hu : 0 ≤ u) (hp : 0 < B) (hJ : 0 ≤ J)
    (ht : u*J ≤ B*T) (f c : ℝ) :
    0 ≤ T*f^2+u*J*c*(B*c-2*f) := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg f),
    mul_nonneg (mul_nonneg hu hJ) (sq_nonneg (B*c-f))]

variable (s : Scope G w) (h : Mark G w I D Z U u m B)
include s h

theorem Scope.schur (hu : 0 ≤ u) (f c : ℝ) :
    let v := density G U
    let T := m*B*(density G D-2*(23/1000))-2*(23/1000)*u*B-m*u*v
    let T' := B^2*(density G I-2*(23/1000))+2*u*B*interaction G I U+u^2*v
    0 ≤ T*f^2-2*u*m*v*c*f+B^2*(u*m+v)*c^2 ∧
    0 ≤ T'*f^2-2*u*m*v*c*f+B^2*(u*m+v)*c^2 := by
  have hm : 0 ≤ m := by linarith only [s.m_bound h]
  have hp := s.B_bound h hu
  have hv : 0 ≤ density G U := mul_nonneg (by norm_num) (energy_nonneg _ h.pos)
  exact ⟨basic_schur hu hm hp hv (s.savings h hu).1 f c,
    basic_schur hu hm hp hv (s.savings h hu).2 f c⟩

theorem Scope.retained (hu : 0 ≤ u)
    (ho : H=u*B+7*density G U ∨ H=(15/8)*u*B+density G U) (f t c l : ℝ) :
    0 ≤ (density G D-2*(23/1000))*f^2+2*(23/1000)*u*t*(m*t-2*f)+
      u*density G U*c*(B*c-2*f-2*l)+H*l^2 := by
  exact retain_strong hu (by linarith only [s.m_bound h]) h.Bdef.symm
    (by linarith only [s.m_bound h,h.ule,h.Bdef])
    (mul_nonneg (by norm_num) (energy_nonneg G h.pos)) (s.mantel h) ho (s.lower h hu) f t c l

theorem Scope.quota_law (hu : 0 ≤ u) (hg : 3/16 ≤ γ ∨ (SelectionLaw G ∧ 4/27 ≤ γ)) :
    Model G U (u/2) (u/B) ((γ*u^3/B)/2) := by
  have hm : 0 < m := by linarith only [s.m_bound h]
  have hp := s.B_bound h hu
  have hu' : u/2 ≤ B/2 := by linarith only [h.Bdef,hm]
  have he : (u/2)/(B/2)=u/B := by field_simp
  rcases hg with k|⟨sel,k⟩
  · have law := filling s.tf h.pos h.mass (by positivity) (show 0 ≤ u/2 by positivity) hu'
    rw [he,show 3*(u/2)^3/(8*(B/2))=(3/16*u^3/B)/2 by field_simp;ring] at law
    exact law.weaken (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k (pow_nonneg hu 3)) hp.le)
      (by norm_num))
  · have law := sel h.pos h.mass (by positivity) (show 0 ≤ u/2 by positivity) hu'
    rw [he,show 8*(u/2)^3/(27*(B/2))=(4/27*u^3/B)/2 by field_simp;ring] at law
    exact law.weaken (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k (pow_nonneg hu 3)) hp.le)
      (by norm_num))

theorem Scope.cubic (hu : 0 ≤ u) (hg : 3/16 ≤ γ ∨ (SelectionLaw G ∧ 4/27 ≤ γ)) :
    let v := density G U
    let C := interaction G I U
    u*(density G D+v+γ*u*m) ≤ B*(density G D-2*(23/1000)+γ*u^2) ∧
    u*((2/5)*B-2*C+γ*u*m) ≤ B*(density G I-2*(23/1000)+(2/5)*u+γ*u^2) := by
  have hp := s.B_bound h hu
  have law := s.quota_law h hu hg
  obtain ⟨hl,hr⟩ := h.spend s.ce law
  have e := mul_div_cancel₀ u hp.ne'
  have k := mul_div_cancel₀ (γ*u^3) hp.ne'
  have y := congrArg (fun z => z*(γ*u^2)) h.Bdef
  constructor
  · linarith only [k,y,mul_le_mul_of_nonneg_left hl hp.le,
      congrArg (fun z => z*(density G D+density G U)) e]
  · linarith only [k,y,mul_le_mul_of_nonneg_left hr hp.le,
      congrArg (fun z => z*interaction G I U) e]

theorem Scope.quota_forms (hu : 0 ≤ u) (hg : 3/16 ≤ γ ∨ (SelectionLaw G ∧ 4/27 ≤ γ))
    (f c : ℝ) :
    let v := density G U
    let C := interaction G I U
    0 ≤ (density G D-2*(23/1000)+γ*u^2)*f^2+
      u*(density G D+v+γ*u*m)*c*(B*c-2*f) ∧
    0 ≤ (density G I-2*(23/1000)+(2/5)*u+γ*u^2)*f^2+
      u*((2/5)*B-2*C+γ*u*m)*c*(B*c-2*f) := by
  have hp := s.B_bound h hu
  have hm : 0 < m := by linarith only [s.m_bound h]
  have hg' : 0 ≤ γ := by rcases hg with k|⟨_,k⟩ <;> linarith
  have hD : 0 ≤ density G D := mul_nonneg (by norm_num) (energy_nonneg _ (fun i => (h.split.rest i).1))
  have hv : 0 ≤ density G U := mul_nonneg (by norm_num) (energy_nonneg _ h.pos)
  obtain ⟨hl,hr⟩ := s.cubic h hu hg
  refine ⟨tilted_square hu hp (by positivity) hl f c,tilted_square hu hp ?_ hr f c⟩
  have he := integrated_cap s.tf s.hw s.ce s.hr h.pos
  rw [h.mass] at he
  linarith only [he,h.fore,hD,hv,mul_nonneg (mul_nonneg hg' hu) hm.le]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Scope.schur
#print axioms L128.Curve.Reserve.Scope.retained
#print axioms L128.Curve.Reserve.Scope.quota_forms
