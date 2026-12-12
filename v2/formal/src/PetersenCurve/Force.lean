import PetersenCurve.Squeeze

namespace L128.PetersenCurve
open Erdos128 L128.Bound23
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {r x y h q j m : ℝ}

theorem force_values (hr : start≤r) (hu : r<1/2) (hx : 3/8<x) (hv : x<1/2)
    (hh : h=1/2-x) (hy : y=1-x) (hq : 0≤q)
    (hc : q+j ≤ budget r) (hd : height r ≤ q+height x)
    (h₁ : line x y h m (height r) ≤ x^2*j)
    (h₂ : line x y h m (height r) ≤ x^2*(y*(q+j)+h*(x*m))) :
    x=r ∧ m=y/2 ∧ j=budget r ∧ q=0 := by
  let d := m-y/2
  let A := x^2*budget r-height r*x*y
  let B := 8*height r*h^2
  let F := h*x^3-B
  let e := x*budget r+x^2*h/2-height r
  have hp : 0<x := by linarith
  have hy₀ : 0<y := by linarith
  have D : B*d≤x^2*j-height r*x*y := by
    unfold B d
    unfold line at h₁
    linarith only [h₁]
  have high : B*d≤A := by
    apply D.trans
    exact sub_le_sub (mul_le_mul_of_nonneg_left (show j≤budget r by linarith)
      (sq_nonneg x)) le_rfl
  have low : B*d≤x*e := by
    have H := mul_le_mul_of_nonneg_left hd (sq_nonneg x)
    have J := mul_le_mul_of_nonneg_left hc (sq_nonneg x)
    apply D.trans
    rw [show height x = x*h/2 by rw [hh];rfl] at H
    unfold e
    rw [hy]
    linarith only [J,H]
  have link : 0≤x*y*e+F*d := by
    have J := mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg x) hy₀.le)
    unfold line at h₂
    unfold F B d e
    linarith only [J,h₂]
  obtain ⟨xr,hz⟩ := squeeze hr hu hx hv hh hy (A:=A) (F:=F) (e:=e)
      (B:=B) rfl rfl rfl rfl high low link
  have hM : m=y/2 := sub_eq_zero.mp hz
  have J : x^2*budget r=height r*x*y := by
    rw [hy,xr]; unfold height budget;ring
  have lb : budget r ≤ j := by
    apply (mul_le_mul_left (pow_pos hp 2)).mp
    rw [hz,mul_zero] at D
    linarith only [D,J]
  exact ⟨xr,hM,by linarith only [hc,hq,lb],by linarith only [hc,hq,lb]⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

/-- Any cut below the budget has these parameters if the least
    physical cost meets the target. No regularity is assumed. -/
theorem rigidity (tf : TriangleFree G) (hw : Normalized w)
    (hr : start ≤ r) (hu : r<1/2)
    (hc : cutInternalEnergy G w S ≤ budget r) (hs : setMass w S ≤ setMass w Sᶜ)
    (hb : height r ≤ beta G w) :
    setMass w S=r ∧
    interaction G (restricted w S) (restricted w Sᶜ)=r*(1-r)/2 ∧
    energy G (restricted w Sᶜ)=budget r ∧ energy G (restricted w S)=0 ∧
    beta G w=height r := by
  let X := restricted w S
  let Y := restricted w Sᶜ
  let x := setMass w S
  let y := setMass w Sᶜ
  have D : Sides w X Y x y := sides hw S
  have H := lower hw hb
  obtain ⟨hx,hu'⟩ := domain hw hr hu H D hs hc
  have hd := obstruction_completion_bound G tf hw _ H S (by unfold x at hx;linarith)
  rw [completion_cost hx hu'.le] at hd
  have hx₀ : 0 < x := by linarith
  have hy : 0 < y := hx₀.trans_le hs
  have P := height_pos hr hu
  obtain ⟨A,B⟩ := mean_tangent tf hw H P D hx₀ hu'
  have fee : interaction G X Y = x*(interaction G X Y/x) :=
    (mul_div_cancel₀ _ hx₀.ne').symm
  have B' : line x y (1/2-x) (interaction G X Y/x) (height r) ≤
      x^2*(y*(energy G X + energy G Y)+(1/2-x)*(x*(interaction G X Y/x))) := by
    rw [←fee]
    exact B
  obtain ⟨rho,m,t,k⟩ := force_values hr hu hx hu' rfl (D.xy hw)
    (energy_nonneg _ D.left) hc hd A B'
  refine ⟨rho,?_,t,k,le_antisymm ?_ hb⟩
  · rw [m,D.xy hw,rho] at fee
    exact fee.trans (by ring)
  · have eq := (mean_tangent tf hw (lower hw (le_refl (beta G w))) (P.trans_le hb) D hx₀ hu').1
    unfold line at eq
    rw [m,t] at eq
    have id : x^2 * budget r = height r*x*y := by
      rw [D.xy hw,rho]
      unfold budget height
      ring
    apply (mul_le_mul_right (mul_pos hx₀ hy)).mp
    linarith only [id,eq]

theorem extension_upper (tf : TriangleFree G) (hw : Normalized w)
    (hr : start≤r) (hu : r ≤ 1/2) (hc : cut G w ≤ budget r) :
    beta G w ≤ height r := by
  obtain ⟨S,hS,hs⟩ := ordered G w
  have h := hS.le.trans hc
  rcases hu.eq_or_lt with hh|hh
  · subst r
    have d := sides hw S
    apply le_of_not_gt
    intro hi
    have he : height (1/2)=0 := by norm_num [height]
    rw [he] at hi
    have H := d.scaled (lower hw (le_refl (beta G w))) (by
      have := d.xy hw
      linarith)
    have hp : 0<setMass w Sᶜ := by
      have := d.xy hw
      linarith
    have hs' := energy_nonneg G d.left
    unfold cutInternalEnergy budget at h
    linarith only [hs',h,H,show 0<4*setMass w Sᶜ^2*beta G w by positivity]
  rcases le_total (beta G w) (height r) with h₀|h₀
  · exact h₀
  exact (rigidity tf hw hr hh h hs h₀).2.2.2.2.le

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.rigidity
#print axioms L128.PetersenCurve.extension_upper

