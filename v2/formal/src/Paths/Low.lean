import Paths.Form

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


private def low_form (t u v r : ℝ) :=
  243/2500*t^2-2*(1751177993/22690000000)*t^3-2*(8910850389/28362500000)*(t*v)+
    2282123993/11345000000*t^4+2*(34863499577/113450000000)*(t^2*v)+
    26676341/12500000*v^2+54/625*r^2-2*(49/1000)*r*u-2*(14740591/50000000)*r*v

private theorem low_pos (t v r : ℝ) : 0 ≤ low_form t (t^2) v r := by
  let z₁ := t - 1751177993/2205468000*t^2 - 2970283463/918945000*v
  let z₂ := t^2 + 14472392284557878892/34998392570099699755*v -
    350294482440000000/999954073431419993*r
  let z₃ := v - 1090117519190537447358665460145/4346508574215160152788084508116*r
  rw [show low_form t (t^2) v r =
    243/2500 * z₁^2 + 6999678514019939951/50042068920000000000 * z₂^2 +
    1086627143553790038197021127029/992641909269452734301187500000 * z₃^2 +
    16383100030851903539261957928694861/43465085742151601527880845081160000000 * r^2 by
      unfold low_form z₁ z₂ z₃
      ring]
  positivity

theorem low :
    K.z-K.u+2/25*K.V+K.J/100 ≤ (69/500+2*K.r/25)*K.x := by
  let g : ι → ℝ := fun i=>low_form (K.d i) (K.d i^2) (K.e i) K.r
  have hp : 0 ≤ K.av g := K.av_nonneg fun i=> low_pos _ _ _
  have hx : K.av g =
    243/2500*K.x+(-2*(1751177993/22690000000))*K.y+(-2*(8910850389/28362500000))*K.z+
    2282123993/11345000000*K.a+2*(34863499577/113450000000)*K.b+
    26676341/12500000*K.c+54/625*K.r^2+(-2*(49/1000))*K.r*K.x+(-2*(14740591/50000000))*K.r*K.x := by
    rw [←K.quadratic4]
    apply K.eq_av
    intro i
    dsimp only [g,low_form]
    ring
  have hc : 0 ≤ K.S (37/10) (4/25) 0 0 :=
    K.S_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := K.phi_nonneg 0 (-169/500) (23711/1134500) 1
  have ha := K.psi_nonneg (-113/500)
  rw [hx] at hp
  unfold S tri_cost at hc
  unfold phi at he
  unfold psi at ha
  unfold J V
  linear_combination hp/3 + hc/3 + (2269/300)*he + (1069/1200)*ha

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.low
