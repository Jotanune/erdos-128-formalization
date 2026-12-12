import Tariff.Switch
import Tariff.TailProof
import Tariff.Filling
import Tariff.Spec

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

open Potential

theorem extended (h : Scene G w A) (hh : High A w (1/50))
    (hp : Subweight w P) (hl : 1/2+cutoff ≤ mass P) :
    cub (mass P-1/2) < E A P := tailProof bridge_pos h hh hp hl

def edge : ℝ := 2*cutoff
def shortN (y : ℝ) := (1+y)/25
def shortD (y : ℝ) := 1-y
def longN (y : ℝ) := (1+y)^2/25
def longD : ℝ := 1-edge^2
def thirdN (y : ℝ) := 2*cub (y/2)

structure Profile (X Y y : ℝ) : Prop where
  yn : 0 ≤ y
  y1 : y≤1
  low : y≤edge → shortN y ≤ X * shortD y
  middle : edge≤y → longN y ≤ X * longD
  tail : edge≤y → thirdN y ≤ X
  flat : fresh y * (1+y)+y*X ≤ Y*(1+y)
  extra : fresh y - 4*y^3/27 + y*X ≤ Y

theorem profile {W U : V → ℝ} {y : ℝ} (h : Shores G w A W U y) :
    Profile (2*E A W) (2*E A U) y := by
  refine ⟨h.yp,h.yard,?_,?_,?_,?_,?_⟩
  · intro l
    unfold edge at l
    have H:=initial h.sc h.half h.sub (by linarith only [h.ym,h.yp])
      (by linarith only [h.ym,l])
    rw [h.ym] at H
    have hp : 0<1-(1+y)/2 := by unfold cutoff at l; linarith only [l]
    unfold shortN shortD
    linarith only [(div_le_iff₀ hp).mp H]
  · intro l
    unfold edge at l
    have H:=scaled h.sc h.half h.sub (by linarith only [h.ym,l])
    rw [h.ym] at H
    have hp : 0<(1/2-cutoff)*(1/2+cutoff) := by unfold cutoff;norm_num
    unfold longN longD edge
    linarith only [(div_le_iff₀ hp).mp H]
  · intro l
    unfold edge at l
    have H:=extended h.sc h.half h.sub (by linarith only [h.ym,l])
    rw [h.ym,show (1+y)/2-1/2=y/2 by ring] at H
    unfold thirdN
    linarith only [H]
  · have hp : 0<1+y := by linarith only [h.yp]
    have H:=h.proportional_bound
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ hp] at H
    linarith only [H]
  · linarith only [h.quota_bound]

end
end L128.Tariff
#check L128.Tariff.extended
#print axioms L128.Tariff.extended
#check L128.Tariff.profile
#print axioms L128.Tariff.profile
