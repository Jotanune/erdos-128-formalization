import Tariff.Average
import Balance.Selection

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

structure Shores (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) (W U : V → ℝ)
    (y : ℝ) : Prop where
  sc : Scene G w A
  half : High A w (1/50)
  hi : rho A w ≤ 7751/40000
  nn : ∀ i,0 ≤ W i
  lo : ∀ i,0 ≤ U i
  sum : ∀ i,W i+U i=w i
  ym : mass W=(1+y)/2
  yp : 0 ≤ y

def fresh (y : ℝ) := (1+y)/25 - (7751/40000)*y
variable {W U : V → ℝ} {y : ℝ}
namespace Shores
variable (h : Shores G w A W U y)
include h

theorem totals : mass W+mass U=1 := by
  rw [←mass_add]
  simp only [h.sum]
  exact h.sc.hw.2

theorem yard : y≤1 := by
  linarith only [h.totals,h.ym,mass_nn h.lo]

theorem sub : Subweight w W := fun i=>⟨h.nn i,by linarith only [h.lo i,h.sum i]⟩

theorem fill (hf : PhysicalPortion W (y/2) F) :
    1/50 ≤ E A U + E A F + lawMean F (D A U) := by
  have hh : PhysicalHalf w (fun i=>U i+F i) := by
    refine ⟨fun i=>⟨add_nonneg (h.lo i) (hf.1 i).1,?_⟩,?_⟩
    · linarith only [(hf.1 i).2,h.sum i]
    · change mass (fun i=>U i+F i)=1/2
      rw [mass_add,show mass F=y/2 from hf.2]
      linarith only [h.ym,h.totals]
  have hu:=h.half _ hh
  rw [E_add h.sc,J_sym h.sc,J] at hu
  linarith only [hu]

theorem cross : 2*J A W U + 2*E A W + 2*E A U ≤ 7751/40000 := by
  have hw : w = fun i=>W i+U i := funext fun _=>(h.sum _).symm
  have hi : 2*E A w≤7751/40000 := by
    rw [E,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    exact h.hi
  rw [hw,E_add h.sc] at hi
  linarith only [hi]

theorem proportional_bound :
    fresh y + y*(2*E A W)/(1+y) ≤ 2*E A U := by
  have hp : 0<1+y := by linarith only [h.yp]
  have ht : 0<mass W := by rw [h.ym];positivity
  have hy : y/2 ≤ mass W := by rw [h.ym];linarith
  obtain ⟨h₁,h₂⟩:=proportional (F:=W) (Q:=W) (fun i=>⟨h.nn i,le_rfl⟩)
    (div_nonneg h.yp (by norm_num : (0:ℝ)≤2)) ht hy
  have hv:=h.fill ⟨h₁,h₂⟩
  rw [scaling h.sc,mean_scale,h.ym,div_div_div_cancel_right₀ (by norm_num : (2:ℝ)≠0)] at hv
  change 1/50 ≤ E A U + (y/(1+y))^2*E A W + y/(1+y)*J A W U at hv
  have hv' : (1+y)^2/50 ≤ (1+y)^2 * E A U + y^2*E A W + (y*(1+y))*J A W U := by
    calc
      _ = (1+y)^2*(1/50) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by field_simp [hp.ne']; ring
  unfold fresh
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ hp]
  linarith only [hv',mul_le_mul_of_nonneg_right h.cross (mul_nonneg h.yp hp.le)]

theorem quota_bound :
    fresh y + y*(2*E A W - 4*y^2/27) ≤ 2*E A U := by
  have hp : 0<(1+y)/2 := by linarith only [h.yp]
  have ht : y/2≤ (1+y)/2 := by linarith
  obtain ⟨F,hF,hL⟩:=Balance.linear_selection h.sc.tf h.nn h.ym hp
    (div_nonneg h.yp (by norm_num : (0:ℝ)≤2)) ht (D A U)
  have he := h.fill hF
  have hs := E_support h.sc (f:=F) (fun i=>(hF.1 i).1)
  have h₃ : 1/50 ≤ E A U + 8*(y/2)^3/(27*((1+y)/2)) + (y/2)/((1+y)/2)*J A W U := by
    unfold lawMean at he
    unfold J lawMean at *
    linarith only [hL,he,hs]
  have h₄ : 0<1+y := by linarith only [h.yp]
  have hh : (1+y)/50 ≤ (1+y)*E A U + 2*y^3/27 + y*J A W U := by
    calc
      _ = (1+y)*(1/50) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ h₄.le
      _ = _ := by field_simp [h₄.ne']; ring
  unfold fresh
  linarith only [hh,mul_le_mul_of_nonneg_right h.cross h.yp]
end Shores

end
end L128.Tariff
#check L128.Tariff.Shores.proportional_bound
#print axioms L128.Tariff.Shores.proportional_bound
#check L128.Tariff.Shores.quota_bound
#print axioms L128.Tariff.Shores.quota_bound
