import Colours.Exchange
import Colours.Envelope

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

theorem spread (h : Obstruction G w A) (c : Proper G χ) (p : Fin 3) :
    lower ≤ z w χ p ∧ z w χ p ≤ upper ∧
    9*z w χ p-3 ≤ 25*rho A w-6 ∧ 3-9*z w χ p ≤ 25*rho A w-6 := by
  obtain ⟨i,j,k,ord,hab,hbc⟩:=sort_colours (z w χ)
  have hi : 0≤1/2-z w χ i := by linarith only [c.z_cap h i]
  have hj : 0≤1/2-z w χ j := by linarith only [c.z_cap h j]
  have hs : 25*rho A w*((1/2-z w χ i)*(1/2-z w χ j)) ≥
      (1-z w χ i)*(1/2-z w χ j)+z w χ k*(1/2-z w χ i) := by
    rw [ord.rho_eq c h.toScene]
    linarith only [mul_nonneg hj (pair_slack h c ord.1),
      mul_nonneg hj (pair_slack h c ord.2.1),mul_nonneg hi (pair_slack h c ord.2.2),
      congrArg (fun x:ℝ=>x*(1/2-z w χ j)) (ord.mass h.hw χ)]
  obtain ⟨h₁,h₂⟩ := envelope (ord.mass h.hw χ) hab hbc (c.z_cap h i) (ord.left.left.z_lower c h) hs
  have high : 1/3≤z w χ i := by linarith only [ord.mass h.hw χ,hab,hbc]
  obtain ⟨u,v,hv,hu⟩ := class_interval h.low high (c.z_cap h i) (ord.left.left.z_lower c h) h₁ h₂
  have ho : z w χ k≤z w χ p ∧ z w χ p≤z w χ i := by
    rcases ord.total p with a|a|a <;> subst p <;> constructor <;> linarith only [hab,hbc]
  exact ⟨u.trans ho.1,ho.2.trans v,by linarith only [ho.2,hv],by linarith only [ho.1,hu]⟩

theorem gamma_slack (h : Obstruction G w A) (c : Proper G χ) (i j : Fin 3) :
    gamma*z w χ j ≤ 1/2-z w χ i := by
  have g : 0≤gamma := by unfold gamma; norm_num
  have u : gamma*upper≤1/2-upper := by unfold gamma upper;norm_num
  exact (mul_le_mul_of_nonneg_left (spread h c j).2.1 g).trans
    (u.trans (sub_le_sub_left (spread h c i).2.1 _))

theorem trade (h : Obstruction G w A) (c : Proper G χ) {i j : Fin 3}
    (hh : i≠j) (hg : ∀ x, 0≤g x ∧ g x≤1) :
    0 ≤ (1/2-z w χ i)*e A w χ i j-z w χ j/50+
      gamma*lawMean (part w χ j) (fun x=>g x*(e A w χ i j-z w χ j*D A (part w χ i) x)) := by
  refine exchange h c hh hg (by unfold gamma;norm_num) (gamma_slack h c i j) ?_
  obtain ⟨k,p⟩:=extend_two hh
  linarith only [p.mass h.hw χ,gamma_slack h c k j]

end
end L128.Colours
#print axioms L128.Colours.spread
#print axioms L128.Colours.trade
