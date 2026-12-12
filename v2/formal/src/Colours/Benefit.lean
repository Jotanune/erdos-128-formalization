import Colours.Selector

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

theorem Coins.toss_codeg (hp : Coins G A p B) (w : V → ℝ)
    {i j : Fin 6} (hne : i≠j) (x y : V) :
    lawMean (sample w p) (fun v=>toss B i x v*toss B j y v) =
      codegree A w x y := by
  rw [hp.toss_product w hne]
  simp only [codegree,D,neighbour,lawMean,mul_assoc]

theorem Coins.toss_total (hp : Coins G A p B) (w : V → ℝ) (i : Fin 6) (x : V) :
    lawMean (sample w p) (fun v=>toss B i x v*D A w v.1) = totalDegree A w x := by
  rw [hp.toss_conditional w i x (D A w)]
  simp only [totalDegree,J,neighbour,lawMean,mul_assoc]

def profit (A : V → V → ℝ) (w θ : V → ℝ) (v y : V) : ℝ :=
  100*codegree A w v y-50*D A w y+20-40*θ v

theorem profile_scale (h : Setting G w A χ θ p B)
    {m : ℝ} (hm : 0≤m) (v : V) (f : V → ℝ)
    (hf : ∀ x,0≤f x ∧ f x≤m) :
    0 ≤ m*(-2+(25*rho A w-10)-2*(25*totalDegree A w v-10*D A w v)+θ v*(20-40*D A w v))+
      lawMean (part w χ (χ v)) (fun y=>f y*profit A w θ v y) := by
  have H : ∃ g : V → ℝ, (∀ x,0≤g x ∧ g x≤1) ∧ ∀ x,f x=m*g x := by
    rcases hm.eq_or_lt with rfl|hpos
    · exact ⟨fun _=>0,fun _=>⟨le_rfl,zero_le_one⟩,fun x=>by
        rw [zero_mul]; exact le_antisymm (hf x).2 (hf x).1⟩
    · refine ⟨fun x=>f x/m,fun x=>⟨div_nonneg (hf x).1 hpos.le,
        (div_le_one hpos).mpr (hf x).2⟩,fun x=>by rw [mul_div_cancel₀ _ hpos.ne']⟩
  obtain ⟨g,hg,hfg⟩:=H
  have eq (y : V) : f y*profit A w θ v y=
      100*m*(g y*(codegree A w v y-D A w y/2+cap/2-cap*θ v)) := by
    unfold profit cap
    rw [hfg]
    ring
  simp only [eq,lawMean_smul]
  have ok := h.profile.test v g hg
  unfold cap at ok ⊢
  linarith only [mul_nonneg hm ok]

theorem smooth_profit (hp : Normalized p) (w θ : V → ℝ) (g : Site V Ω → ℝ)
    (χ : V → Fin 3) (A : V → V → ℝ) (v : V) :
    lawMean (sample w p) (fun x=>mask χ (χ v) x.1*(g x*
      (100*codegree A w v x.1-50*D A w x.1+20-40*θ v)))=
      lawMean (part w χ (χ v)) (fun x=>smooth p g x*profit A w θ v x) := by
  simpa only [sub_zero,profit] using smooth_mean hp w g χ (χ v) 0 (profit A w θ v)

end
end L128.Colours
#print axioms L128.Colours.profile_scale
#print axioms L128.Colours.smooth_profit
