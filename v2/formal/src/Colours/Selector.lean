import Colours.Prefix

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

theorem average_range {I : Type*} [Fintype I] {m : I → ℝ}
    (hm : Normalized m) {b : ℝ} (f : I → ℝ)
    (hf : ∀ i, 0≤f i ∧ f i≤b) : 0≤lawMean m f ∧ lawMean m f≤b := by
  refine ⟨mean_nonnegative hm (fun i=>(hf i).1),?_⟩
  have H := mean_nonnegative (f:=fun i=>b-f i) hm fun i=>sub_nonneg.mpr (hf i).2
  rw [lawMean_sub,lawMean_const hm] at H
  exact sub_nonneg.mp H

def smooth (p : Ω → ℝ) (g : Site V Ω → ℝ) (x : V) : ℝ :=
  lawMean (iid p 6) (fun u=>g (x,u))

theorem smooth_range (hp : Normalized p) {b : ℝ} (g : Site V Ω → ℝ)
    (hg : ∀ i,0≤g i ∧ g i≤b) (x : V) :
    0≤smooth p g x ∧ smooth p g x≤b :=
  average_range (normalized_iid hp 6) _ (fun u=>hg (x,u))

theorem smooth_mean (hp : Normalized p) (w : V → ℝ) (g : Site V Ω → ℝ)
    (χ : V → Fin 3) (i : Fin 3) (a : ℝ) (F : V → ℝ) :
    lawMean (sample w p) (fun x=>mask χ i x.1*((g x-a)*F x.1))=
      lawMean (part w χ i) (fun x=>(smooth p g x-a)*F x) := by
  rw [sample_fubini]
  simp only [lawMean_sub,lawMean_smul,mean_right,lawMean_const (normalized_iid hp 6)]
  exact mask_mean w χ i (fun x=>(smooth p g x-a)*F x)

def variation (A : V → V → ℝ) (w : V → ℝ) (χ : V → Fin 3) (x : V) : ℝ :=
  e A w χ 0 1-z w χ 1*D A (part w χ 0) x

theorem variation_zero (h : Scene G w A) (χ : V → Fin 3) :
    lawMean (part w χ 1) (variation A w χ)=0 := by
  unfold variation
  rw [lawMean_sub,mean_const,lawMean_smul]
  change z w χ 1*e A w χ 0 1-z w χ 1*J A (part w χ 1) (part w χ 0)=0
  rw [J_sym h]
  exact sub_self _

theorem trade_scale (h : Setting G w A χ θ p B)
    {m : ℝ} (hm : 0≤m) (a : ℝ) (f : V → ℝ)
    (hf : ∀ x, 0≤f x ∧ f x≤m) :
    0 ≤ m*((1/2-z w χ 0)*e A w χ 0 1-z w χ 1/50)+
      gamma*lawMean (part w χ 1) (fun x=>(f x-a)*variation A w χ x) := by
  have H : ∃ g : V → ℝ, (∀ x,0≤g x ∧ g x≤1) ∧ ∀ x,f x=m*g x := by
    rcases hm.eq_or_lt with rfl|hpos
    · exact ⟨fun _=>0,fun _=>⟨le_rfl,zero_le_one⟩,fun x=>by
        rw [zero_mul]; exact le_antisymm (hf x).2 (hf x).1⟩
    · refine ⟨fun x=>f x/m,fun x=>⟨div_nonneg (hf x).1 hpos.le,
        (div_le_one hpos).mpr (hf x).2⟩,fun x=>by rw [mul_div_cancel₀ _ hpos.ne']⟩
  obtain ⟨g,hg,hfg⟩:=H
  have eq (x : V) : (f x-a)*variation A w χ x=
      m*(g x*variation A w χ x)-a*variation A w χ x := by rw [hfg]; ring
  simp only [eq,lawMean_sub,lawMean_smul,variation_zero h.base.toScene,mul_zero,sub_zero]
  have ok : 0 ≤ (1/2-z w χ 0)*e A w χ 0 1-z w χ 1/50+
      gamma*lawMean (part w χ 1) (fun x=>g x*variation A w χ x) :=
    trade h.base h.proper (i:=0) (j:=1) (by decide) hg
  linarith only [mul_nonneg hm ok]

end
end L128.Colours
#print axioms L128.Colours.smooth_mean
#print axioms L128.Colours.variation_zero
#print axioms L128.Colours.trade_scale
