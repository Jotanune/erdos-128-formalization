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

def paySwap (m y c0 c1 s0 t1 d b : ℝ) : ℝ :=
  m*(5000*(25*((1-2*c0)*(s0*(t1*d)))-t1))+
    116050*(c1*(y*(s0*(t1*d)-t1*(s0*b))))

def swapFee (m y : ℤ) (v : View) (c s t : Fin 6) : ℤ :=
  let c0:=v.label c 0
  let c1:=v.label c 1
  let s0:=v.label s 0
  let t1:=v.label t 1
  let d:=v.edge s t
  let b:=v.edge c s
  m*(5000*(25*((1-2*c0)*(s0*(t1*d)))-t1))+
    116050*(c1*(y*(s0*(t1*d)-t1*(s0*b))))

theorem swap_cast (m y : ℤ) (v : View) (c s t : Fin 6) :
    (swapFee m y v c s t : ℝ) = paySwap m y (v.label c 0) (v.label c 1)
      (v.label s 0) (v.label t 1) (v.edge s t) (v.edge c s) := by
  simp only [swapFee,paySwap,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one]

theorem swap_affine (m x y a t c0 c1 s0 t1 d b : ℝ) :
    (1-t)*paySwap m (x-a) c0 c1 s0 t1 d b+
      t*paySwap m (y-a) c0 c1 s0 t1 d b=
    paySwap m ((1-t)*x+t*y-a) c0 c1 s0 t1 d b := by
  unfold paySwap
  ring

theorem swap_mean (h : Setting G w A χ θ p B)
    {m : ℝ} (hm : 0≤m) (a : ℝ) (g : Site V Ω → ℝ)
    (hg : ∀ x, 0≤g x ∧ g x≤m) (i j : Fin 6) :
    0 ≤ lawMean (sample w p) (fun x=>lawMean (sample w p) (fun y=>
      lawMean (sample w p) (fun z=>
       paySwap m (g x-a) (mask χ 0 x.1) (mask χ 1 x.1) (mask χ 0 y.1) (mask χ 1 z.1)
          (toss B j y.1 z) (toss B i x.1 y)))) := by
  simp only [paySwap,lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_both,
    sample_part h.coin.law,label_mean h.coin.law]
  change 0 ≤ m*(5000*(25*((1-2*z w χ 0)*e A w χ 0 1)-z w χ 1))+
    116050*lawMean (sample w p) (fun x=>mask χ 1 x.1*((g x-a)*variation A w χ x.1))
  rw [smooth_mean h.coin.law w g χ 1 a (variation A w χ)]
  have ok:=trade_scale h hm a (smooth p g) (smooth_range h.coin.law g hg)
  unfold gamma at ok
  linarith only [ok]

end
end L128.Colours
#print axioms L128.Colours.swap_mean
#print axioms L128.Colours.swap_affine
