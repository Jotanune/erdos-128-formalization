import Colours.Benefit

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

def quantPay (m g c b d s t : ℝ) : ℝ :=
  m*(-2+(25*d-10)-2*(25*(b*d)-10*b)+t*(20-40*b))+
         c*(g*(100*(s*d)-50*d+20-40*t))

def quantFee (m g : ℤ) (v : View) : Due :=
  let b:=v.edge 0 4
  let d:=v.edge 4 5
  let s:=v.edge 0 5
  let h:=v.equal 0 4*g
  let x:=m*(-2+(25*d-10)*(1-2*b))+h*(100*(s*d)-50*d+20)
  ⟨x,x+m*(20-40*b)-40*h⟩

theorem quant_pay (m g : ℤ) (v : View) (t : ℝ) :
    (quantFee m g v).pay t=
      quantPay (m:ℝ) (g:ℝ) (v.equal 0 4) (v.edge 0 4) (v.edge 4 5) (v.edge 0 5) t := by
  simp only [quantFee,Due.pay,quantPay,Int.cast_add,Int.cast_sub,Int.cast_neg,
    Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  ring

theorem quant_mean (h : Setting G w A χ θ p B) (v : V)
    {m : ℝ} (hm : 0≤m) (g : Site V Ω → ℝ)
    (hg : ∀ x,0≤g x ∧ g x≤m) :
    0 ≤ lawMean (sample w p) (fun u=>lawMean (sample w p) (fun y=>
      quantPay m (g u) (mask χ (χ v) u.1) (toss B 0 v u)
        (toss B 4 u.1 y) (toss B 0 v y) (θ v))) := by
  simp only [quantPay,lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,
    h.coin.toss_deg,sample_D h.coin.law,h.coin.toss_total,h.coin.toss_codeg w
      (show (0:Fin 6)≠4 by decide),smooth_profit h.coin.law]
  exact profile_scale h hm v (smooth p g) (smooth_range h.coin.law g hg)

end
end L128.Colours
#print axioms L128.Colours.quant_pay
#print axioms L128.Colours.quant_mean
