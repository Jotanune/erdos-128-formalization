import Colours.Marks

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

structure Panel where
  left : ℕ
  right : ℕ
  window : ℕ

def Panel.obs (a : Panel) (x y d : ℤ) : ℤ :=
  (a.left:ℤ)*(25*d-6-(9*x-3))+
  (a.right:ℤ)*(25*d-6+(9*x-3))+
  (a.window:ℤ)*((100000*x-32441)*(34148-100000*y))

def Panel.mean (a : Panel) (x y d : ℝ) : ℝ :=
  (a.left:ℝ)*(25*d-6-(9*x-3))+
  (a.right:ℝ)*(25*d-6+(9*x-3))+
  (a.window:ℝ)*((100000*x-32441)*(34148-100000*y))

theorem Panel.cast (a : Panel) (x y d : ℤ) :
    (a.obs x y d : ℝ)=a.mean x y d := by
  simp only [Panel.obs,Panel.mean,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast]

theorem Panel.earns (a : Panel) (h : Setting G w A χ θ p B) (i : Fin 3) (j : Fin 6) :
    0 ≤ lawMean (sample w p) (fun u=>lawMean (sample w p) (fun v=>
      a.mean (mask χ i u.1) (mask χ i v.1) (toss B j u.1 v))) := by
  simp only [Panel.mean,lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,
    h.coin.toss_deg,sample_D h.coin.law,label_mean h.coin.law]
  obtain ⟨hl,hu,hl',hr'⟩:=spread h.base h.proper i
  unfold lower at hl
  unfold upper at hu
  exact add_nonneg
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl']))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hr'])))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hl]) (by linarith only [hu])))

structure Band where
  low : ℕ
  high : ℕ

def Band.obs (a : Band) (x : ℤ) : ℤ :=
  (a.low:ℤ)*(100000*x-32441)+(a.high:ℤ)*(8537-25000*x)

def Band.mean (a : Band) (x : ℝ) : ℝ :=
  (a.low:ℝ)*(100000*x-32441)+(a.high:ℝ)*(8537-25000*x)

theorem Band.cast (a : Band) (x : ℤ) :
    (a.obs x : ℝ)=a.mean x := by
  simp only [Band.obs,Band.mean,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast]

theorem Band.earns (a : Band) (h : Setting G w A χ θ p B) (i : Fin 3) :
    0 ≤ lawMean (sample w p) (fun x=>a.mean (mask χ i x.1)) := by
  simp only [Band.mean,lawMean_add,lawMean_sub,lawMean_smul,lawMean_const h.norm,
    label_mean h.coin.law]
  obtain ⟨hl,hu,_⟩:=spread h.base h.proper i
  unfold lower at hl
  unfold upper at hu
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl]))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hu]))

end
end L128.Colours
#print axioms L128.Colours.Panel.earns
#print axioms L128.Colours.Band.earns
