import Bound23.Field
import Verify.Split

/- Polarized payments on two free positions. All samples are iid. -/
namespace L128.Bound23
open Erdos128 Host Universal Universal.Price Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V}

theorem mean_right (w f : V → ℝ) (c : ℝ) :
    lawMean w (fun x => f x * c) = lawMean w f * c := by
  simp only [lawMean,Finset.sum_mul,mul_assoc]

theorem mean_div (w f : V → ℝ) (c : ℝ) :
    lawMean w (fun x => f x/c) = lawMean w f/c := by
  simp only [div_eq_mul_inv,mean_right]

theorem fst_mean (hw : Normalized w) (f : V → ℝ) :
    lawMean (Flags.productLaw w w) (fun z => f z.1) = lawMean w f := by
  simpa only [one_mul,mul_one,lawMean_const hw] using independent w w f (fun _ => 1)

theorem snd_mean (hw : Normalized w) (f : V → ℝ) :
    lawMean (Flags.productLaw w w) (fun z => f z.2) = lawMean w f := by
  simpa only [one_mul,mul_one,lawMean_const hw] using independent w w (fun _ => 1) f

def edgeMoment (G : SimpleGraph V) (p : V → ℝ) (z : V × V) : ℝ :=
  if G.Adj z.1 z.2 then p z.1 * p z.2 else 0

def purchased (w p : V → ℝ) (v : V) := w v * p v
def excess (p : V → ℝ) (v : V) : ℝ := 2*p v-1
def marked (G : SimpleGraph V) (p : V → ℝ) (r v : V) : ℝ :=
  if G.Adj r v then p v else 0

theorem edge_average (G : SimpleGraph V) (w p : V → ℝ) :
    lawMean (Flags.productLaw w w) (edgeMoment G p) = 2*energy G (purchased w p) := by
  rw [energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [lawMean,Fintype.sum_prod_type,Flags.productLaw,edgeMoment,purchased]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem excess_average (hw : Normalized w) (p : V → ℝ) :
    lawMean w (excess p) = imbalance (purchased w p) := by
  unfold excess
  simp only [lawMean_sub,lawMean_smul,lawMean_const hw]
  rfl

theorem mark_average (G : SimpleGraph V) (w p : V → ℝ) (r : V) :
    lawMean w (marked G p r) = weightedDegree G (purchased w p) r := by
  simp only [lawMean,marked,weightedDegree,purchased,mul_ite,mul_zero]

def Point.y (u : Point) (d m : ℝ) :=
  (u.p.K/u.den+2*(23/1000))*d +
    (u.anchor-4*(23/1000)-tangent (23/1000) m (u.p.A/u.den))

def Point.polarized (u : Point) (e x y a b : ℝ) : ℝ :=
  if u.root = 0 then
    e-u.p.K/u.den*((x+y)/2)+u.p.A/u.den*(x*y)-u.p.c/u.den
  else
    e-2*(23/1000)-(u.anchor-4*(23/1000))*((x+y)/2)-
      (2*(23/1000))*(x*y)+(u.y x a * u.y y b)/(4*(u.p.K/u.den))

def Point.observation (u : Point) (G : SimpleGraph V) (p : V → ℝ) (r : ℕ → V)
    (z : V × V) :=
  u.polarized (edgeMoment G p z) (excess p z.1) (excess p z.2)
    (marked G p (r (u.root-1)) z.1) (marked G p (r (u.root-1)) z.2)

theorem Point.y_mean (u : Point) (hw : Normalized w) (d a : V → ℝ) :
    lawMean w (fun i => u.y (d i) (a i)) = u.y (lawMean w d) (lawMean w a) := by
  simp only [y,tangent,mean_div,lawMean_add,lawMean_sub,lawMean_smul,lawMean_const hw]

theorem Point.expectation (u : Point) (G : SimpleGraph V) (hw : Normalized w)
    (p : V → ℝ) (r : ℕ → V) :
    lawMean (Flags.productLaw w w) (u.observation G p r) =
      quote G (purchased w p) r (imbalance (purchased w p)) 1 0 u := by
  have hav : lawMean (Flags.productLaw w w) (fun z => (excess p z.1+excess p z.2)/2) =
      imbalance (purchased w p) := by
    rw [mean_div,lawMean_add,fst_mean hw,snd_mean hw,excess_average hw]
    ring
  have hsq : lawMean (Flags.productLaw w w) (fun z => excess p z.1*excess p z.2) =
      imbalance (purchased w p)^2 := by rw [independent,excess_average hw,sq]
  let m := marked G p (r (u.root-1))
  have hy : lawMean (Flags.productLaw w w) (fun z =>
      u.y (excess p z.1) (m z.1) * u.y (excess p z.2) (m z.2)) =
      (u.y (imbalance (purchased w p)) (weightedDegree G (purchased w p) (r (u.root-1))))^2 := by
    rw [independent w w (fun i => u.y (excess p i) (m i)) (fun i => u.y (excess p i) (m i)),
      y_mean u hw,excess_average hw,show lawMean w m = _ from mark_average G w p _,sq]
  unfold m at hy
  unfold observation
  by_cases h : u.root = 0
  · simp only [observation,polarized,h,if_pos,quote,cost,one_mul,mul_zero,add_zero]
    rw [lawMean_sub,lawMean_add,lawMean_sub,lawMean_smul,lawMean_smul,
      lawMean_const (product_normalized hw hw),edge_average,hav,hsq]
  · simp only [observation,polarized,if_neg h,quote,cost,one_mul]
    rw [lawMean_add,lawMean_sub,lawMean_sub,lawMean_sub,lawMean_const (product_normalized hw hw),
      lawMean_smul,lawMean_smul,edge_average,hav,hsq,mean_div,hy]
    rfl

end
end L128.Bound23
#print axioms L128.Bound23.edge_average
#print axioms L128.Bound23.Point.expectation
