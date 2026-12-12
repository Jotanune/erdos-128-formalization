import Density.Cast

/-! All conditional charges have nonnegative expectation for each actual root tuple. No upper occupancy bound is imposed on the two localisers. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

open L128.Tariff

def Certified : Prop := ∀ r ∈ rates, Valid.{u} r

theorem Policy.paid6 (ok : Certified.{u}) (h : Stage G w A p B)
    {b : Policy} (hb : b.valid=true) (M : Mark V Ω) :
    0 ≤ lawMean (twice w p) (fun z=>(b.scale.raise
      (b.six (edge B M z) (M.tag z.1) (M.tag z.2)):ℝ)) := by
  obtain ⟨⟨hd,hs⟩,⟨_,hn⟩,hx⟩:=conditions hb
  have ha := atom_valid h (ok _ hs) M (X:=b.X)
    (fun i=>abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (hx i)))
  exact Scale.paid h.twin hn (mean_rescale (by unfold Price.unit; positivity : 0 ≤ b.price.unit)
    ha (fun _=>Price.castB hd _ _ _))

theorem Policy.paid4 (ok : Certified.{u}) (h : Stage G w A p B)
    {b : Policy} (hb : b.valid=true) (M : Mark V Ω) :
    0 ≤ lawMean (productLaw (twice w p) (twice w p)) (fun z=>(b.scale.raise
      (b.four (edge B M z.1) (M.tag z.1.1) (M.tag z.1.2) (M.tag z.2.1) (M.tag z.2.2)):ℝ)) := by
  obtain ⟨⟨_,hs⟩,⟨_,hn⟩,hx⟩:=conditions hb
  have ha := adaptive h (ok _ hs) M (X:=b.X) (Y:=b.Y) hx b.Q b.P b.mix
  exact Scale.paid (product_normalized h.twin h.twin) hn
    (mean_rescale (by unfold Price.unit; positivity : 0 ≤ b.price.unit*(b.d:ℝ)^2) ha
      (fun _=>castFour hb _ _ _ _ _))

theorem Stage.rho_floor (h : Stage G w A p B) : 4/25 ≤ rho A w := by
  have half : PhysicalHalf w (fun x=>(1:ℝ)/2*w x) := by
    refine ⟨fun i=>⟨by linarith [h.hw.1 i],by linarith [h.hw.1 i]⟩,?_⟩
    rw [←mul_sum,h.hw.2,mul_one]
  have H := h.large _ half
  unfold E at H
  rw [J_scale,J_sym h.toScene w,J_scale] at H
  unfold rho
  linarith

end

def limit (lo e : Bool) : ℤ := if lo then 25*bit e-4 else 7751-40000*bit e

noncomputable section
universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w : V → ℝ} {Ω : Type v} [Fintype Ω] {p : Ω → ℝ} {B : Reader V Ω}

theorem paid_limit (h : Stage G w A p B) {s : Scale} (hs : 0 < s.n)
    (M : Mark V Ω) (lo : Bool) :
    0 ≤ lawMean (twice w p) (fun z=>(s.raise (limit lo (edge B M z)):ℝ)) := by
  apply Scale.paid h.twin hs
  cases lo
  · simp only [limit,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_mul,bit_one,
      Int.cast_ofNat,lawMean_sub,lawMean_const h.twin,lawMean_smul,coin_mean h.coin]
    linarith [h.low]
  · simp only [limit,if_true,Int.cast_sub,Int.cast_mul,bit_one,
      Int.cast_ofNat,lawMean_sub,lawMean_const h.twin,lawMean_smul,coin_mean h.coin]
    linarith [h.rho_floor]

end
end L128.Density
#print axioms L128.Density.Policy.paid6
#print axioms L128.Density.Policy.paid4
#print axioms L128.Density.Stage.rho_floor
#print axioms L128.Density.paid_limit
