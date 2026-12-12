import Projection.Combination

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Hinge

structure Mixer where
  full : Blocks
  mid : Blocks
  multiplier : Array ℕ
  sites : Array ℕ
  width : ℕ
  labels : Array ℕ

namespace Mixer
def lower (p : Mixer) (h a : ℕ) := p.labels[h*p.width+a]?.getD 0
def upper (p : Mixer) (h a : ℕ) := p.lower h a+p.sites[h]?.getD 0
def rate (p : Mixer) (h : ℕ) := p.multiplier[h]?.getD 0
def active (p : Mixer) (h : ℕ) := decide (0<p.rate h)
def total (p : Mixer) : Portfolio := fun h a b _=>
  if p.active h then
    Blend.scalar (p.rate h)
      ⟨2*p.full.cost (p.lower h a) (p.lower h b),
       p.full.cost (p.lower h a) (p.upper h b) +
       p.full.cost (p.upper h a) (p.lower h b) +
       2*p.mid.cost (p.lower h a) (p.lower h b),
       2*p.full.cost (p.upper h a) (p.upper h b)⟩
  else Blend.zero

theorem quiet (p : Mixer) (k : ℕ) : silent p.active (collect p.total k) := by
  intro i hi a b e
  simp [collect,total,hi,Blend.zero]

variable {I : Type u} [Fintype I]

def doubled (x y : ℝ) (w : I→ℝ) (b : Bool×I) := (if b.1 then x else y)*w b.2

theorem separate (x y : ℝ) (w : I→ℝ) (f : Bool×I→ℝ) :
    lawMean (doubled x y w) f =
    x*lawMean w (fun i=>f (true,i)) + y*lawMean w (fun i=>f (false,i)) := by
  simp [lawMean,doubled,Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum,mul_assoc]

theorem joint (a b : ℕ→ℕ→ℝ) (ha : Positive.{u} a) (hb : Positive.{u} b)
    (w : I→ℝ) (l u : I→ℕ) (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    0 ≤ lawMean w fun i=>lawMean w fun j=>
      s^2*(2*a (l i) (l j)) +
      2*t*s*(a (l i) (u j)+a (u i) (l j)+2*b (l i) (l j)) +
      t^2*(2*a (u i) (u j)) := by
  have ha' := ha (Bool×I) (doubled s t w) (fun d=>if d.1 then l d.2 else u d.2)
  have hb' := hb I w l
  simp only [separate,↓reduceIte,Bool.false_eq_true,lawMean_add,lawMean_smul] at ha' ⊢
  linarith only [ha', mul_nonneg (mul_nonneg hs ht) hb']

variable {p : Mixer} {r m : ℕ}
theorem safe [Fintype V] (b : Directory) (T : Book) (G : SimpleGraph V) (w : V→ℝ)
    (hf : p.full.Marked 0 p.full.grids.size) (hm : p.mid.Marked 0 p.mid.grids.size)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    Safe r m T G w (faceCharge b p.total t) := by
  intro h a _
  by_cases hh:p.active h=true
  · have hn := joint _ _ (Blocks.positive hf) (Blocks.positive hm) (iid w m)
      (fun z=>p.lower h (b.tag (spell G a z))) (fun z=>p.upper h (b.tag (spell G a z)))
      (1-t) t (sub_nonneg.mpr ht') ht
    simp only [faceCharge,total,hh,↓reduceIte,Blend.scalar_eval,lawMean_smul]
    simp only [Blend.eval,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    exact mul_nonneg (Nat.cast_nonneg (p.rate h)) hn
  · simp [faceCharge,total,hh,Blend.zero_eval,lawMean]
end Mixer

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Mixer.quiet
#print axioms L128.Bound23.Price.Projection.Mixer.separate
#print axioms L128.Bound23.Price.Projection.Mixer.joint
#print axioms L128.Bound23.Price.Projection.Mixer.safe
