import Cubic.Model
import Ramp.Curve

namespace L128.Bound23.Cubic
open Erdos128 Host Flags Universal
noncomputable section
set_option maxHeartbeats 1500000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {a : Data V} {l h : Side V}

structure Valid (G : SimpleGraph V) (a : Data V) (l h : Side V) : Prop where
  range_p : ∀ i, 0 ≤ a.p i ∧ a.p i ≤ 1
  balance : ∀ i, a.x i = 2*a.p i-1
  control : ∀ i, |a.x i| ≤ a.tax i
  mark : a.marked → ∃ v, ∀ i, 1-2*marked G a.p v i ≤ a.m i
  c : a.c ≤ 37/500
  ch : a.h ≤ 21/250
  order : 59/200 ≤ l.s ∧ l.s < h.s
  left : ∀ i j k, |sy (a.residual l) i j k| ≤ 6*l.B i j k
  right : ∀ i j k, |sy (a.residual h) i j k| ≤ 6*h.B i j k
  diff : ∀ x y, ∀ i < a.n, 2*(h.U x y i-l.U x y i) = a.D x i+a.D y i

theorem Valid.sides (v : Valid G a l h) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) :
    Sides (density G w) (2*energy G (purchased w a.p))
      (lawMean w a.x) (lawMean w a.q) (a.T w) a.c := by
  let P := purchased w a.p
  have hp : Subweight w P := by
    intro i
    exact ⟨mul_nonneg (hw.1 _) (v.range_p i).1,mul_le_of_le_one_right (hw.1 _) (v.range_p i).2⟩
  have hm : ∑ i,P i=(1+lawMean w a.x)/2 := by
    have hh : lawMean w a.x = imbalance P := by
      rw [show a.x = excess a.p from funext v.balance,excess_average hw]
    rw [hh];exact balance_mass P
  constructor
  · intro hd
    unfold Data.T tangent
    split_ifs with h₁
    · obtain ⟨r,hk⟩ := v.mark h₁
      have hh := mean_le hw hk
      rw [lawMean_sub,lawMean_const hw,lawMean_smul,mark_average] at hh
      refine le_trans ?_ (Ramp.marked_square tf ce hp hm r (lawMean w a.q) (lawMean w a.v) hd)
      apply mul_le_mul_of_nonneg_left _ hd
      apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ 2*b by norm_num [b])
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) _
    · have h₀ := Ramp.broad tf hw ce hp hm v.ch hd
      have he : (4*b+a.h*lawMean w a.x)*lawMean w a.x ≤ 2*energy G P-2*b := by
        unfold b; linarith only [h₀]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (sq_nonneg (lawMean w a.q)))
  · exact Ramp.narrow bcl tf hw ce hr hp hm v.c

def scaled (l h : Side V) (G : SimpleGraph V) (u : V × V) :=
  (Operator.edgeBit G u-h.s)/(h.s-l.s)
def observe (a : Data V) (z : Side V) (G : SimpleGraph V) (w : V → ℝ) (C : V × V → ℝ) :=
  M4 w (fun i j k t => a.value z i j k t (edgeMoment G a.p (i,j)) (C (i,j)))

theorem first (a : Data V) (l : Side V) (G : SimpleGraph V) (hw : Normalized w) :
    observe a l G w (fun _ => 0) = amount a l G w := by
  rw [observe,expansion a l hw G (fun _ => 0),lawMean_const (product_normalized hw hw)]
  ring

theorem second (a : Data V) (l h : Side V) (G : SimpleGraph V) (hw : Normalized w) :
    observe a h G w (scaled l h G) = amount a h G w +
      (density G w-h.s)/(h.s-l.s)*norm a.n (push1 w a.D)/4 := by
  rw [observe,expansion a h hw]
  unfold scaled
  rw [mean_div,lawMean_sub,lawMean_const (product_normalized hw hw),Operator.bit_mean]

theorem Valid.pair (v : Valid G a l h) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : density G w = linear t l.s h.s) :
    0 ≤ linear t (observe a l G w (fun _ => 0)) (observe a h G w (scaled l h G)) := by
  have hr : 59/200 ≤ density G w := by
    rw [he];unfold linear
    linarith only [v.order.1,mul_nonneg ht (sub_nonneg.mpr v.order.2.le)]
  rw [first a l G hw,second a l h G hw]
  exact both (v.sides bcl tf hw ce hr) (mean_abs hw v.control)
    (estimate a l hw v.left) (estimate a h hw v.right) (move hw _ _ _ v.diff) v.order.2 ht hu he

theorem Valid.low (v : Valid G a l h) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) (hu : density G w ≤ l.s) :
    0 ≤ observe a l G w (fun _ => 0) := by
  rw [first a l G hw]
  exact dominate (v.sides bcl tf hw ce hr) hu (mean_abs hw v.control) (estimate a l hw v.left)

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.Valid.sides
#print axioms L128.Bound23.Cubic.Valid.pair
#print axioms L128.Bound23.Cubic.Valid.low
