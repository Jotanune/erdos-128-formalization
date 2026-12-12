import Curve.Improve
import Curve.Cubic
import Verify.Cover

/- A slice projects the stationary point of the old quadratic on one
old interval. It need not assume any order relation between u and v.
The three permitted alternatives are checked at both endpoints. -/
namespace L128.Curve
open Cover
set_option maxHeartbeats 1500000

structure Piece where
  band : Band
  coeff : ℚ
  deriving DecidableEq

structure Step where
  piece : Piece
  e : ℚ
  d : ℚ

structure Slice where
  band : Band
  r : ℚ
  s : ℚ

def deriv {K : Type*} [Field K] (j e d u v : K) :=
  (1+2*j)*v-u+(e+d*u)+4*(23/1000)

def Slice.sign (x : Slice) (a : Step) (k : Piece) :=
  let L := deriv k.coeff a.e a.d x.band.lo x.r
  let H := deriv k.coeff a.e a.d x.band.hi x.s
  decide ((x.r = k.band.lo ∧ x.s = k.band.lo ∧ 0 ≤ L ∧ 0 ≤ H) ∨
          (x.r = k.band.hi ∧ x.s = k.band.hi ∧ L ≤ 0 ∧ H ≤ 0) ∨
          (L = 0 ∧ H = 0))

def Slice.check (x : Slice) (a : Step) (k : Piece) : Bool :=
  decide (x.band.lo < x.band.hi ∧ 0 ≤ k.coeff) && x.sign a k &&
  Bernstein.check (samples (fun t =>
    let u := interp x.band.lo x.band.hi t
    whole a.piece.coeff (a.e+a.d*u) k.coeff u (interp x.r x.s t)))

def Step.check (a : Step) : Bool :=
  let l := a.piece.band.lo
  let h := a.piece.band.hi
  decide (0 < l ∧ l < h ∧ h ≤ 1 ∧ 0 < a.e+a.d*l ∧ 0 < a.e+a.d*h ∧
    a.e+a.d*l < mass l / 2 ∧ a.e+a.d*h < mass h / 2) &&
  Bernstein.check (samples (fun t =>
    let u := interp l h t
    part a.piece.coeff (a.e+a.d*u) u))

noncomputable section
variable {f g : ℝ → ℝ} {a : Step} {k : Piece} {x : Slice} {u v t : ℝ}

theorem Lin.level (hf : Lin f) (j : ℝ) : Quad (fun t => Curve.level j (f t)) :=
  ((Lin.const _).add (hf.scale _)).quad.add (hf.sq.scale _)
theorem Lin.mass (hf : Lin f) : Lin (fun t => Curve.mass (f t)) :=
  ((Lin.const _).add hf).div _
theorem Lin.whole (hf : Lin f) (hg : Lin g) (c j e d : ℝ) :
    Cubic (fun t => Curve.whole c (e+d*f t) j (f t) (g t)) := by
  have h := (Lin.const e).add (hf.scale d)
  have z := hf.sub hg
  exact (hf.mass.byQuad ((((z.sq.div 2).sub (h.mul z)).add (hg.level j)).sub
    (hf.level c))).add ((h.scale 2).byQuad (hf.level c))
theorem Lin.part (hf : Lin f) (c e d : ℝ) :
    Cubic (fun t => Curve.part c (e+d*f t) (f t)) := by
  have h := (Lin.const e).add (hf.scale d)
  exact ((h.scale 4).byQuad (hf.level c)).sub
    (hf.mass.byQuad (((h.add (Lin.const _)).add (hf.scale _)).sq))

theorem interp_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ interp u v t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hu) (mul_nonneg ht hv)

theorem interp_pos (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 < interp u v t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,interp]; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hu.le) (mul_pos h hv)

theorem Slice.direction (hs : x.sign a k = true) (hv : Holds k.band v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ deriv (k.coeff:ℝ) a.e a.d (interp (x.band.lo:ℝ) x.band.hi t) (interp (x.r:ℝ) x.s t) *
      (v-interp (x.r:ℝ) x.s t) := by
  let L : ℚ := deriv k.coeff a.e a.d x.band.lo x.r
  let H : ℚ := deriv k.coeff a.e a.d x.band.hi x.s
  have he : deriv (k.coeff:ℝ) a.e a.d (interp (x.band.lo:ℝ) x.band.hi t) (interp (x.r:ℝ) x.s t)
      = interp (L:ℝ) H t := by
    unfold interp L H deriv
    push_cast
    ring
  rw [he]
  rw [sign,decide_eq_true_eq] at hs
  have hc (z : ℚ) : interp (z:ℝ) z t = z := by unfold interp;ring
  rcases hs with ⟨hl,hh,hp,hq⟩|⟨hl,hh,hp,hq⟩|⟨hl,hh⟩
  · rw [hl,hh,hc]
    exact mul_nonneg (interp_nonneg ht ht' (by exact_mod_cast hp) (by exact_mod_cast hq))
      (sub_nonneg.mpr hv.1)
  · rw [hl,hh,hc]
    have hp' : (L:ℝ) ≤ 0 := by exact_mod_cast hp
    have hq' : (H:ℝ) ≤ 0 := by exact_mod_cast hq
    exact mul_nonneg_of_nonpos_of_nonpos
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hp')
        (mul_nonpos_of_nonneg_of_nonpos ht hq')) (sub_nonpos.mpr hv.2)
  · have hl' : L = 0 := hl
    have hh' : H = 0 := hh
    rw [hl',hh',hc,Rat.cast_zero,zero_mul]

theorem whole_shift {j e d z c : ℝ} (hu : 0 ≤ u) (hj : 0 ≤ j)
    (h : 0 ≤ deriv j e d u z * (v-z)) :
    whole c (e+d*u) j u z ≤ whole c (e+d*u) j u v := by
  have hg := add_nonneg h (mul_nonneg (show 0 ≤ 1/2+j by linarith) (sq_nonneg (v-z)))
  have hp : 0 ≤ mass u := by unfold mass;positivity
  unfold whole deriv level at *
  linarith only [mul_nonneg hp hg]

theorem Slice.sound (h : x.check a k = true)
    (hu : 0 ≤ u) (hu' : Holds x.band u) (hv : Holds k.band v) :
    0 ≤ whole (a.piece.coeff:ℝ) (a.e+a.d*u) k.coeff u v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hk⟩,hs⟩,hb⟩ := h
  obtain ⟨t,ht,ht',rfl⟩ := path (by exact_mod_cast hl) hu'.1 hu'.2
  have hc := (linear_path x.band.lo x.band.hi).whole (linear_path x.r x.s)
    a.piece.coeff k.coeff a.e a.d
  have hh := hc.bernstein (F:=fun b =>
      let y := interp x.band.lo x.band.hi b
      whole a.piece.coeff (a.e+a.d*y) k.coeff y (interp x.r x.s b))
    (by intro; simp only [whole,interp,mass,level]; push_cast; rfl) hb ht ht'
  exact hh.trans (whole_shift hu (by exact_mod_cast hk) (direction hs hv ht ht'))

theorem Step.sound (h : a.check = true) (hu : Holds a.piece.band u) :
    0 < u ∧ u ≤ 1 ∧ 0 < a.e+a.d*u ∧ a.e+a.d*u < mass u / 2 ∧
    0 ≤ part (a.piece.coeff:ℝ) (a.e+a.d*u) u := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hs,hh,h0,h1,h2,h3⟩,hb⟩ := h
  refine ⟨lt_of_lt_of_le (by exact_mod_cast hl) hu.1,
    le_trans hu.2 (by exact_mod_cast hh),?_⟩
  obtain ⟨t,ht,ht',rfl⟩ := path (by exact_mod_cast hs) hu.1 hu.2
  have low := interp_pos ht ht'
    (show 0 < ((a.e+a.d*a.piece.band.lo:ℚ):ℝ) by exact_mod_cast h0)
    (show 0 < ((a.e+a.d*a.piece.band.hi:ℚ):ℝ) by exact_mod_cast h1)
  have high := interp_pos ht ht'
    (show 0 < ((mass a.piece.band.lo / 2 - (a.e+a.d*a.piece.band.lo):ℚ):ℝ) by
      exact_mod_cast sub_pos.mpr h2)
    (show 0 < ((mass a.piece.band.hi / 2 - (a.e+a.d*a.piece.band.hi):ℚ):ℝ) by
      exact_mod_cast sub_pos.mpr h3)
  refine ⟨?_,?_,?_⟩
  · unfold interp at low ⊢
    push_cast at low
    linarith only [low]
  · unfold interp mass at high ⊢
    push_cast at high
    linarith only [high]
  · have hc := (linear_path a.piece.band.lo a.piece.band.hi).part a.piece.coeff a.e a.d
    exact hc.bernstein (F:=fun b =>
      let y := interp a.piece.band.lo a.piece.band.hi b
      part a.piece.coeff (a.e+a.d*y) y)
      (by intro; simp only [part,interp,mass,level]; push_cast; rfl) hb ht ht'

end
end L128.Curve
#print axioms L128.Curve.Slice.sound
#print axioms L128.Curve.Step.sound

