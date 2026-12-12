import Bound23.Point

/- A compensation may have either sign. Every node has to be evaluated
   on the very same purchase and on the same squared multiplier. -/
namespace L128.Bound23
open Erdos128 Universal Universal.Price
set_option maxHeartbeats 1300000

structure Rule where
  lo : ℕ
  hi : ℕ
  f : ℕ
  fee : ℕ
  second : ℕ
  left : Point
  right : Point
  inner : Option (ℕ × ℕ × Point)

def Rule.test (r : Rule) : Bool :=
  decide (r.lo < r.hi ∧ 0 < r.fee) && r.left.atAnchor r.lo 10000 &&
    r.right.atAnchor r.hi 10000 &&
    match r.inner with
    | none => true
    | some (a,c,z) => decide (0 < a ∧ 0 < c) &&
        z.atAnchor (c*r.lo+a*r.hi) ((a+c)*10000)

noncomputable section

def linear (t x y : ℝ) : ℝ := (1-t)*x+t*y
def polar (t x m y : ℝ) : ℝ := (1-t)^2*x+2*t*(1-t)*m+t^2*y
def Rule.eval (r : Rule) (t : ℝ) (cost : Point → ℝ) : ℝ :=
  match r.inner with
  | none => linear t (cost r.left) (cost r.right)
  | some (a,c,z) => polar t (2*a*cost r.left) (((a:ℝ)+c)*cost z) (2*c*cost r.right)

variable {a c l h r s t x y m B : ℝ}

theorem sweep_line (ht : 0 ≤ t) (hu : t ≤ 1) (he : r = linear t l h)
    (hx : (l-r)*B ≤ x) (hy : (h-r)*B ≤ y) : 0 ≤ linear t x y := by
  have H := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hy ht)
  refine le_trans (le_of_eq ?_) H
  rw [he]
  unfold linear
  ring

theorem sweep_quad (ht : 0 ≤ t) (hu : t ≤ 1) (he : r = linear t l h)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : (a+c)*s = c*l+a*h)
    (hx : (l-r)*B ≤ x) (hm : (s-r)*B ≤ m) (hy : (h-r)*B ≤ y) :
    0 ≤ polar t (2*a*x) ((a+c)*m) (2*c*y) := by
  have h0 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*a*(1-t)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (a+c)*(2*t*(1-t)) from mul_nonneg (add_nonneg ha hc)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hu)))
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*c*t^2 by positivity)
  have ident : 2*a*(1-t)^2*((l-r)*B)+(a+c)*(2*t*(1-t))*((s-r)*B)+
      2*c*t^2*((h-r)*B) = 0 := by
    calc
      _ = 2*t*(1-t)*B*((a+c)*s-(c*l+a*h)) := by rw [he]; unfold linear; ring
      _ = 0 := by rw [hs,sub_self,mul_zero]
  unfold polar
  linarith only [h0,h1,h2,ident]

theorem west_restriction (t x m y : ℝ) :
    100 * polar ((7+3*t)/10) x m y =
      polar t (9*x+42*m+49*y) (30*m+70*y) (100*y) := by unfold polar; ring

theorem east_restriction (t x y : ℝ) :
    1235 * linear (1013*t/1235) x y =
      linear t (1235*x) (222*x+1013*y) := by unfold linear; ring

theorem Point.accepted {x : Point} {a e : ℕ} (h : x.atAnchor a e = true) :
    x.accept = true := by
  rw [Point.atAnchor,Bool.and_eq_true] at h
  exact h.2

theorem payment {q : Rule} {F : Point → ℝ} (htest : q.test = true)
    (hF : ∀ u : Point, u.accept = true → (u.anchor-r)*B ≤ F u)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : r = linear t (q.lo/10000) (q.hi/10000)) : 0 ≤ q.eval t F := by
  simp only [Rule.test,Bool.and_eq_true] at htest
  obtain ⟨⟨⟨_,hl⟩,hh⟩,hm⟩ := htest
  have hL := hF q.left (Point.accepted hl)
  have hH := hF q.right (Point.accepted hh)
  rw [Point.location hl (by norm_num)] at hL
  rw [Point.location hh (by norm_num)] at hH
  norm_num only [Nat.cast_ofNat] at hL hH
  unfold Rule.eval
  cases hI : q.inner with
  | none => exact sweep_line ht hu he hL hH
  | some v =>
    obtain ⟨a,c,z⟩ := v
    rw [hI] at hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
    have ha : 0 < (a:ℝ) := by exact_mod_cast hm.1.1
    have hc : 0 < (c:ℝ) := by exact_mod_cast hm.1.2
    have hz := hF z (Point.accepted hm.2)
    refine sweep_quad ht hu he ha.le hc.le ?_ hL hz hH
    rw [Point.location hm.2 (by push_cast; positivity)]
    push_cast
    field_simp
    ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P : V → ℝ}
variable {d W Y : ℝ}

def quote (G : SimpleGraph V) (P : V → ℝ) (root : ℕ → V) (d W Y : ℝ) (u : Point) :=
  u.cost (2*energy G P) d W Y (fun j => weightedDegree G P (root j))

theorem physical_payment {q : Rule} (htest : q.test = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) (root : ℕ → V)
    (hW : 0 ≤ W) (hY : W*|d| ≤ Y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ q.eval t (quote G P root d W Y) :=
  payment htest (fun _ hx => Point.graph hx tf hw ce hp hm root hW hY) ht hu he

theorem unweighted_payment {q : Rule} (htest : q.test = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) (root : ℕ → V)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ q.eval t (quote G P root d 1 |d|) :=
  physical_payment htest tf hw ce hp hm root zero_le_one (by simp) ht hu he

end
end L128.Bound23
#print axioms L128.Bound23.sweep_quad
#print axioms L128.Bound23.west_restriction
#print axioms L128.Bound23.east_restriction
#print axioms L128.Bound23.physical_payment
#print axioms L128.Bound23.unweighted_payment
