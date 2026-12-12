import Universal.SupportCheck
import Universal.Retention
import Universal.Majorant

/- In a signed quote the scale is 16z. In a retained quote the same
   positive denominator scales both the tangent point and the penalty.
   A nonzero root index is stored with offset one. -/
namespace L128.Bound23
open Erdos128 Universal Universal.Price
set_option maxHeartbeats 1400000

structure Point where
  root : ℕ
  p : Raw

def Point.accept (x : Point) : Bool :=
  let p := x.p
  decide (1000*p.b = 23*(16*p.z)) &&
  if x.root = 0 then p.check 19
  else decide (x.root ≤ 6 ∧ 0 < p.z ∧ 2*p.A < 16*p.z ∧ 0 < p.K ∧ p.k = 0 ∧ p.c = 0)

def Point.atAnchor (x : Point) (a e : ℕ) : Bool :=
  decide (x.p.s * (e:ℤ) = a * (16*x.p.z)) && x.accept

noncomputable section

def Point.den (x : Point) : ℝ := 16*x.p.z
def Point.anchor (x : Point) : ℝ := x.p.s / x.den

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P : V → ℝ}
variable {d W Y : ℝ} {x : Point} {a e : ℕ}

def Point.cost (x : Point) (p d W Y : ℝ) (mass : ℕ → ℝ) : ℝ :=
  if x.root = 0 then
    W*(p-x.p.K/x.den*d+x.p.A/x.den*d^2-x.p.c/x.den)+x.p.k/x.den*Y
  else W * retainPrice (23/1000) x.anchor (mass (x.root-1)) (x.p.A/x.den) (x.p.K/x.den) d p

theorem Point.positive (h : x.accept = true) : 0 < x.den := by
  simp only [accept,Bool.and_eq_true] at h
  have hp : 0 < (x.p.z : ℝ) := by
    exact_mod_cast (show 0 < x.p.z by
      split_ifs at h
      · simp only [Raw.check,Bool.and_eq_true,decide_eq_true_eq] at h
        exact h.2.1.1.1.1.1.1
      · simp only [decide_eq_true_eq] at h
        exact h.2.2.1)
  unfold den
  positivity

theorem Point.location (h : x.atAnchor a e = true) (he : 0 < (e:ℝ)) :
    x.anchor = (a:ℝ)/e := by
  rw [atAnchor,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [anchor,div_eq_div_iff (positive h.2).ne' he.ne']
  unfold den
  exact_mod_cast h.1

theorem Point.graph (h : x.accept = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) (root : ℕ → V)
    (hW : 0 ≤ W) (hY : W*|d| ≤ Y) :
    (x.anchor-density G w)*(max (-d) 0*W) ≤
      x.cost (2*energy G P) d W Y (fun j => weightedDegree G P (root j)) := by
  have hd := positive h
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : x.p.b / x.den = (23:ℝ)/1000 := by
    rw [div_eq_div_iff hd.ne' (by norm_num),mul_comm]
    unfold den
    exact_mod_cast h.1
  unfold cost
  by_cases hx : x.root = 0
  · rw [if_pos hx]
    rw [if_pos hx] at h
    have H := (Raw.sound h.2).2
    change Supports ((x.p.b:ℝ)/x.den) x.anchor (x.p.A/x.den) (x.p.K/x.den)
      (x.p.k/x.den) (x.p.c/x.den) at H
    rw [he] at H
    have hq := signed_price tf hw ce le_rfl hp hm H
    unfold signed at hq
    linarith only [mul_le_mul_of_nonneg_right hq hW, mul_le_mul_of_nonneg_left hY H.1]
  · rw [if_neg hx]
    rw [if_neg hx, decide_eq_true_eq] at h
    have hh : 2*(x.p.A:ℝ) < x.den := by
      unfold den
      exact_mod_cast h.2.2.2.1
    have ht : (x.p.A:ℝ)/x.den < 1/2 := by
      rw [div_lt_div_iff₀ hd (by norm_num)]
      linarith only [hh]
    have hz : (0:ℝ) < x.p.K/x.den := div_pos (by exact_mod_cast h.2.2.2.2.1) hd
    have hq := root_retention tf hw ce (by norm_num) hp hm (root (x.root-1)) ht hz x.anchor
    rw [← mul_assoc,mul_comm W]
    exact mul_le_mul_of_nonneg_right hq hW

theorem Point.graph_unit (h : x.accept = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) (root : ℕ → V) :
    (x.anchor-density G w)*max (-d) 0 ≤
      x.cost (2*energy G P) d 1 |d| (fun j => weightedDegree G P (root j)) := by
  simpa only [mul_one] using graph h tf hw ce hp hm root
    (show (0:ℝ) ≤ 1 by norm_num) (Y:=|d|) (by simp)

end
end L128.Bound23
#print axioms L128.Bound23.Point.location
#print axioms L128.Bound23.Point.graph
#print axioms L128.Bound23.Point.graph_unit
