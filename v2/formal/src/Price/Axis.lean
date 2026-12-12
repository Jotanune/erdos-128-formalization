import Price.Direction
import Price.Coordinate
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank Lanes Universal.Terminal Cover
set_option maxHeartbeats 1300000

/- A slab can be a strict part of the interval on which the rule was
   constructed. It is the original coordinate that enters the payment. -/
inductive Axis
  | line
  | quad
  | west
  | east

namespace Axis

def first : Axis → ℚ
  | .west => 7/10
  | _ => 0
def last : Axis → ℚ
  | .east => 1013/1235
  | _ => 1
def gain : Axis → ℕ
  | .west => 100
  | .east => 1235
  | _ => 1
def size : Axis → ℕ
  | .quad | .west => 3
  | _ => 2
def shape (z : Axis) (s : Slab) (q : Rule) : Bool :=
  let l := (q.lo:ℚ)/10000
  let h := (q.hi:ℚ)/10000
  decide (s.panel.hosts = 410 ∧ s.panel.nodes = z.size ∧
    s.support.lo < s.support.hi ∧
    s.support.lo = (1-z.first)*l+z.first*h ∧
    s.support.hi = (1-z.last)*l+z.last*h)

noncomputable def atTime (z : Axis) (t : ℝ) : ℝ := linear t z.first z.last

theorem gain_pos (z : Axis) : 0 < (z.gain:ℝ) := by cases z <;> norm_num [gain]

theorem bounded (z : Axis) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ z.atTime t ∧ z.atTime t ≤ 1 := by
  cases z <;> norm_num [atTime,linear,first,last] <;> constructor <;> linarith

variable {z : Axis} {q : Rule} {s : Slab} {r : ℝ}
theorem in_range (hs : z.shape s q = true) (hr : Holds s.support r) :
    let t := z.atTime (time s r)
    0 ≤ t ∧ t ≤ 1 ∧ r = linear t (q.lo/10000) (q.hi/10000) := by
  simp only [shape,decide_eq_true_eq] at hs
  obtain ⟨hl,hu,he⟩ := coordinate hs.2.2.1 hr
  have B := bounded z hl hu
  refine ⟨B.1,B.2,?_⟩
  let u := time s r
  change r = (1-u)*_+u*_ at he
  rw [hs.2.2.2.1,hs.2.2.2.2] at he
  change r = linear (z.atTime u) _ _
  push_cast at he
  unfold atTime linear
  linarith only [he]

theorem pair (h : z.shape s q = true) (hn : z.size = 2)
    (x : Lanes.Term) (t : ℝ) (j : ℕ) {l r : ℤ} {k : ℕ}
    (h₁ : k*readCell x 0 j = (if z.size = 2 ∧ z.gain = 1235 then 1235*l else l))
    (h₂ : k*readCell x 1 j = (if z.size = 2 ∧ z.gain = 1235 then 222*l+1013*r else r)) :
    (k:ℝ)*nodeValue s x t j = z.gain * linear (z.atTime t) l r := by
  simp only [shape,decide_eq_true_eq] at h
  rw [two_nodes (h.2.1.trans hn),mul_add,mul_left_comm (k:ℝ) (1-t),mul_left_comm (k:ℝ) t]
  have hL := congrArg (fun v : ℤ => (v:ℝ)) h₁
  have hR := congrArg (fun v : ℤ => (v:ℝ)) h₂
  cases z <;> norm_num [size,gain,first,last,atTime,linear] at hn hL hR ⊢ <;>
      rw [hL,hR] <;> ring

theorem triple (h : z.shape s q = true) (hn : z.size = 3)
    (x : Lanes.Term) (t : ℝ) (j : ℕ) {l m r : ℤ} {k : ℕ}
    (h₁ : k*readCell x 0 j = (if z.gain = 100 then 9*l+42*m+49*r else l))
    (h₂ : k*readCell x 1 j = (if z.gain = 100 then 30*m+70*r else m))
    (h₃ : k*readCell x 2 j = (if z.gain = 100 then 100*r else r)) :
    (k:ℝ)*nodeValue s x t j = z.gain * polar (z.atTime t) l m r := by
  simp only [shape,decide_eq_true_eq] at h
  rw [three_nodes (h.2.1.trans hn),mul_add,mul_add,mul_left_comm (k:ℝ) ((1-t)^2),
      mul_left_comm (k:ℝ) (2*t*(1-t)),mul_left_comm (k:ℝ) (t^2)]
  have hL := congrArg (fun v : ℤ => (v:ℝ)) h₁
  have hM := congrArg (fun v : ℤ => (v:ℝ)) h₂
  have hR := congrArg (fun v : ℤ => (v:ℝ)) h₃
  cases z <;> norm_num [size,gain,first,last,atTime,linear,polar] at hn hL hM hR ⊢ <;>
      rw [hL,hM,hR] <;> ring

end Axis
end L128.Bound23.Price
#print axioms L128.Bound23.Price.Axis.in_range
#print axioms L128.Bound23.Price.Axis.pair
#print axioms L128.Bound23.Price.Axis.triple
